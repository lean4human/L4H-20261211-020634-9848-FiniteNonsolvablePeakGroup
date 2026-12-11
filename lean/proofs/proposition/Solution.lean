-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.FiniteGroups.BahturinCentronePereiraPeakGroups

open scoped MatrixGroups

theorem wishpool_solution : wishpool_target_prop := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  -- The pinned proof uses perfection to exclude solvability of this quotient.
  have sl2F5_not_solvable : ¬ Group.IsSolvable SL(2, ZMod 5) := by
    intro hsol
    letI : Group.IsSolvable SL(2, ZMod 5) := hsol
    let a : SL(2, ZMod 5) := -1
    have hne : a ≠ 1 := by
      intro h
      have h00 : (-1 : ZMod 5) = 1 := by
        simpa [a] using congrArg (fun g : SL(2, ZMod 5) => g 0 0) h
      exact (by decide : (-1 : ZMod 5) ≠ 1) h00
    letI : Nontrivial SL(2, ZMod 5) := ⟨⟨a, 1, hne⟩⟩
    have hperfect : commutator SL(2, ZMod 5) = ⊤ :=
      Matrix.SL2.commutator_eq_top (a := (2 : ZMod 5)) (by decide) (by decide)
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial SL(2, ZMod 5)).ne hperfect

  -- If every finite peak group were solvable, the first alternative would
  -- always hold. The second alternative forces a nonsolvable subquotient.
  apply Classical.byContradiction
  intro htarget
  apply D5.S3.FiniteGroups.BahturinCentronePereiraPeakGroups.BCP31.result
  intro G groupG finiteG hpeak
  have hsolvable : Group.IsSolvable G := by
    apply Classical.byContradiction
    intro hnotSolvable
    exact htarget ⟨G, groupG, finiteG, hpeak, hnotSolvable⟩
  refine ⟨Or.inl hsolvable, ?_⟩
  rintro ⟨_, hAlternative⟩
  obtain ⟨H, _, hComplement⟩ := hAlternative
  obtain ⟨H₀, _, T, groupT, _, hIso, _⟩ := hComplement
  letI : Group T := groupT
  obtain ⟨iso⟩ := hIso

  letI : Group.IsSolvable G := hsolvable
  letI : Group.IsSolvable H := inferInstance
  letI : Group.IsSolvable H₀ := inferInstance
  let projection : H₀ →* SL(2, ZMod 5) := (MonoidHom.fst _ _).comp iso.toMonoidHom
  have hsurjective : Function.Surjective projection := by
    intro g
    obtain ⟨x, hx⟩ := iso.surjective (g, 1)
    exact ⟨x, congrArg Prod.fst hx⟩
  exact sl2F5_not_solvable (Group.isSolvable_of_surjective hsurjective)
