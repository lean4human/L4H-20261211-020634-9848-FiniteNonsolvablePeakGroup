import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    let degrees : Set ℕ :=
      {d | ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ Module.finrank ℂ V = d}
    (∃ d ∈ degrees, ∀ e ∈ degrees, e ∣ d) ∧ ¬ Group.IsSolvable G
