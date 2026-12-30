import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.KummerHilbert90
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.Determinant

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

theorem scalarCommutatorCochain_holds : scalarCommutatorCochain := by
  intro q m F L C M G _ _ _ _ _ _ _ _ _ _ π ρ ω B T c hq hπ hc hroot hω hfix hm hbij hTπ hsemi
    hrel hcω
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨D, hDT, hDrel⟩ := semilinearDeterminantCochain_holds m F L M G π T c hm hbij hsemi hrel
  apply kummerHilbert90Cochain_holds q m F L C G π ρ ω B D hq hπ hc hroot hω hfix
  · intro σ τ h
    exact hDT σ τ (hTπ σ τ h)
  · intro σ τ
    rw [hDrel, map_mul, map_pow, hcω, ← pow_mul]
    congr 1
    symm
    apply pow_zmod_val_eq_of_natCast_eq hω.pow_eq_one
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

end AbsoluteGrothendieck.GaussFields.ScalarCommutators
