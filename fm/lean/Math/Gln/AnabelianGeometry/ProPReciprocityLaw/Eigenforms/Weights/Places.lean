import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights

theorem exists_valuationSubring {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (c : Finset F) :
    ∃ A ≠ (⊤ : ValuationSubring F), ↑c ⊆ (A : Set F) := by
  choose d hd integral using fun z : F =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
  obtain ⟨ℓ, lt, hℓ⟩ := Nat.exists_infinite_primes (c.sup fun z => (d z).natAbs + 1)
  have := Fact.mk hℓ
  obtain ⟨ι⟩ : Nonempty (F →+* PadicAlgCl ℓ) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] PadicAlgCl ℓ).toRingHom⟩
  obtain ⟨A, hA⟩ : ∃ A : ValuationSubring F, ∀ z, z ∈ A ↔ ‖ι z‖ ≤ 1 :=
    ⟨(NormedField.valuation.comap ι).valuationSubring, fun _ => .rfl⟩
  have norm (n : ℤ) : ‖ι n‖ = ‖(n : ℚ_[ℓ])‖ := by
    rw [map_intCast, ← map_intCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap']
  refine ⟨A, fun top => ((hA ((ℓ : ℤ) : F)⁻¹).1 (top.ge trivial)).not_gt ?_, fun z hz => (hA z).2 ?_⟩
  · rw [map_inv₀, norm_inv, norm, Int.cast_natCast, Padic.norm_p, inv_inv]
    exact_mod_cast hℓ.one_lt
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A)).1 (integral z).tower_top
  have le := (hA (d z • z)).1 (hy ▸ y.2)
  rw [zsmul_eq_mul, map_mul, norm_mul, norm] at le
  refine (le_mul_of_one_le_left (norm_nonneg _) (not_lt.1 fun h => hd z ?_)).trans le
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Padic.norm_intCast_lt_one_iff.1 h) (Finset.sup_le_iff.1 lt z hz)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
