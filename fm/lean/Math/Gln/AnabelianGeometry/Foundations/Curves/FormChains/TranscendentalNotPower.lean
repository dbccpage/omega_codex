import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.FractionNotPower

open MvPolynomial

theorem frac_not_pow {p : ℕ} (hp : p.Prime) {ι F : Type} [Field F] [CharP F p] (a : ι)
    (v : FractionRing (MvPolynomial ι F)) :
    v ^ p ≠ algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (X a) := by
  intro hv
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι F) v
  have hg0 : algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) g ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hg
  rw [div_pow, div_eq_iff (pow_ne_zero _ hg0), ← map_pow, ← map_pow, ← map_mul] at hv
  have h1 : f ^ p = X a * g ^ p := IsFractionRing.injective _ _ hv
  have h2 := congrArg (pderiv a) h1
  have hpz : ∀ z : MvPolynomial ι F, p • z = 0 := by
    intro z
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self] at h2
  simp only [hpz, smul_zero, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at h2
  have : g = 0 := pow_eq_zero_iff hp.ne_zero |>.1 h2.symm
  exact nonZeroDivisors.ne_zero hg this

theorem not_pow {p : ℕ} (hp : p.Prime) {ι E F : Type} [Field E] [Field F] [CharP F p] [Algebra F E]
    {x : ι → E} (hx : AlgebraicIndependent F x) (a : ι) (u : E)
    (hu : u ∈ IntermediateField.adjoin F (Set.range x)) : u ^ p ≠ x a := by
  intro h
  have hxa : x a ∈ IntermediateField.adjoin F (Set.range x) :=
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  apply frac_not_pow hp a (hx.aevalEquivField.symm ⟨u, hu⟩)
  apply hx.aevalEquivField.injective
  rw [map_pow, AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [hx.aevalEquivField_algebraMap_apply_coe, aeval_X]
  simp [h]

end PadicSections.G.FractionNotPower
