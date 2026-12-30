import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Strictness.Regularity
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
open scoped TensorProduct
namespace ArtinGaloisProofs.strict
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eq_pow_mul_of_mem_span_pow (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] (k : ℕ) (r : R)
    (hiR : iR p R r ∈ Ideal.span {AnnulusTensorVariable p R} ^ k) :
    ∃ y : AnnulusTensor p R, iR p R r = AnnulusTensorVariable p R ^ k * y := by
  have : (Ideal.span {AnnulusTensorVariable p R}).IsTwoSided := ⟨fun {a} b ha => by
    have e : a * b = b * a := mul_comm a b
    rw [e]; exact Ideal.mul_mem_left _ b ha⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hiR
  obtain ⟨y, hy⟩ := hiR
  have e : y * AnnulusTensorVariable p R ^ k = AnnulusTensorVariable p R ^ k * y := mul_comm y (AnnulusTensorVariable p R ^ k)
  exact ⟨y, by rw [← hy, e]⟩

theorem tmul_zero_of (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] (k : ℕ) (r : R)
    (hXk : PolynomialVariableImage p R ^ k ∈ Ideal.span {PolynomialVariableImage p R} ^ k) (hy : ∃ y : AnnulusTensor p R, iR p R r = AnnulusTensorVariable p R ^ k * y) :
    (Ideal.Quotient.mk (Ideal.span {PolynomialVariableImage p R} ^ k) r) ⊗ₜ[Polynomial ℤ_[p]] (1 : Q p) = 0 := by
  obtain ⟨y, hy⟩ := hy
  have h1 := congrArg (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ (Polynomial ℤ_[p]) (Ideal.span {PolynomialVariableImage p R} ^ k))
    (AlgHom.id (Polynomial ℤ_[p]) (Q p))) hy
  rw [map_mul, map_pow, AnnulusTensorVariable, baseChangeInclusion_apply_eq_tmul_one, baseChangeInclusion_apply_eq_tmul_one, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.tmul_pow, map_one, one_pow, ← map_pow, Ideal.Quotient.mkₐ_eq_mk,
    (Ideal.Quotient.eq_zero_iff_mem).2 hXk, TensorProduct.zero_tmul, zero_mul] at h1
  rw [← h1]
end
end ArtinGaloisProofs.strict
