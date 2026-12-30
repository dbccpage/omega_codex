import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Strictness.CompletionLevel
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
open scoped TensorProduct
namespace ArtinGaloisProofs.strict
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prime_pow_smul_quotient_eq_zero (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] (k : ℕ)
    (hqk : (p : R) ^ k ∈ Ideal.span {PolynomialVariableImage p R} ^ k) (m : R ⧸ Ideal.span {PolynomialVariableImage p R} ^ k) :
    (p : Polynomial ℤ_[p]) ^ k • m = 0 := by
  rw [Algebra.smul_def, map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {PolynomialVariableImage p R} ^ k)),
    ← map_pow, (Ideal.Quotient.eq_zero_iff_mem).2 hqk, zero_mul]

theorem X_pow_smul_quotient_eq_zero (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] (k : ℕ)
    (hXk : PolynomialVariableImage p R ^ k ∈ Ideal.span {PolynomialVariableImage p R} ^ k) (m : R ⧸ Ideal.span {PolynomialVariableImage p R} ^ k) :
    (Polynomial.X : Polynomial ℤ_[p]) ^ k • m = 0 := by
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, map_pow]
  change Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ k) * m = 0
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 hXk, zero_mul]

theorem tors_Q (hAS2 : ∀ y : N p, (p : Polynomial ℤ_[p]) • y = 0 → y = 0) (x : Q p)
    (hx : (p : Q p) * x ∈ Set.range (algebraMap (Polynomial ℤ_[p]) (Q p))) :
    x ∈ Set.range (algebraMap (Polynomial ℤ_[p]) (Q p)) := by
  obtain ⟨a, ha⟩ := hx
  have h0 := hAS2 (Submodule.Quotient.mk x) (by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, by rw [Algebra.linearMap_apply, ha, Algebra.smul_def, map_natCast]⟩)
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  exact ⟨b, by rw [← hb, Algebra.linearMap_apply]⟩

theorem exists_decomp_of_X_mul {z : Fl p} (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p)
    (hker : ∀ q, Φ q = 0 ↔ ∃ (a : Q p) (r : Polynomial ℤ_[p]), q = (p : Q p) * a + algebraMap _ (Q p) r)
    (hXΦ : ∀ q, Φ (X p * q) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (Φ q)) (x : Q p)
    (hx : ∃ (a : Q p) (r : Polynomial ℤ_[p]),
      algebraMap (Polynomial ℤ_[p]) (Q p) Polynomial.X * x = (p : Q p) * a + algebraMap _ (Q p) r) :
    ∃ (a : Q p) (r : Polynomial ℤ_[p]), x = (p : Q p) * a + algebraMap _ (Q p) r := by
  rw [algebraMap_annulus_X] at hx
  have h0 : Φ (X p * x) = 0 := (hker _).2 hx
  rw [hXΦ] at h0
  exact (hker x).1 (eq_zero_of_mulX_one_eq_zero hz h0)

end
end ArtinGaloisProofs.strict
