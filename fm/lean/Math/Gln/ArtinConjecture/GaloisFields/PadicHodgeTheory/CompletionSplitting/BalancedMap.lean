import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.Additivity
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]
  {z : Fl p} {n : ℕ} {Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p}
  (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hX : PolynomialVariableImage p R ∣ (p : R))

def fB (Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p) : R →+ Q p →+ (Idx p R →₀ CircleQuotientByPow z n) :=
  AddMonoidHom.mk' (fun r => AddMonoidHom.mk'
      (fun q => Psi (z := z) (TruncatedResidueBasis hn hnt hX) (Φ q) (Ideal.Quotient.mk _ r))
      (fun a b => by rw [map_add, Psi_add, LinearMap.add_apply]))
    (fun r s => AddMonoidHom.ext fun q => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add])

theorem balancedMap_apply (r : R) (q : Q p) :
    fB (z := z) hn hnt hX Φ r q = Psi (TruncatedResidueBasis hn hnt hX) (Φ q) (Ideal.Quotient.mk _ r) := rfl

theorem exists_eq_zmodRepr_add_mul (a : ℤ_[p]) : ∃ t : ℤ_[p], a = ((PadicInt.zmodRepr a : ℕ) : ℤ_[p]) + (p : ℤ_[p]) * t := by
  have h := PadicInt.sub_zmodRepr_mem a
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rw [mul_comm, ht]; ring⟩

theorem fB_balanced_aux (h : IsEquivariantCircleMap z Φ) (s : Polynomial ℤ_[p]) (r : R) (q : Q p) :
    fB (z := z) hn hnt hX Φ (algebraMap _ R s * r) q = fB hn hnt hX Φ r (algebraMap _ (Q p) s * q) := by
  induction s using Polynomial.induction_on generalizing r q with
  | C a =>
    obtain ⟨t, ht⟩ := exists_eq_zmodRepr_add_mul a
    set m := PadicInt.zmodRepr a
    have eC : (Polynomial.C a : Polynomial ℤ_[p]) = (m : Polynomial ℤ_[p]) + (p : Polynomial ℤ_[p]) * Polynomial.C t := by
      rw [ht, map_add, map_mul, map_natCast, map_natCast]
    rw [balancedMap_apply, balancedMap_apply, eC]
    have e1 : (Ideal.Quotient.mk (Ideal.span {PolynomialVariableImage p R ^ n, (p : R)})
        (algebraMap _ R ((m : Polynomial ℤ_[p]) + (p : Polynomial ℤ_[p]) * Polynomial.C t) * r) : TruncatedResidueRing p R n) =
          m • Ideal.Quotient.mk _ r := by
      rw [show algebraMap _ R ((m : Polynomial ℤ_[p]) + (p : Polynomial ℤ_[p]) * Polynomial.C t) =
          (m : R) + (p : R) * algebraMap _ R (Polynomial.C t) by simp only [map_add, map_mul, map_natCast]]
      rw [add_mul, mul_assoc, map_add, map_mul, map_mul, map_natCast,
        map_natCast, ← nsmul_eq_mul, ← nsmul_eq_mul, p_smul_Rn, add_zero]
    have e2 : Φ (algebraMap _ (Q p) ((m : Polynomial ℤ_[p]) + (p : Polynomial ℤ_[p]) * Polynomial.C t) * q) = m • Φ q := by
      rw [show algebraMap _ (Q p) ((m : Polynomial ℤ_[p]) + (p : Polynomial ℤ_[p]) * Polynomial.C t) =
          (m : Q p) + (p : Q p) * algebraMap _ (Q p) (Polynomial.C t) by simp only [map_add, map_mul, map_natCast]]
      rw [add_mul, map_add, ← nsmul_eq_mul, map_nsmul, mul_assoc,
        (h.ker ((p : Q p) * (algebraMap _ (Q p) (Polynomial.C t) * q))).2 ⟨_, 0, by rw [map_zero, add_zero]⟩, add_zero]
    rw [e1, e2, map_nsmul, Psi_nsmul, LinearMap.smul_apply]
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, map_add, add_mul, add_mul, map_add, map_add, AddMonoidHom.add_apply, h₁, h₂]
  | monomial k a ih =>
    have hx : ∀ (r : R) (q : Q p), fB (z := z) hn hnt hX Φ (PolynomialVariableImage p R * r) q = fB hn hnt hX Φ r (X p * q) := by
      intro r q
      rw [balancedMap_apply, balancedMap_apply, h.mulX, Psi_X]
    have e3 : algebraMap _ R (Polynomial.C a * Polynomial.X ^ (k + 1)) * r =
        algebraMap _ R (Polynomial.C a * Polynomial.X ^ k) * (PolynomialVariableImage p R * r) := by
      rw [pow_succ, ← mul_assoc, map_mul, PolynomialVariableImage]; ring
    have e4 : algebraMap _ (Q p) (Polynomial.C a * Polynomial.X ^ (k + 1)) * q =
        X p * (algebraMap _ (Q p) (Polynomial.C a * Polynomial.X ^ k) * q) := by
      rw [pow_succ, ← mul_assoc, map_mul, algebraMap_annulus_X]; ring
    rw [e3, ih, hx, e4]

theorem fB_balanced (h : IsEquivariantCircleMap z Φ) (s : Polynomial ℤ_[p]) (r : R) (q : Q p) :
    fB (z := z) hn hnt hX Φ (s • r) q = fB hn hnt hX Φ r (s • q) := by
  rw [Algebra.smul_def, Algebra.smul_def]; exact fB_balanced_aux hn hnt hX h s r q

def Lam (h : IsEquivariantCircleMap z Φ) : AnnulusTensor p R →+ (Idx p R →₀ CircleQuotientByPow z n) :=
  TensorProduct.liftAddHom (fB (z := z) hn hnt hX Φ) (fB_balanced hn hnt hX h)

theorem Lam_tmul (h : IsEquivariantCircleMap z Φ) (r : R) (q : Q p) :
    Lam hn hnt hX h (r ⊗ₜ q) = Psi (TruncatedResidueBasis hn hnt hX) (Φ q) (Ideal.Quotient.mk _ r) := rfl

end
end ArtinGaloisProofs.CircleQuotientSplitting
