import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.BasisOverAinf
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.CoefficientKernelImage
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_u : WittVector.constantCoeff (u p) = tiltOfP p := by
  simp [u, tm]

theorem cc_σA (g : Γ p) (c : Ainf p) : WittVector.constantCoeff (σA g c) = σF g (WittVector.constantCoeff c) := by
  change (WittVector.map (σF g) c).coeff 0 = _
  rw [WittVector.map_coeff]; rfl

theorem constantCoeff_teichmuller₂ (x : Fl p) : WittVector.constantCoeff (tm x) = x := WittVector.teichmuller_coeff_zero p x

def coefficientMapAddHom (z : Fl p) (n : ℤ) : Fl p →+ Fl p where
  toFun := fC z n
  map_zero' := coefficientMap_zero z n
  map_add' := fC_map_add z n

def fL (z : Fl p) : ArtinGalois.FrobeniusAnnulusCircle.Circ p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p :=
  Finsupp.liftAddHom fun n => (Finsupp.singleAddHom n).comp (coefficientMapAddHom z n)

theorem fL_single_eq_single_fC (z : Fl p) (n : ℤ) (c : Fl p) : fL z (Finsupp.single n c) = Finsupp.single n (fC z n c) := by
  rw [fL, Finsupp.liftAddHom_apply_single]; rfl

theorem coefficientwiseMap_apply (z : Fl p) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (n : ℤ) : fL z x n = fC z n (x n) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [coefficientMap_zero]
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, fC_map_add]
  | single m c =>
    rw [fL_single_eq_single_fC, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [coefficientMap_zero]

def Phi (z : Fl p) : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p :=
  (fL z).comp ((Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff : Ainf p →+* Fl p).toAddMonoidHom).comp cf)

theorem Phi_gen (z : Fl p) (n : ℤ) (c : Ainf p) :
    Phi z (algebraMap (Ainf p) (Q p) c * AinfBasisElement n) = Finsupp.single n (fC z n (WittVector.constantCoeff c)) := by
  simp only [Phi, AddMonoidHom.comp_apply, coeffs_algebraMap_mul_basis, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, fL_single_eq_single_fC]

theorem Phi_apply (z : Fl p) (q : Q p) (n : ℤ) :
    Phi z q n = fC z n (WittVector.constantCoeff (cf q n)) := by
  simp only [Phi, AddMonoidHom.comp_apply, coefficientwiseMap_apply, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]

theorem mulX_one_add (z : Fl p) (a b : ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (a + b) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 a + ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 b := by
  simp only [ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow, smul_add, Finsupp.mapDomain_add]

theorem mulX_one_single (z : Fl p) (n : ℤ) (e : Fl p) :
    ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (Finsupp.single n e) = Finsupp.single (n + 1) (ArtinGalois.FrobeniusAnnulusCircle.varpi z * e) := by
  rw [ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow, pow_one, Finsupp.smul_single, smul_eq_mul, Finsupp.mapDomain_single]
  simp

theorem Phi_X (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (q : Q p) : Phi z (X p * q) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (Phi z q) := by
  induction q using Q_ind with
  | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mulX_one_add]
  | hgen n c =>
    rw [X_gen, Phi_gen, Phi_gen, mulX_one_single, ← fC_add_one_mul_eq_varpi_mul z hz n, map_mul, mul_comm (WittVector.constantCoeff c)]
    congr 3
    split_ifs <;> simp only [map_pow, constantCoeff_u]

theorem Phi_act (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (g : Γ p) (q : Q p) :
    Phi z (annulusGaloisAction p g q) = ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (Phi z q) := by
  induction q using Q_ind with
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb, mapW_add]
  | hgen n c =>
    rw [act_gen, Phi_gen, Phi_gen, mapW_single, ← fC_galois_action z hz g n]
    simp only [map_mul, map_pow, cc_σA, constantCoeff_teichmuller₂]

theorem Phi_surj (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) : Function.Surjective (Phi z) := by
  intro y
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hb
    exact ⟨x + w, map_add _ _ _⟩
  | single n e =>
    obtain ⟨c, hc⟩ := fC_surjective z hz n e
    exact ⟨algebraMap (Ainf p) (Q p) (tm c) * AinfBasisElement n, by rw [Phi_gen, constantCoeff_teichmuller₂, hc]⟩

theorem Phi_p (z : Fl p) (a : Q p) : Phi z ((p : Q p) * a) = 0 := by
  rw [← nsmul_eq_mul, map_nsmul]
  refine Finsupp.ext fun n => ?_
  rw [Finsupp.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero (Fl p) p, zero_mul, Finsupp.coe_zero, Pi.zero_apply]

theorem Phi_poly (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (r : Polynomial ℤ_[p]) :
    Phi z (algebraMap (Polynomial ℤ_[p]) (Q p) r) = 0 := by
  induction r using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | monomial n a =>
    rw [poly_gen, Phi_gen, map_mul, map_pow, constantCoeff_u]
    change Finsupp.single _ (fC z n (chi a * tiltOfP p ^ n)) = 0
    rw [fC_mul_pflat_pow_eq_zero z hz n (chi a) (chi_frob a), Finsupp.single_zero]

def IsPolynomialModP (q : Q p) : Prop := ∃ (a : Q p) (r : Polynomial ℤ_[p]), q = (p : Q p) * a + algebraMap _ (Q p) r

theorem ker_term (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (n : ℤ) (c : Ainf p)
    (h : fC z n (WittVector.constantCoeff c) = 0) : IsPolynomialModP (algebraMap (Ainf p) (Q p) c * AinfBasisElement n) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    obtain ⟨κ, hκ, hc⟩ := exists_eq_mul_pflat_pow_of_fC_eq_zero z hz k _ h
    obtain ⟨a, ha⟩ := fix_lift κ hκ
    have h0 : WittVector.constantCoeff (c - algebraMap ℤ_[p] (Ainf p) a * u p ^ k) = 0 := by
      rw [map_sub, map_mul, map_pow, constantCoeff_u]
      change WittVector.constantCoeff c - chi a * tiltOfP p ^ k = 0
      rw [ha, hc, sub_self]
    obtain ⟨y, hy⟩ := witt_dvd _ h0
    refine ⟨algebraMap (Ainf p) (Q p) y * AinfBasisElement k, Polynomial.monomial k a, ?_⟩
    rw [poly_gen]
    have e : c = y * p + algebraMap ℤ_[p] (Ainf p) a * u p ^ k := by rw [← hy]; ring
    rw [e, map_add, map_mul, map_natCast]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
    obtain ⟨y, hy⟩ := witt_dvd c (eq_zero_of_fC_neg_succ_eq_zero z k _ h)
    exact ⟨algebraMap (Ainf p) (Q p) y * AinfBasisElement _, 0, by rw [hy, map_mul, map_natCast, map_zero, add_zero]; ring⟩

theorem Phi_ker (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (q : Q p) : Phi z q = 0 ↔ IsPolynomialModP q := by
  constructor
  · intro h
    have hc : ∀ n, fC z n (WittVector.constantCoeff (cf q n)) = 0 := fun n => by
      rw [← Phi_apply, h]; rfl
    rw [← normalForm_coeffs q]
    have hx : nf (cf q) = ∑ n ∈ (cf q).support, nf (Finsupp.single n (cf q n)) := by
      conv_lhs => rw [← Finsupp.sum_single (cf q)]
      rw [Finsupp.sum, map_sum]
    rw [hx]
    refine Finset.sum_induction _ IsPolynomialModP ?_ ⟨0, 0, by simp⟩ ?_
    · rintro x y ⟨a1, r1, rfl⟩ ⟨a2, r2, rfl⟩
      exact ⟨a1 + a2, r1 + r2, by rw [map_add]; ring⟩
    · intro n _
      rw [nf_single]
      exact ker_term z hz n _ (hc n)
  · rintro ⟨a, r, rfl⟩
    rw [map_add, Phi_p, Phi_poly z hz, add_zero]

end
end ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
