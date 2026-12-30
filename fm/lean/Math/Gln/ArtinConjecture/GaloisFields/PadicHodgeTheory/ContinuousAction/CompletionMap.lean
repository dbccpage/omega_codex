import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
open scoped TensorProduct
namespace ArtinGaloisProofs.ContinuousActionOnCompletion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ratio_mul (g h : Γ p) : (ratio p (g * h) : Fl p) = ratio p g * σF g (ratio p h) := by
  have e1 := good p (g * h)
  rw [σF_mul, good p h, map_mul, good p g] at e1
  have e2 : tiltOfP p * ((ratio p (g * h) : Fl p) - ratio p g * σF g (ratio p h)) = 0 := by
    rw [mul_sub, ← e1]; ring
  rcases mul_eq_zero.1 e2 with h0 | h0
  · exact absurd h0 PadicHodge.pFlat_ne_zero₇
  · exact sub_eq_zero.1 h0

theorem ratio_inv_mul (g h : Γ p) : (((ratio p (g * h))⁻¹ : (Fl p)ˣ) : Fl p) =
    σF g (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p) * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) := by
  have e := ratio_mul g h
  have ha : (ratio p (g * h) : Fl p) * (((ratio p (g * h))⁻¹ : (Fl p)ˣ) : Fl p) = 1 := Units.mul_inv _
  have hb : (ratio p g : Fl p) * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := Units.mul_inv _
  have hc : σF g (ratio p h : Fl p) * σF g (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  linear_combination (-(((ratio p (g * h))⁻¹ : (Fl p)ˣ) : Fl p)) * hb +
    (-(((ratio p (g * h))⁻¹ : (Fl p)ˣ) : Fl p) * (ratio p g : Fl p) * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) * hc +
    (σF g (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p) * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) * ha +
    (-(((ratio p (g * h))⁻¹ : (Fl p)ˣ) : Fl p) * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) *
      σF g (((ratio p h)⁻¹ : (Fl p)ˣ) : Fl p)) * e

theorem galois_teichmuller₂ (g : Γ p) (x : Fl p) : σA g (tm x) = tm (σF g x) := by
  change WittVector.map (σF g) (WittVector.teichmuller p x) = _
  rw [WittVector.map_teichmuller]

theorem teichmuller_mul_tilt₂ (x y : Fl p) : tm (x * y) = tm x * tm y := map_mul (WittVector.teichmuller p) x y

theorem actPre_mul (g h : Γ p) (x : Pre p) : actPre p (g * h) x = actPre p g (actPre p h x) := by
  have key : actPre p (g * h) = (actPre p g).comp (actPre p h) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, actPre_C, σA_mul]
    · fin_cases i
      · simp only [Fin.zero_eta, RingHom.comp_apply, actPre_X_zero, map_mul, actPre_C, galois_teichmuller₂, ratio_inv_mul]
        ring
      · simp only [Fin.mk_one, RingHom.comp_apply, actPre_X1, map_mul, map_pow, actPre_C, galois_teichmuller₂, ratio_mul]
        ring
  rw [key, RingHom.comp_apply]

theorem annulusAction_mul₂ (g h : Γ p) (q : Q p) : annulusGaloisAction p (g * h) q = annulusGaloisAction p g (annulusGaloisAction p h q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [annulusGaloisAction_mk, annulusGaloisAction_mk, annulusGaloisAction_mk, actPre_mul]

variable (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

theorem annulusTensorAction_tmul (g : Γ p) (r : R) (q : Q p) : annulusTensorAction p R g (r ⊗ₜ q) = r ⊗ₜ annulusGaloisAction p g q := by
  change Algebra.TensorProduct.map (AlgHom.id R R) (annulusActionPolynomial p g) (r ⊗ₜ q) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

theorem annulusTensorAction_mul (g h : Γ p) (x : AnnulusTensor p R) : annulusTensorAction p R (g * h) x = annulusTensorAction p R g (annulusTensorAction p R h x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r q => rw [annulusTensorAction_tmul, annulusTensorAction_tmul, annulusTensorAction_tmul, annulusAction_mul₂]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem annulusBaseChangeAction_mul (g h : Γ p) (y : AnnulusBaseChange p R) : annulusBaseChangeAction p R (g * h) y = annulusBaseChangeAction p R g (annulusBaseChangeAction p R h y) := by
  rw [annulusBaseChangeAction, annulusBaseChangeAction, annulusBaseChangeAction]
  exact (compMap_comp _ _ _ _ _ _ _ _ _ (fun x => (annulusTensorAction_mul R g h x).symm) y).symm

def toAdicCompletionHom {S : Type} [CommRing S] (I : Ideal S) : S →+* AdicCompletion I S := algebraMap S (AdicCompletion I S)

theorem annulusBaseChangeAction_of (g : Γ p) (y : AnnulusTensor p R) :
    annulusBaseChangeAction p R g (toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) y) = toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) (annulusTensorAction p R g y) := by
  rw [annulusBaseChangeAction]; exact compMap_of _ _ _ _ y

theorem ιQ_eq (o : R) : ιQ p R o = toAdicCompletionHom (Ideal.span {AnnulusTensorVariable p R}) (o ⊗ₜ 1) := by
  rw [ιQ, RingHom.comp_apply, iRC, compMap_of, baseChangeInclusion_apply_eq_tmul_one]; rfl

theorem annulusBaseChangeAction_ιQ (g : Γ p) (o : R) : annulusBaseChangeAction p R g (ιQ p R o) = ιQ p R o := by
  rw [ιQ_eq, annulusBaseChangeAction_of, annulusTensorAction_tmul, map_one]

theorem annulusBaseChangeAction_annulusBaseChangeX (g : Γ p) : annulusBaseChangeAction p R g (AnnulusBaseChangeX p R) = AnnulusBaseChangeX p R := annulusBaseChangeAction_ιQ R g _

end
end ArtinGaloisProofs.ContinuousActionOnCompletion
