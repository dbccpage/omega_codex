import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.NormalForm
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

def adicCompletionEval (n : ℕ) (y : AnnulusBaseChange p R) := AdicCompletion.evalₐ (Ideal.span {AnnulusTensorVariable p R}) n y

def tl (n : ℕ) (y : AnnulusBaseChange p R) : AnnulusTensor p R := Function.surjInv Ideal.Quotient.mk_surjective (adicCompletionEval n y)

theorem mk_truncationLift_eq_eval (n : ℕ) (y : AnnulusBaseChange p R) : Ideal.Quotient.mk _ (tl n y) = adicCompletionEval n y := Function.surjInv_eq _ _

theorem ev_add (n : ℕ) (y y' : AnnulusBaseChange p R) : adicCompletionEval n (y + y') = adicCompletionEval n y + adicCompletionEval n y' := map_add _ _ _
theorem ev_mul (n : ℕ) (y y' : AnnulusBaseChange p R) : adicCompletionEval n (y * y') = adicCompletionEval n y * adicCompletionEval n y' := map_mul _ _ _
theorem ev_sub (n : ℕ) (y y' : AnnulusBaseChange p R) : adicCompletionEval n (y - y') = adicCompletionEval n y - adicCompletionEval n y' := map_sub _ _ _
theorem ev_pow (n m : ℕ) (y : AnnulusBaseChange p R) : adicCompletionEval n (y ^ m) = adicCompletionEval n y ^ m := map_pow _ _ _

theorem ev_of (n : ℕ) (s : AnnulusTensor p R) :
    adicCompletionEval n (AdicCompletion.of (Ideal.span {AnnulusTensorVariable p R}) (AnnulusTensor p R) s) = Ideal.Quotient.mk _ s := by
  rw [adicCompletionEval, AdicCompletion.evalₐ_of]

theorem ιQ_eq (r : R) : ιQ p R r = AdicCompletion.of (Ideal.span {AnnulusTensorVariable p R}) (AnnulusTensor p R) (iR p R r) := by
  rw [ιQ, RingHom.comp_apply, iRC, PadicHodge.compMap_of]; rfl

theorem ev_ιQ (n : ℕ) (r : R) : adicCompletionEval n (ιQ p R r) = Ideal.Quotient.mk _ (iR p R r) := by
  rw [ιQ_eq, ev_of]

theorem ev_annulusBaseChangeX (n : ℕ) : adicCompletionEval n (AnnulusBaseChangeX p R) = Ideal.Quotient.mk _ (AnnulusTensorVariable p R) := ev_ιQ n _

theorem ev_act (n : ℕ) (g : Γ p) (y : AnnulusBaseChange p R) :
    adicCompletionEval n (annulusBaseChangeAction p R g y) = Ideal.Quotient.mk _ (annulusTensorAction p R g (tl n y)) := by
  rw [adicCompletionEval, annulusBaseChangeAction, PadicHodge.evalₐ_compMap, PadicHodge.compLev, RingHom.comp_apply]
  change Ideal.quotientMap _ _ _ (adicCompletionEval n y) = _
  rw [← mk_truncationLift_eq_eval, Ideal.quotientMap_mk]
  rfl

theorem ev_smul (n : ℕ) (c : AnnulusTensor p R) (w : AnnulusBaseChange p R) :
    adicCompletionEval n (c • w) = Ideal.Quotient.mk _ c * adicCompletionEval n w := by
  rw [adicCompletionEval, map_smul]; change c • adicCompletionEval n w = _; rw [← mk_truncationLift_eq_eval]; rfl

theorem ker_ev (n : ℕ) (y : AnnulusBaseChange p R) (hy : adicCompletionEval n y = 0) : y ∈ Ideal.span {AnnulusBaseChangeX p R} ^ n := by
  have h1 : y ∈ LinearMap.ker (AdicCompletion.eval (Ideal.span {AnnulusTensorVariable p R}) (AnnulusTensor p R) n) := by
    rw [LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval (Ideal.span {AnnulusTensorVariable p R}) y
      (by rw [smul_eq_mul, Ideal.mul_top])]
    change Ideal.Quotient.factor _ (adicCompletionEval n y) = 0
    rw [hy, map_zero]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)] at h1
  refine Submodule.smul_induction_on h1 ?_ ?_
  · intro s hs w _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hs
    obtain ⟨c, rfl⟩ := hs
    have e : (c * AnnulusTensorVariable p R ^ n) • w = AnnulusBaseChangeX p R ^ n * (c • w) := by
      refine AdicCompletion.ext_evalₐ fun k => ?_
      change adicCompletionEval k _ = adicCompletionEval k _
      rw [ev_smul, ev_mul, ev_pow, ev_annulusBaseChangeX, ev_smul, map_mul, map_pow]; ring
    rw [e, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro a b ha hb; exact Ideal.add_mem _ ha hb

end
end ArtinGaloisProofs.CircleQuotientSplitting
