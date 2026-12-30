import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.ComplexDeterminantTwist
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.RealDeterminantTwist
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.RealPlaceDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.InfinitesimalCharacterShift
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem normAt_one (a : Ad k) (w' : InfinitePlace k) (h1 : a.1 w' = 1) :
    mixedEmbedding.normAtPlace w' (pinf a) = 1 := by
  have h := GeneralLinearForms.Proofs₂.RealPlaceCoordinate.placeCoord_infPart_eq_one w' a h1
  unfold cz at h
  by_cases hr : w'.IsReal
  · rw [dif_pos hr] at h
    rw [mixedEmbedding.normAtPlace_apply_of_isReal hr]
    have : (pinf a).1 ⟨w', hr⟩ = 1 := by exact_mod_cast h
    rw [this, norm_one]
  · rw [dif_neg hr] at h
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp hr), h, norm_one]

theorem norm_pinf_eq_abs_of_isReal (w : InfinitePlace k) (hw : w.IsReal) (e : w.Completion ≃+* ℝ) (a : Ad k) (x : ℝ)
    (hx : a.1 w = e.symm x) (h1 : ∀ w' ≠ w, a.1 w' = 1) : mixedEmbedding.norm (pinf a) = |x| := by
  have h0 : (pinf a).1 ⟨w, hw⟩ = x := by
    have h := GeneralLinearForms.Proofs₂.RealPlaceCoordinate.cz_pinf_eq_of_isReal w hw e a x hx
    unfold cz at h
    rw [dif_pos hw] at h
    exact_mod_cast h
  have hm : w.mult = 1 := by unfold InfinitePlace.mult; simp [hw]
  rw [mixedEmbedding.norm_apply, Finset.prod_eq_single w (fun b _ hb => by rw [normAt_one a b (h1 _ hb), one_pow])
    (fun h => absurd (Finset.mem_univ _) h), mixedEmbedding.normAtPlace_apply_of_isReal hw, h0, hm, pow_one,
    Real.norm_eq_abs]

theorem norm_pinf_eq_norm_sq_of_isComplex (τ : k →+* ℂ) (hw : (InfinitePlace.mk τ).IsComplex) (e : (InfinitePlace.mk τ).Completion ≃+* ℂ)
    (he : Continuous e) (hτ : ∀ x : k, e (algebraMap k _ x) = τ x) (a : Ad k) (x : ℂ)
    (hx : a.1 (InfinitePlace.mk τ) = e.symm x) (h1 : ∀ w' ≠ InfinitePlace.mk τ, a.1 w' = 1) :
    mixedEmbedding.norm (pinf a) = ‖x‖ ^ 2 := by
  have h0 : ‖(pinf a).2 ⟨InfinitePlace.mk τ, hw⟩‖ = ‖x‖ := by
    have h := GeneralLinearForms.Proofs₂.ComplexPlaceCoordinate.cz_pinf_eq_Psi (InfinitePlace.mk τ) a
    unfold cz at h
    rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)] at h
    rw [h]
    show ‖extensionEmbedding (InfinitePlace.mk τ) (a.1 (InfinitePlace.mk τ))‖ = _
    rw [hx, GeneralLinearForms.Proofs₂.ComplexPlaceCoordinate.ext_eq τ e he hτ, RingEquiv.apply_symm_apply, GeneralLinearForms.GodementJacquet.NormPreservingTwist.norm_conditionalTwist]
  have hm : (InfinitePlace.mk τ).mult = 2 := by
    unfold InfinitePlace.mult; rw [if_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)]
  rw [mixedEmbedding.norm_apply, Finset.prod_eq_single (InfinitePlace.mk τ)
    (fun b _ hb => by rw [normAt_one a b (h1 _ hb), one_pow]) (fun h => absurd (Finset.mem_univ _) h),
    mixedEmbedding.normAtPlace_apply_of_isComplex hw, h0, hm]

theorem det_jInf_complex (w : InfinitePlace k) (e : w.Completion ≃+* ℂ) (h : GL (Fin n) ℂ) :
    (GeneralLinearGroup.det (infinitePlaceEmbedding w e h : G k n)).val =
      1 + (Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm (h.val.det - 1)), 0) := by
  rw [GeneralLinearGroup.val_det_apply]
  exact GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb _ h

theorem fin_one (a : (Ad k)ˣ) (hd : ∃ P, a.val = 1 + (P, 0)) : ∏ᶠ v, ‖pv v a.val‖ = 1 := by
  obtain ⟨P, hP⟩ := hd
  have hf : ∀ v, ‖pv v a.val‖ = 1 := fun v => by
    rw [hP]
    show ‖(1 : Ad k).2 v + 0‖ = 1
    rw [add_zero]
    exact norm_one
  rw [finprod_congr hf, finprod_one]

theorem ln_det_jInf_real (w : InfinitePlace k) (hw : w.IsReal) (e : w.Completion ≃+* ℝ) (h : GL (Fin n) ℝ) :
    ln (GeneralLinearGroup.det (infinitePlaceEmbedding w e h : G k n)) = Real.log h.val.det := by
  have hd := GeneralLinearForms.GodementJacquet.NormPreservingTwist.det_jInf_real w e h
  unfold ln
  rw [fin_one _ ⟨_, hd⟩, mul_one, norm_pinf_eq_abs_of_isReal w hw e _ h.val.det ?_ ?_, Real.log_abs]
  · rw [hd]
    show (1 : w.Completion) + Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm (h.val.det - 1)) w = _
    rw [Pi.single_eq_same, map_sub, map_one]
    ring
  · intro w' hne
    rw [hd]
    show (1 : w'.Completion) + Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm (h.val.det - 1)) w' = 1
    rw [Pi.single_eq_of_ne hne, add_zero]

theorem ln_det_jInf_complex (τ : k →+* ℂ) (hw : (InfinitePlace.mk τ).IsComplex) (e : (InfinitePlace.mk τ).Completion ≃+* ℂ)
    (he : Continuous e) (hτ : ∀ x : k, e (algebraMap k _ x) = τ x) (h : GL (Fin n) ℂ) :
    ln (GeneralLinearGroup.det (infinitePlaceEmbedding (InfinitePlace.mk τ) e h : G k n)) = 2 * Real.log ‖h.val.det‖ := by
  have hd := det_jInf_complex (InfinitePlace.mk τ) e h
  unfold ln
  rw [fin_one _ ⟨_, hd⟩, mul_one, norm_pinf_eq_norm_sq_of_isComplex τ hw e he hτ _ h.val.det ?_ ?_, Real.log_pow]
  · push_cast; ring
  · rw [hd]
    show (1 : (InfinitePlace.mk τ).Completion) + Pi.single (M := fun w : InfinitePlace k => w.Completion)
      (InfinitePlace.mk τ) (e.symm (h.val.det - 1)) (InfinitePlace.mk τ) = _
    rw [Pi.single_eq_same, map_sub, map_one]
    ring
  · intro w' hne
    rw [hd]
    show (1 : w'.Completion) + Pi.single (M := fun w : InfinitePlace k => w.Completion)
      (InfinitePlace.mk τ) (e.symm (h.val.det - 1)) w' = 1
    rw [Pi.single_eq_of_ne hne, add_zero]

end GeneralLinearForms.GodementJacquet.InfinitesimalCharacterShift
