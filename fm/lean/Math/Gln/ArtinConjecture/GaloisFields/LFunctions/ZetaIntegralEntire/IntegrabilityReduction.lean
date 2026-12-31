import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.Pullback
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.MellinEntire
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma dete_continuous : Continuous X.detProduct₂ := by
  unfold Setup.detProduct₂ ArtinGalois.Z.hm
  fun_prop

lemma meas_m : Measurable X.m := by
  have h2 : Measurable fun z : X.Z => Setup.adet z.2.out :=
    (show Measurable fun q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => Setup.adet q.out from fun _ _ => MeasurableSpace.measurableSet_top).comp
      measurable_snd
  exact ((dete_continuous X).measurable.comp measurable_fst).mul h2

lemma measurableSet_slab_of_isFD {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) : MeasurableSet (X.slab D) :=
  hD.1.inter ((measurableSet_le measurable_const (meas_m X)).inter (measurableSet_le (meas_m X) measurable_const))

lemma coneDeterminant_pos_of_mem_cone {x : X.H} (hx : x ∈ X.cone) : 0 < X.detProduct₂ x :=
  Finset.prod_pos fun σ _ => (Complex.pos_iff.mp ((hx σ).det_pos)).1

lemma zero_lt_adelicDet (a : FiniteAdelicGeneralLinear₂ K N) : 0 < Setup.adet a := by
  unfold Setup.adet
  refine finprod_induction (fun t : ℝ => 0 < t) one_pos (fun _ _ => mul_pos) fun w => norm_pos_iff.mpr ?_
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  exact Units.ne_zero _

lemma m_pos {z : X.Z} (hz : z.1 ∈ X.cone) : 0 < X.m z := mul_pos (coneDeterminant_pos_of_mem_cone X hz) (zero_lt_adelicDet _)

def ZetaIntegrandIntegrableOn : Prop := T1a → ThetaDecayAtZero → PullbackHasSum → Quo → QuotientUnfoldingLintegral → ForallSetupsDomainsForms fun _ _ _ _ X D η' η =>
  ∀ φ, X.IsTest φ → ∀ s, IntegrableOn (X.itg φ η' η s) (X.slab D ×ˢ D) (X.μ.prod X.μ)

theorem s1M_of_zetaIntegrandIntegrableOn (h : ZetaIntegrandIntegrableOn) : S1M := by
  intro h1 h2 h3 h4 h5 K _ _ N X D η' η hD h' hη φ hφ
  have hI := h h1 h2 h3 h4 h5 K N X D η' η hD h' hη φ hφ
  refine ⟨hI, ?_⟩
  have hpos : ∀ᵐ z ∂(X.μ.prod X.μ).restrict (X.slab D ×ˢ D), 0 < X.m z.2 / X.m z.1 :=
    ae_restrict_of_forall_mem ((measurableSet_slab_of_isFD X hD).prod hD.1) fun z hz =>
      div_pos (m_pos X (hD.2.1 _ hz.2)) (lt_of_lt_of_le one_pos hz.1.2.1)
  exact diff_of_int' (X.itg φ η' η) (fun z => X.m z.2 / X.m z.1)
    (fun s z => by simp only [Setup.itg, Complex.cpow_zero, one_mul]) hpos hI

end ArtinGaloisProofs.ThetaIntegralHolomorphy
