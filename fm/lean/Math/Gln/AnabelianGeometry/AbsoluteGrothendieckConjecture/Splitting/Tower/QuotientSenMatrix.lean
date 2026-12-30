import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.AbelianisationQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.ActionContinuity

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
open AbsoluteGrothendieck.L0 (form)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem form_action_eq_form_matrix {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form c (acZ p act σ a) = form (fun i => ∑ j, GaussFieldAbelConverse.zc p (openActionMatrixEntry p act σ i j) * c j) a := by
  simp only [form, acZ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem inertia_smul_padicInt_coe (σ : padicInertiaSubgroup p) (t : ℤ_[p]) : σ • GaussFieldAbelConverse.zc p t = GaussFieldAbelConverse.zc p t :=
  SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_alg p σ _

theorem tw_smul_form {h : ℕ} (σ : padicInertiaSubgroup p) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    σ • form c a = form (fun i => σ • c i) a := by
  simp only [form, SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_sum, SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_mul, inertia_smul_padicInt_coe]

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_senMatrix_on_quotient (hG : GalHypS p H0 F ρ) {W : Subgroup F} (hW : IsOpen (W : Set F)) (Y : Submodule ℂ_[p] (ContinuousPadicComplexHoms p W))
    {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]} (hP : Pair p ρ W act ab) (hdim : h = Module.finrank ℂ_[p] Y)
    (hYab : ∀ φ : ContinuousPadicComplexHoms p W, φ ∈ Y ↔ ∃ c, ∀ v : W, (φ : W → ℂ_[p]) v = form c (ab v)) :
    ∃ N, OpenSubgroupModule.Lat p act N := by
  classical
  have : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p W) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG W hW
  obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen p hG W hW
  obtain ⟨Hb, ι, _, bs, wb, hHbo, hHb0, hKb, hwb⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_basis ρ hG.2.2.2.2.2 W hW
  let HE := act.G ⊓ Hb
  have hHEo : IsOpen (HE : Set (padicInertiaSubgroup p)) := by rw [Subgroup.coe_inf]; exact act.G_open.inter hHbo
  have hHE0 : HE ≤ H0 := inf_le_left.trans hP.1
  have hKE : actionPreservesSubgroup p ρ HE W := SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_keeps_mono p ρ inf_le_left hP.2.1
  let Φ := ab_Phi hP.2.2.1
  let E : Submodule ℂ_[p] (W → ℂ_[p]) := Y.map (ContinuousPadicComplexHoms p W).subtype
  have hYE : ∀ f, f ∈ E ↔ ∃ c, f = fun v : W => form c (ab v) := fun f => by
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨c, hc⟩ := (hYab φ).1 hφ
      exact ⟨c, funext hc⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Φ c, (hYab _).2 ⟨c, fun v => rfl⟩, rfl⟩
  have hWS : E ≤ SenSplittingMarkedGroup.WeightFunctionSpan p (SenSplittingMarkedGroup.acW p ρ W) HE Set.univ := by
    rintro f ⟨φ, -, rfl⟩
    have e : (φ : W → ℂ_[p]) = ∑ i, bs.repr φ i • ((bs i : ContinuousPadicComplexHoms p W) : W → ℂ_[p]) := by
      funext u
      rw [Finset.sum_apply]
      conv_lhs => rw [← bs.sum_repr φ]
      rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_coe_sum]
      simp only [Pi.smul_apply, smul_eq_mul]
    show (φ : W → ℂ_[p]) ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨wb i, Set.mem_univ _,
      SenSplittingMarkedGroup.CleanQuotientHodgeTate.weightVector_of_eigenvector p ρ hHE0 hKE (SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_eig_mono p ρ inf_le_right (hwb i))⟩)
  have hst : ∀ σ ∈ HE, ∀ f ∈ E, (fun y : W => σ⁻¹ • f (SenSplittingMarkedGroup.acW p ρ W σ y)) ∈ E := by
    intro σ hσ f hf
    obtain ⟨c, rfl⟩ := (hYE f).1 hf
    refine (hYE _).2 ⟨fun i => ∑ j, GaussFieldAbelConverse.zc p (openActionMatrixEntry p act σ i j) * σ⁻¹ • c j, funext fun y => ?_⟩
    have hm : ρ ⟨σ, hHE0 hσ⟩ (y : F) ∈ W := (hKE ⟨σ, hHE0 hσ⟩ hσ y).2 y.2
    show σ⁻¹ • form c (ab (SenSplittingMarkedGroup.acW p ρ W σ y : F)) = _
    rw [SenSplittingMarkedGroup.CleanQuotientHodgeTate.restrictedAction_eq_of_mem p ρ (hHE0 hσ) y hm]
    show σ⁻¹ • form c (ab (ρ ⟨σ, hHE0 hσ⟩ y)) = _
    rw [abelianisation_equivariant hP ⟨σ, hHE0 hσ⟩ hσ.1 y.2, form_action_eq_form_matrix, tw_smul_form]
    congr 1
    funext i
    rw [SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_sum]
    simp only [SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_mul, inertia_smul_padicInt_coe]
  obtain ⟨m, fE, k, hk, hliE, hspE⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.stableSubspaceWeightBasis_holds p W (SenSplittingMarkedGroup.acW p ρ W) HE Set.univ E inferInstance hWS hst
  have hcc : ∀ i, ∃ c, fE i = fun v : W => form c (ab v) := fun i =>
    (hYE _).1 (hspE ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose cc hcc using hcc
  have hm : m = h := by
    have h1 : Module.finrank ℂ_[p] E = m := by
      rw [← hspE, finrank_span_eq_card hliE, Fintype.card_fin]
    have h2 : Module.finrank ℂ_[p] Y = Module.finrank ℂ_[p] E :=
      (Y.equivMapOfInjective _ (Submodule.injective_subtype _)).finrank_eq
    omega
  have hli : LinearIndependent ℂ_[p] cc := by
    refine LinearIndependent.of_comp ((ContinuousPadicComplexHoms p W).subtype ∘ₗ Φ) ?_
    convert hliE using 1
    funext i
    exact (hcc i).symm
  have hwt : ∀ i, WtF p act (k i) (cc i) := fun i => by
    refine (ab_wt hP (k i) (cc i)).2 ⟨HE, hHEo, hHE0, ab_form_hom hP.2.2.1 (cc i), fun σ hσ u hu => ?_⟩
    have := (hk i).2 σ hσ u
    rw [SenSplittingMarkedGroup.CleanQuotientHodgeTate.restrictedAction_eq_of_mem p ρ σ.2 u hu, hcc i] at this
    exact this
  let cc' : Fin h → Fin h → ℂ_[p] := fun i => cc (Fin.cast hm.symm i)
  let k' : Fin h → ℤ := fun i => k (Fin.cast hm.symm i)
  have hli' : LinearIndependent ℂ_[p] cc' := hli.comp _ (Fin.cast_injective _)
  have hwt' : ∀ i, WtF p act (k' i) (cc' i) := fun i => hwt _
  let bsC := Module.Basis.mk hli' (hli'.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let T : (Fin h → ℂ_[p]) →ₗ[ℂ_[p]] (Fin h → ℂ_[p]) := bsC.constr ℂ_[p] fun i => ((k' i : ℤ) : ℂ_[p]) • cc' i
  have hT : ∀ c, Φ (T c) = Th (Φ c) := by
    have e : Φ ∘ₗ T = Th ∘ₗ Φ := bsC.ext fun i => by
      obtain ⟨H1, ho1, hle1, he1⟩ := ab_eig hP (hwt' i)
      show Φ (bsC.constr ℂ_[p] (fun i => ((k' i : ℤ) : ℂ_[p]) • cc' i) (bsC i)) = Th (Φ (bsC i))
      rw [Module.Basis.constr_basis, map_smul, Module.Basis.mk_apply]
      exact (hTh H1 (k' i) (Φ (cc' i)) ho1 (hle1.trans hP.1) (SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_keeps_mono p ρ hle1 hP.2.1) he1).symm
    exact fun c => LinearMap.congr_fun e c
  refine ⟨LinearMap.toMatrix' T, ?_, AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.ht_int hP,
    fun a => (AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.ht_cont hP hG.2.2.2.2.1 a).comp continuous_subtype_val, ⟨cc', k', hli', hwt'⟩,
    fun w c hc => ?_⟩
  · have h2 := (Fact.out : p.Prime).two_le
    have h3 := hG.1
    omega
  · obtain ⟨H1, ho1, hle1, he1⟩ := ab_eig hP hc
    have h1 := hTh H1 w (Φ c) ho1 (hle1.trans hP.1) (SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_keeps_mono p ρ hle1 hP.2.1) he1
    have h2 : Φ (T c) = Φ ((w : ℂ_[p]) • c) := by rw [hT, h1, map_smul]
    rw [LinearMap.toMatrix'_mulVec]
    exact tw_Phi_inj hP.2.2.1 hP.2.2.2.1 h2

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
