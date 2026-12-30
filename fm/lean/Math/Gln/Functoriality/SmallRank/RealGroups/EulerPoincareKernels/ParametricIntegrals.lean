import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.SmoothFunctions
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
section flat
variable {E P Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsLocallyFiniteMeasure ν] {K : Set Z} (hK : IsCompact K) {z : Z → P} (hz : Continuous z)
include hK hz
theorem par_fd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Θ : E × P → F} {Θ' : E × P → E × P →L[ℝ] F}
    (h1 : Continuous Θ') (h2 : ∀ p, HasFDerivAt Θ (Θ' p) p) (a : E) :
    HasFDerivAt (fun a => ∫ h in K, Θ (a, z h) ∂ν) (∫ h in K, (Θ' (a, z h)).comp (ContinuousLinearMap.inl ℝ E P) ∂ν) a := by
  have h3 : Continuous fun p => (Θ' p).comp (ContinuousLinearMap.inl ℝ E P) := h1.clm_comp continuous_const
  have hΘ : Continuous Θ := continuous_iff_continuousAt.2 fun p => (h2 p).continuousAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall a 1).prod (hK.image hz)).exists_bound_of_continuousOn h3.continuousOn
  have : IsFiniteMeasure (ν.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have c1 : ∀ b, Continuous fun h => Θ (b, z h) := fun b => hΘ.comp (continuous_const.prodMk hz)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.closedBall a 1) (bound := fun _ => B)
    (F' := fun b h => (Θ' (b, z h)).comp (ContinuousLinearMap.inl ℝ E P))
    (Metric.closedBall_mem_nhds a one_pos) (.of_forall fun b => (c1 b).aestronglyMeasurable)
    ((c1 a).continuousOn.integrableOn_compact hK)
    (h3.comp (continuous_const.prodMk hz)).aestronglyMeasurable ?_ (integrable_const B)
    (.of_forall fun h b _ => (h2 (b, z h)).comp b (hasFDerivAt_prodMk_left b (z h)))
  filter_upwards [ae_restrict_mem hK.measurableSet] with h hh b hb using hB (b, z h) ⟨hb, h, hh, rfl⟩
theorem contDiff_nat_parametric_setIntegral (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (Θ : E × P → F), ContDiff ℝ n Θ →
      ContDiff ℝ n fun a => ∫ h in K, Θ (a, z h) ∂ν := by
  induction n with
  | zero =>
    intro F _ _ Θ hΘ
    exact contDiff_zero.2 (continuous_parametric_integral_of_continuous (f := fun a h => Θ (a, z h))
      (hΘ.continuous.comp (continuous_fst.prodMk (hz.comp continuous_snd))) hK)
  | succ n ih =>
    intro F _ _ Θ hΘ
    push_cast at hΘ ⊢
    obtain ⟨Θ', h1, h2⟩ := contDiff_succ_iff_hasFDerivAt.1 hΘ
    have h3 : ContDiff ℝ n fun p => (Θ' p).comp (ContinuousLinearMap.inl ℝ E P) := h1.clm_comp contDiff_const
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih _ _ h3, fun a => par_fd ν hK hz h1.continuous h2 a⟩
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Θ : E × P → F} (hΘ : ContDiff ℝ ∞ Θ)
include hΘ
theorem contDiff_infty_parametric_setIntegral : ContDiff ℝ ∞ fun a => ∫ h in K, Θ (a, z h) ∂ν :=
  contDiff_infty.2 fun n => contDiff_nat_parametric_setIntegral ν hK hz n F Θ (contDiff_infty.1 hΘ n)
theorem par_fderiv (a v : E) : fderiv ℝ (fun a => ∫ h in K, Θ (a, z h) ∂ν) a v =
    ∫ h in K, fderiv ℝ (fun a => Θ (a, z h)) a v ∂ν := by
  have c := hΘ.continuous_fderiv (by simp)
  have d := fun p => (hΘ.differentiable (by simp) p).hasFDerivAt
  rw [(par_fd ν hK hz c d a).fderiv, ContinuousLinearMap.integral_apply]
  · refine integral_congr_ae (.of_forall fun h => ?_)
    exact congrArg (fun T : E →L[ℝ] F => T v) ((d (a, z h)).comp a (hasFDerivAt_prodMk_left a (z h))).fderiv.symm
  · exact Continuous.continuousOn ((c.comp (continuous_const.prodMk hz)).clm_comp continuous_const)
      |>.integrableOn_compact hK
end flat
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']
  {L : LG G A} {φ : G → V}
theorem IsLocallySmoothRestriction.glob (h : IsLocallySmoothRestriction L φ) {C : Set G} (hC : IsCompact C) : ∃ F : A → V, ContDiff ℝ ∞ F ∧ ∀ y ∈ C, φ y = F (L.r y) := by
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (modelWithCornersSelf ℝ A) (n := ⊤)
    (t := fun M => {v | ∀ y ∈ C, L.r y = M → v = φ y})
    (fun M v hv w hw a b _ _ hab y hy e => by
      rw [hv y hy e, hw y hy e, ← add_smul, hab, one_smul]) (fun M => by
    by_cases hM : M ∈ L.r '' C
    · obtain ⟨x, -, rfl⟩ := hM
      obtain ⟨F, h1, h2⟩ := h x
      rw [L.emb.isInducing.nhds_eq_comap, eventually_comap] at h2
      exact ⟨_, h2, F, h1.contMDiff.contMDiffOn, fun N hN y _ e => e ▸ (hN y e).symm⟩
    · exact ⟨_, (hC.image L.emb.continuous).isClosed.isOpen_compl.mem_nhds hM, fun _ => 0, contMDiffOn_const,
        fun N hN y hy e => (hN ⟨y, hy, e⟩).elim⟩)
  exact ⟨F, F.contMDiff.contDiff, fun y hy => (hF _ y hy rfl).symm⟩
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  (ν : Measure Z) [IsLocallyFiniteMeasure ν] {B : Z → V →L[ℝ] V'} {g g' : Z → G}
theorem IsLocallySmoothRestriction.par_aux (h : IsLocallySmoothRestriction L φ) (hB : Continuous B) (cB : HasCompactSupport B) (hg : Continuous g) (hg' : Continuous g')
    (x : G) : ∃ F : A → V', ContDiff ℝ ∞ F ∧ (∀ᶠ y in 𝓝 x, ∫ z, B z (φ (g z * y * g' z)) ∂ν = F (L.r y)) ∧
    ∀ (γ : ℝ → G) v, γ 0 = x → HasDerivAt (fun t => L.r (γ t)) v 0 →
      fderiv ℝ F (L.r x) v = ∫ z, B z (deriv (fun t => φ (g z * γ t * g' z)) 0) ∂ν := by
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds x
  obtain ⟨F, h1, h2⟩ := h.glob ((cB.isCompact.prod cN).image
    (f := fun p : Z × G => g p.1 * p.2 * g' p.1) (by fun_prop))
  have hz : Continuous fun z => (B z, L.r (g z), L.r (g' z)) :=
    hB.prodMk ((L.emb.continuous.comp hg).prodMk (L.emb.continuous.comp hg'))
  have hΘ : ContDiff ℝ ∞ fun p : A × ((V →L[ℝ] V') × A × A) => p.2.1 (F (p.2.2.1 * p.1 * p.2.2.2)) :=
    ContDiff.clm_apply (by fun_prop) (h1.comp (by fun_prop))
  have e : ∀ z ∈ tsupport B, ∀ y ∈ N, φ (g z * y * g' z) = F (L.r (g z) * L.r y * L.r (g' z)) := fun z hz y hy => by
    rw [h2 _ ⟨(z, y), ⟨hz, hy⟩, rfl⟩]; simp
  have s : ∀ f : Z → V, ∫ z, B z (f z) ∂ν = ∫ z in tsupport B, B z (f z) ∂ν := fun f =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]).symm
  refine ⟨_, contDiff_infty_parametric_setIntegral ν cB.isCompact hz hΘ, ?_, fun γ v h0 hd => ?_⟩
  · filter_upwards [hN] with y hy
    rw [s]; exact setIntegral_congr_fun cB.isCompact.measurableSet fun z hz => by simp only [e z hz y hy]
  · rw [par_fderiv ν cB.isCompact hz hΘ, s]
    refine setIntegral_congr_fun cB.isCompact.measurableSet fun z hz => ?_
    have c : ContDiff ℝ ∞ fun M => F (L.r (g z) * M * L.r (g' z)) := h1.comp (by fun_prop)
    have := (cv (φ := fun y => φ (g z * y * g' z)) c (Filter.mem_of_superset hN fun y hy => e z hz y hy) h0 hd).deriv
    simp only [this]
    exact congrArg (fun T : A →L[ℝ] V' => T v)
      ((B z).hasFDerivAt.comp _ (c.differentiable (by simp) (L.r x)).hasFDerivAt).fderiv
theorem IsLocallySmoothRestriction.par (h : IsLocallySmoothRestriction L φ) (hB : Continuous B) (cB : HasCompactSupport B) (hg : Continuous g) (hg' : Continuous g') :
    IsLocallySmoothRestriction L fun x => ∫ z, B z (φ (g z * x * g' z)) ∂ν := fun x =>
  let ⟨F, a, b, _⟩ := h.par_aux ν hB cB hg hg' x; ⟨F, a, b⟩
theorem IsLocallySmoothRestriction.par_L (h : IsLocallySmoothRestriction L φ) (hB : Continuous B) (cB : HasCompactSupport B) (hg : Continuous g) (hg' : Continuous g')
    (Y x) : UnitaryBaseChange.dL L Y (fun x => ∫ z, B z (φ (g z * x * g' z)) ∂ν) x =
      ∫ z, B z (UnitaryBaseChange.dL L Y (fun x => φ (g z * x * g' z)) x) ∂ν := by
  obtain ⟨F, a, b, c⟩ := h.par_aux ν hB cB hg hg' x
  exact (cv a b (by simp [L.ex_zero]) (cL Y x)).deriv.trans (c _ _ (by simp [L.ex_zero]) (cL Y x))
theorem IsLocallySmoothRestriction.par_R (h : IsLocallySmoothRestriction L φ) (hB : Continuous B) (cB : HasCompactSupport B) (hg : Continuous g) (hg' : Continuous g')
    (Y x) : UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => ∫ z, B z (φ (g z * x * g' z)) ∂ν) x =
      ∫ z, B z (UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => φ (g z * x * g' z)) x) ∂ν := by
  obtain ⟨F, a, b, c⟩ := h.par_aux ν hB cB hg hg' x
  exact (cv a b (by simp [L.ex_zero]) (cR Y x)).deriv.trans (c _ _ (by simp [L.ex_zero]) (cR Y x))
end UnitaryBaseChange
