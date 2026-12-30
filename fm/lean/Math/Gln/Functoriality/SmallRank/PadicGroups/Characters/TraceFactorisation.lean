import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
open scoped Topology ENNReal ComplexConjugate Classical InnerProductSpace Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {ρ : Rp G} {f f' : G → ℂ} {K : Subgroup G}
theorem ex_e (ha : SymplecticTransfer.Admis ρ.π) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (μ : Measure G) [IsTwoSidedHaarMeasure μ] :
    ∃ e : ρ.Y →ₗ[ℂ] SymplecticTransfer.LB.fx ρ.π K, (∀ w : SymplecticTransfer.LB.fx ρ.π K, e w = w) ∧
      (∀ y, opR μ ρ (doubleCosetIndicator₄ K 1) y = (μ.real K : ℂ) • (e y).1) ∧
      ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv K h → ∀ y, opR μ ρ h (e y) = opR μ ρ h y := by
  have d := doubleCoset_locConstCompact ho hc
  have v := vol_ne (μ := μ) ho hc
  refine ⟨(μ.real K : ℂ)⁻¹ • (opR μ ρ (doubleCosetIndicator₄ K 1)).codRestrict _ (op_mem ha.1 d subgroupIndicator_biInvariant), fun w => Subtype.ext ?_,
    fun y => ?_, fun h h1 h2 y => dual_ext fun l => ?_⟩
  · change _ • opR μ ρ _ _ = _
    rw [opR_dcf_eq_smul_of_fixed ha.1 ho hc w.2, inv_smul_smul₀ v]
  · exact (smul_inv_smul₀ v _).symm
  · change l (opR μ ρ h (_ • opR μ ρ _ _)) = _
    have := dual_opR_dcf_eq_measureReal_mul (μ := μ) ha.1 ho hc (l ∘ₗ opR μ ρ h) (y := y) fun k hk => congrArg l (op_fix ha.1 h1 h2 hk y).2
    rw [map_smul, map_smul, show l _ = _ from this, smul_eq_mul, inv_mul_cancel_left₀ v]; rfl
theorem dense {H G₁ : Type} [Group H] [TopologicalSpace H] [Group G₁] [TopologicalSpace G₁] {j₁ : G₁ →* H}
    {j : G →* H} (f : LocalHarmonicAnalysis.Gen2 j₁ j) {π : LocalHarmonicAnalysis.UnitaryContinuousRep H} {V : Submodule ℂ π.E} (hV : π.IrrSub V) {φ : ρ.Y →ₗ[ℂ] π.E}
    (h0 : φ ≠ 0) (hm : ∀ y, φ y ∈ V) (hφ : ∀ g y, φ (ρ.π g y) = π.ρ (j g) (φ y)) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (T T' : π.E →L[ℂ] F) (h : ∀ a y, T (π.ρ (j₁ a) (φ y)) = T' (π.ρ (j₁ a) (φ y))) :
    ∀ v ∈ V, T v = T' v := by
  obtain ⟨y, hy⟩ := not_forall.1 fun e => h0 (LinearMap.ext e)
  have e := (hV.2.2 _ (LocalHarmonicAnalysis.UnitaryContinuousRep.cyc_le hV.1 (hm y)) (π.cyc_ci _)).resolve_left fun e => hy (e.le (π.mem_cyc _))
  have : π.cyc (φ y) ≤ LinearMap.eqLocus (T : π.E →ₗ[ℂ] F) T' :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨a, b, rfl⟩ := f.surj g
      change T (π.ρ _ _) = T' (π.ρ _ _)
      rw [π.mul, ← hφ, h])) (isClosed_eq T.continuous T'.continuous)
  exact fun v hv => this (e.ge hv)
end SimpleTraceFormula.SmoothConvolutionOperator
namespace SimpleTraceFormula
open SmoothConvolutionOperator
theorem fac (N : TraceCalculus) : TraceClassFactorisation := by
  intro H G₁ G _ _ _ _ _ _ _ _ _ _ μ _ j₁ j f lg π V hV ρ φ hρ ha h0 hm hφ
  let ψ : G₁ → ρ.Y →ₗ[ℂ] π.E := fun a => (π.L (j₁ a)).toLinearMap ∘ₗ φ
  have hψ : ∀ a g y, ψ a (ρ.π g y) = (π.comp j f.c2).ρ g (ψ a y) := fun a g y => by
    change π.ρ _ (φ _) = π.ρ (j g) (π.ρ _ _)
    rw [hφ, ← π.mul, ← π.mul, f.comm]
  have D : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (T T' : π.E →L[ℂ] F),
      (∀ a y, T (ψ a y) = T' (ψ a y)) → ∀ v ∈ V, T v = T' v := fun T T' => dense f hV h0 hm hφ T T'
  have O : ∀ h, IsLocallyConstantCompactSupport₂ h → ∀ a y, ψ a (opR μ ρ h y) = Op (π.comp j f.c2) μ h (ψ a y) := fun h hh a =>
    intertwiner_convolutionOperator hρ.1 hh (π.comp j f.c2) (ψ a) (hψ a)
  refine ⟨fun ρ' φ' hρ' h0' hm' hφ' => ?_, fun h hh => ⟨fun e => D _ 0 fun a y => ?_, fun e => ?_⟩,
    fun K ho hc B b hB hBV hBc => ?_⟩
  · obtain ⟨y', hy⟩ := not_forall.1 fun e => h0' (LinearMap.ext e)
    by_contra n
    exact hy (inner_self_eq_zero.1 (D (innerSL ℂ (φ' y')) 0 (fun a y => by_contra fun ne =>
      n (iso_of_pair lg hρ ha hρ' (π.comp j f.c2) (ψ a) φ' (hψ a) hφ' ne)) _ (hm' y')))
  · rw [← O h hh, e]; simp
  · ext y
    refine LocalHarmonicAnalysis.inj_of hρ.2.2 h0 (ρ := fun g => (π.L (j g)).toLinearMap) hφ ?_
    rw [intertwiner_convolutionOperator hρ.1 hh (π.comp j f.c2) φ hφ, e _ (hm y)]; simp
  have := SymplecticTransfer.LB.fd_adm ha ho
  obtain ⟨e, e1, e2, e3⟩ := ex_e ha ho hc μ
  have v := vol_ne (μ := μ) ho hc
  have tot : ∀ A : Module.End ℂ (SymplecticTransfer.LB.fx ρ.π K), ∃ T : π.E →L[ℂ] π.E,
      (∀ a y, ψ a (A (e y)).1 = T (ψ a y)) ∧ Commute B T := fun A => by
    obtain ⟨h, h1, h2, h3⟩ := burnside (μ := μ) lg hρ ha ho hc
      (((μ.real K : ℂ)⁻¹ * (μ.real K : ℂ)⁻¹) • ((SymplecticTransfer.LB.fx ρ.π K).subtype ∘ₗ A ∘ₗ e))
    refine ⟨_, fun a y => ?_, hBc h h1 h2⟩
    rw [← O h h1, h3]
    simp only [Module.End.mul_apply, e2, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, Submodule.subtype_apply,
      e1, smul_smul, Submodule.coe_smul]
    field_simp
    simp
  obtain ⟨c, hc'⟩ := abs_fac (W := SymplecticTransfer.LB.fx ρ.π K) N hB
    (fun A T => (∀ a y, ψ a (A (e y)).1 = T (ψ a y)) ∧ Commute B T) tot
    (fun c A A' T T' h h' => ⟨fun a y => by simp [← h.1, ← h'.1], (h.2.smul_right c).add_right h'.2⟩)
    (fun A A' T T' h h' => ⟨fun a y => by
      change ψ a (A (A' (e y))).1 = T (T' _)
      rw [← h'.1, ← h.1, e1], h.2.mul_right h'.2⟩) (fun _ _ h => h.2)
    fun A T T' h h' => by
      rw [h.2.eq, h'.2.eq]
      exact ContinuousLinearMap.ext fun x => D T T' (fun a y => (h.1 a y).symm.trans (h'.1 a y)) _ (hBV x)
  · refine ⟨c, fun h h1 h2 => ?_⟩
    let A : Module.End ℂ (SymplecticTransfer.LB.fx ρ.π K) := (opR μ ρ h).restrict fun y _ => op_mem hρ.1 h1 h2 y
    rw [trR, finiteRankTrace_eq_trace_restrict₂ _ _ (op_mem hρ.1 h1 h2)]
    exact hc' A _ ⟨fun a y => (congrArg (ψ a) (e3 h h1 h2 y)).trans (O h h1 a y), hBc h h1 h2⟩
end SimpleTraceFormula
