import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralIdentities
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
section
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsIdentity
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction
section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m] {a b : G → ℂ}
def Pos (a : G → ℂ) : Prop := ∀ x, 0 ≤ (a x).re ∧ (a x).im = 0
theorem Pos.eq (h : Pos a) (x) : a x = ((a x).re : ℂ) := Complex.ext rfl (by simp [(h x).2])
theorem Pos.adj (h : Pos a) : Pos (adj a) := fun x => by simpa [SimpleTraceFormula.adj] using h x⁻¹
theorem Pos.convolution_eq_integral_re_mul (h : Pos a) (h' : Pos b) (x) : cv m a b x = ((∫ y, (a y).re * (b (y⁻¹ * x)).re ∂m : ℝ) : ℂ) := by
  rw [cv, ← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [Complex.ofReal_mul, ← h.eq, ← h'.eq])
theorem Pos.cv (h : Pos a) (h' : Pos b) : Pos (cv m a b) := fun x => by
  rw [h.convolution_eq_integral_re_mul h']
  exact ⟨by simpa using integral_nonneg fun y => mul_nonneg (h _).1 (h' _).1, Complex.ofReal_im _⟩
theorem Pos.re_ne (h : Pos a) {x} (n : a x ≠ 0) : (a x).re ≠ 0 := fun e => n (by rw [h.eq, e]; rfl)
theorem Pos.convolution_one_ne_zero (h : Pos a) (h' : Pos b) (ca : Continuous a) (sa : HasCompactSupport a) (cb : Continuous b)
    (a1 : a 1 ≠ 0) (b1 : b 1 ≠ 0) : SimpleTraceFormula.cv m a b 1 ≠ 0 := by
  rw [h.convolution_eq_integral_re_mul h', Complex.ofReal_ne_zero]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (by fun_prop)
    (HasCompactSupport.comp_left sa Complex.zero_re).mul_right (fun y => mul_nonneg (h _).1 (h' _).1) (x := 1) ?_).ne'
  simpa using ⟨h.re_ne a1, h'.re_ne b1⟩
theorem appr (π : UnitaryContinuousRep G) {x : π.E} (x0 : x ≠ 0) (m : Measure G) [IsTwoSidedHaarMeasure m] : ∃ U ∈ 𝓝 (1 : G), ∀ a : G → ℂ, Continuous a →
    HasCompactSupport a → Pos a → a 1 ≠ 0 → Function.support a ⊆ U → Op π m a x ≠ 0 := by
  have c : Continuous fun g => (⟪x, π.ρ g x⟫_ℂ).re := Complex.continuous_re.comp (continuous_const.inner (π.cont x))
  have p : 0 < (⟪x, π.ρ 1 x⟫_ℂ).re := by
    rw [π.one]; exact (pow_pos (norm_pos_iff.2 x0) 2).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  refine ⟨_, (isOpen_lt continuous_const c).mem_nhds p, fun a ca sa pa a1 su z => ?_⟩
  have ia := ca.integrable_of_hasCompactSupport (μ := m) sa
  have e : (⟪x, Op π m a x⟫_ℂ).re = ∫ g, (a g).re * (⟪x, π.ρ g x⟫_ℂ).re ∂m := by
    rw [Op_eq π ia, ← integral_inner (π.op_int ia x)]
    refine (Complex.reCLM.integral_comp_comm ((π.op_int ia x).const_inner x)).symm.trans ?_
    exact integral_congr_ae (.of_forall fun g => by simp [inner_smul_right, (pa g).2])
  rw [z, inner_zero_right, Complex.zero_re] at e
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero ((Complex.continuous_re.comp ca).mul c)
    (HasCompactSupport.comp_left sa Complex.zero_re).mul_right (fun y => ?_) (x := 1)
    (mul_ne_zero (pa.re_ne a1) p.ne')).ne e
  by_cases h : a y = 0
  · simp [h]
  · exact mul_nonneg (pa y).1 (le_of_lt (su h))
theorem support_convolution_subset_of_mul_mem {U V W : Set G} (h : Function.support a ⊆ U) (h' : Function.support b ⊆ V)
    (k : ∀ x ∈ U, ∀ y ∈ V, x * y ∈ W) : Function.support (cv m a b) ⊆ W := fun x hx => by
  obtain ⟨y, h1, h2⟩ := Glob.exists_ne_zero_of_convolution_ne_zero₂ hx
  simpa using k _ (h h1) _ (h' h2)
end
theorem ex_T4 {K : Type} [Field K] [NumberField K] {n : ℕ} [LG (ArchimedeanGL₄ K n)] (sf : Soft K n) (m : Measure (ArchimedeanGL₄ K n)) [IsTwoSidedHaarMeasure m]
    {U} (hU : U ∈ 𝓝 (1 : ArchimedeanGL₄ K n)) : ∃ A, T4 m A ∧ Pos A ∧ A 1 ≠ 0 ∧ Function.support A ⊆ U := by
  obtain ⟨V, hV, VU⟩ := exists_nhds_one_split hU
  obtain ⟨W, hW, WV⟩ := exists_nhds_one_split (inter_mem hV (inv_mem_nhds_one _ hV))
  obtain ⟨a, sa, ha, pa, a1⟩ := sf.bump W hW
  have pa : Pos a := pa
  have ca := (sf.smoothInverse a sa).1
  obtain ⟨cH, sH⟩ := continuous_hasCompactSupport_convolution m ca sa.1 ca sa.1
  have pH := pa.cv (m := m) pa
  have H1 := pa.convolution_one_ne_zero (m := m) pa ca sa.1 ca (by simp [a1]) (by simp [a1])
  have s := support_convolution_subset_of_mul_mem (m := m) ha ha WV
  refine ⟨_, T4.ex sf m sa, pH.adj.cv pH, pH.adj.convolution_one_ne_zero pH (adj_cont cH) (adj_cs sH) cH (by simpa [adj] using H1) H1,
    support_convolution_subset_of_mul_mem (fun x hx => ?_) (fun x hx => (s hx).1) VU⟩
  simpa using (s (show cv m a a x⁻¹ ≠ 0 by simpa [adj] using hx)).2
theorem splitE {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G']
    (p : G →* G') (j : G' →* G) (cp : Continuous p) (cj : Continuous j) (pj : ∀ b, p (j b) = b)
    (cm : ∀ k b, p k = 1 → Commute k (j b)) : ∃ e : G ≃ₜ* p.ker × G', (∀ g, (e g).2 = p g) ∧
      (∀ g, (e g).1.1 = g * (j (p g))⁻¹) ∧ ∀ k b, e.symm (k, b) = k.1 * j b := by
  have k : ∀ g, g * (j (p g))⁻¹ ∈ p.ker := fun g => by simp [MonoidHom.mem_ker, pj]
  refine ⟨{ toFun := fun g => (⟨_, k g⟩, p g), invFun := fun x => x.1.1 * j x.2, left_inv := fun g => by simp,
            right_inv := fun x => ?_, map_mul' := fun g h => ?_
            continuous_toFun := ((continuous_id.mul (cj.comp cp).inv).subtype_mk _).prodMk cp
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul (cj.comp continuous_snd) },
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · have : p x.1.1 = 1 := x.1.2
    ext <;> simp [this, pj]
  · refine Prod.ext (Subtype.ext ?_) (map_mul _ _ _)
    have := (cm _ (p g) (k h)).inv_right.eq
    simp only [map_mul, mul_inv_rev, Prod.fst_mul, Subgroup.coe_mul]
    rw [mul_assoc g (j (p g))⁻¹, ← this]; group
end SimpleTraceFormula.JacquetLanglandsIdentity
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsIdentity
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction
theorem closed_subgroup_group_hypotheses {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (h : HasCompactOpenSubgroupBasis G) (Λ : Subgroup G)
    (c : IsClosed (Λ : Set G)) : HasCompactOpenSubgroupBasis Λ := fun U hU => by
  rw [nhds_induced] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨J, o, k, s⟩ := h V hV
  exact ⟨J.subgroupOf Λ, o.preimage continuous_subtype_val, c.isClosedEmbedding_subtypeVal.isCompact_preimage k,
    fun x hx => hVU (s hx)⟩
theorem isLocallyConstantCompactSupport_tensor {G G₁ G₂ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G₁] [TopologicalSpace G₁]
    [MeasurableSpace G₁] [LG G₁] [Group G₂] [TopologicalSpace G₂] [MeasurableSpace G₂] [LG G₂] (e : G ≃ₜ* G₁ × G₂)
    {a b} (ha : IsLocallyConstantCompactSupport₂ a) (hb : IsLocallyConstantCompactSupport₂ b) : IsLocallyConstantCompactSupport₂ (tp e a b) :=
  ⟨(ha.1.comp_continuous e.continuous.fst).mul (hb.1.comp_continuous e.continuous.snd), hasCompactSupport_tensorTestFunction e ha.2 hb.2⟩
theorem lcc_prod_pi {ι : Type} [Fintype ι] {G : ι → Type} [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)]
    [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)] {f : ∀ k, G k → ℂ} (hf : ∀ k, IsLocallyConstantCompactSupport₂ (f k)) :
    IsLocallyConstantCompactSupport₂ fun x : ∀ k, G k => ∏ k, f k (x k) := by
  refine ⟨?_, HasCompactSupport.intro (isCompact_univ_pi fun w => (hf w).2) fun x hx => not_not.1 fun nz =>
    hx fun w _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 nz w (Finset.mem_univ _))⟩
  have : ∀ s : Finset ι, IsLocallyConstant fun y : ∀ k, G k => ∏ w ∈ s, f w (y w) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const 1
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact ((hf a).1.comp_continuous (continuous_apply a)).mul ih
  exact this _
section abs
variable {G₀ G G' : Type} [Group G₀] [TopologicalSpace G₀] [MeasurableSpace G₀] [LG G₀] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
theorem continuous_and_hasCompactSupport_fst_mul_snd {A : G₀ → ℂ} {F : G → ℂ} (a : Continuous A ∧ HasCompactSupport A) (l : IsLocallyConstantCompactSupport₂ F) :
    Continuous (fun g : G₀ × G => A g.1 * F g.2) ∧ HasCompactSupport fun g : G₀ × G => A g.1 * F g.2 :=
  ⟨(a.1.comp continuous_fst).mul (l.1.continuous.comp continuous_snd),
    HasCompactSupport.intro (a.2.prod l.2) fun _ hx => not_not.1 fun n => hx
      ⟨subset_tsupport _ (left_ne_zero_of_mul n), subset_tsupport _ (right_ne_zero_of_mul n)⟩⟩
theorem exists_isTwoSidedHaarMeasure_fst (E : G ≃ₜ* G₀ × G') (m' : Measure G) [IsTwoSidedHaarMeasure m'] (μ : Measure G') [IsTwoSidedHaarMeasure μ] : ∃ mk : Measure G₀, IsTwoSidedHaarMeasure mk := by
  have : (m'.map E).IsHaarMeasure := E.isHaarMeasure_map m'
  have mE : Measurable E := E.continuous.measurable
  have r : (m'.map E).IsMulRightInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_mul_const g) mE,
      show (fun x => x * g) ∘ E = E ∘ fun x => x * E.symm g from funext fun x => by simp,
      ← Measure.map_map mE (measurable_mul_const _), map_mul_right_eq_self]⟩
  let h : Measure G₀ := Measure.haar
  have q := Measure.isMulLeftInvariant_eq_smul (h.prod μ) (m'.map E)
  have r' : (h.prod μ).IsMulRightInvariant := by rw [q]; infer_instance
  obtain ⟨C, hC, h1⟩ := exists_compact_mem_nhds (1 : G')
  refine IsTwoSidedHaarMeasure.ex ⟨h, inferInstance, ⟨fun g => Measure.ext fun s hs => ?_⟩⟩
  have := measure_preimage_mul_right (h.prod μ) (g, 1) (s ×ˢ C)
  rw [show (fun x : G₀ × G' => x * (g, 1)) ⁻¹' s ×ˢ C = ((fun x => x * g) ⁻¹' s) ×ˢ C from by ext; simp,
    Measure.prod_prod, Measure.prod_prod] at this
  rw [Measure.map_apply (measurable_mul_const g) hs]
  exact (ENNReal.mul_left_inj (Measure.measure_pos_of_mem_nhds μ h1).ne' hC.measure_lt_top.ne).1 this
variable (m : Measure G₀) [IsTwoSidedHaarMeasure m] {T : (G₀ → ℂ) → Prop} (hT : ∀ A, T A → Continuous A ∧ HasCompactSupport A)
  (ex : ∀ U ∈ 𝓝 (1 : G₀), ∃ A, T A ∧ Pos A ∧ A 1 ≠ 0 ∧ Function.support A ⊆ U)
include hT ex
theorem exists_integratedOperator_apply_ne_zero (lg : HasCompactOpenSubgroupBasis G) (m' : Measure G) [IsTwoSidedHaarMeasure m'] (π : UnitaryContinuousRep (G₀ × G)) {x : π.E} (x0 : x ≠ 0) : ∃ A F, T A ∧ IsLocallyConstantCompactSupport₂ F ∧
      Op π (m.prod m') (fun g => A g.1 * F g.2) x ≠ 0 := by
  obtain ⟨U, hU, h⟩ := appr π x0 (m.prod m')
  obtain ⟨U₁, h₁, U₂, h₂, s⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨A, t, p, a1, sA⟩ := ex _ h₁
  obtain ⟨J, o, k, sJ⟩ := lg U₂ h₂
  have l := SmoothConvolutionOperator.doubleCoset_locConstCompact o k
  have cc := hT A t
  refine ⟨A, doubleCosetIndicator₄ J 1, t, l, h _ (continuous_and_hasCompactSupport_fst_mul_snd cc l).1 (continuous_and_hasCompactSupport_fst_mul_snd cc l).2 (fun g => ?_)
    (by simpa [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator] using a1) fun g hg => s ⟨sA (left_ne_zero_of_mul hg), sJ ?_⟩⟩
  · by_cases e : g.2 ∈ J <;> simp [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, e, p g.1]
  · have := right_ne_zero_of_mul hg
    rw [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator] at this
    exact Set.mem_of_indicator_ne_zero this
theorem exists_integratedOperator_ne_zero_factor (lg : HasCompactOpenSubgroupBasis G) (m' : Measure G) [IsTwoSidedHaarMeasure m'] (π : UnitaryContinuousRep (G₀ × G)) (p : G →* G') (j : G' →* G) (pc : Continuous p)
    (jc : Continuous j) (pj : ∀ b, p (j b) = b) (cm : ∀ k b, p k = 1 → Commute k (j b)) (ρ : Rp G')
    (φ : ρ.Y →ₗ[ℂ] π.E) (sm : SymplecticTransfer.Smooth ρ.π) (it : ∀ g y, φ (ρ.π g y) = π.ρ (1, j g) (φ y)) (μ : Measure G') [IsTwoSidedHaarMeasure μ]
    {f : G' → ℂ} (lf : IsLocallyConstantCompactSupport₂ f) (ne : ∀ (ν : Measure G') [IsTwoSidedHaarMeasure ν], ∃ y', φ (opR ν ρ f y') ≠ 0) :
    ∃ A F, T A ∧ IsLocallyConstantCompactSupport₂ F ∧ Op π (m.prod m') (fun g => A g.1 * F g.2) ≠ 0 ∧ ∃ ψ : G → ℂ,
      (∀ g, F g = ψ g * f (p g)) ∧ ∀ g b, ψ (g * j b) = ψ g := by
  obtain ⟨E, e2, e1, e3⟩ := splitE p j pc jc pj cm
  have kc : IsClosed (p.ker : Set G) := isClosed_singleton.preimage pc
  have := LG.sub _ kc
  let E' : G₀ × G ≃ₜ* (G₀ × p.ker) × G' :=
    { toFun := fun x => ((x.1, (E x.2).1), (E x.2).2), invFun := fun y => (y.1.1, E.symm (y.1.2, y.2))
      left_inv := fun x => by simp, right_inv := fun y => by simp, map_mul' := fun x y => by simp
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  obtain ⟨mk, _⟩ := exists_isTwoSidedHaarMeasure_fst E m' μ
  obtain ⟨r, r0, hm⟩ := ex_prod E' (m.prod m') (m.prod mk) μ
  have : NeZero r := ⟨r0⟩
  obtain ⟨y', hy⟩ := ne (r • μ)
  obtain ⟨A, F, t, lF, ne⟩ := exists_integratedOperator_apply_ne_zero m hT ex (closed_subgroup_group_hypotheses lg _ kc) mk (π.comp (j1 E') (j1_cont E')) hy
  have cc := hT A t
  refine ⟨A, tp E F f, t, isLocallyConstantCompactSupport_tensor E lF lf, fun z => ?_, fun g => F (E g).1, fun g => by rw [tp, e2],
    fun g b => congrArg F (Subtype.ext ?_)⟩
  · have k := integratedOperator_tensorTestFunction E' hm π (h := fun g => A g.1 * F g.2) ((continuous_and_hasCompactSupport_fst_mul_snd cc lF).1.integrable_of_hasCompactSupport
      (continuous_and_hasCompactSupport_fst_mul_snd cc lF).2) (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lf)
    rw [show tp E' (fun g => A g.1 * F g.2) f = fun g => A g.1 * tp E F f g.2 from
      funext fun g => mul_assoc _ _ _, z] at k
    have k2 := congrArg (fun T : π.E →L[ℂ] π.E => T (φ y')) k
    have k3 := SmoothConvolutionOperator.intertwiner_convolutionOperator (μ := r • μ) sm lf (π.comp (j2 E') (j2_cont E')) φ (fun g y => by
      rw [it]
      refine congrArg (fun g => π.ρ g (φ y)) (Prod.ext rfl ?_)
      show _ = E.symm (1, g)
      rw [e3]; exact (one_mul _).symm) y'
    exact ne (by rw [k3]; exact k2.symm)
  · rw [e1, e1, map_mul, pj b, map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
end abs
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (sf : Soft K n)
  {S : Finset (Pl K)} {e : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1} (he : IsSplA S e)
include he
theorem splitting_localEmbedding_of_notMem {u} (hu : u ∉ S) (b) : (e (finitePlaceEmbeddingGL u b)).1.1 = 1 ∧ (e (finitePlaceEmbeddingGL u b)).2 = 1 ∧
    ∀ w, cp w (e (finitePlaceEmbeddingGL u b)).1.2.1 = cp w (finitePlaceEmbeddingGL u b).2 := by
  refine ⟨(he _).1.trans (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]), funext fun w => ((he _).2.2 w).trans
    (Glob.cp_jF_of_ne (fun h : w.1 = u => hu (h ▸ w.2)) b), fun w => ?_⟩
  by_cases h : w ∈ S
  · rw [Glob.component_awayFrom_eq_one _ h, Glob.cp_jF_of_ne (fun e : w = u => hu (e ▸ h))]
  · exact (he _).2.1 w h
include sf
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_test_function_cuspidal_factor [LG (ArchimedeanGL₄ K n)] [LG (FiniteAdelicGLAwayFrom₂ n S)] (m : Measure (ArchimedeanGL₄ K n)) [IsTwoSidedHaarMeasure m] (hn : 0 < n) (m' : Measure (FiniteAdelicGLAwayFrom₂ n S)) [IsTwoSidedHaarMeasure m']
    (X : URep (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S)) {u} (hu : u ∉ S) (ρ : Rp (GLv (Fin n) u)) (φ : ρ.Y →ₗ[ℂ] X.E) (sc : AutomorphicRepresentationsGL.SC ρ) (φ0 : φ ≠ 0)
    (it : ∀ g y, φ (ρ.π g y) = X.ρ (e (finitePlaceEmbeddingGL u g)).1 (φ y)) : ∃ A F, T4 m A ∧ IsLocallyConstantCompactSupport₂ F ∧
      Op (ur X) (m.prod m') (fun g => A g.1 * F g.2) ≠ 0 ∧ ∃ (ψ : FiniteAdelicGLAwayFrom₂ n S → ℂ) (f : GLv (Fin n) u → ℂ), CuspLoc f ∧
        (∀ g, F g = ψ g * f (cp u g.1)) ∧ ∀ g b, ψ (g * (e (finitePlaceEmbeddingGL u b)).1.2) = ψ g := by
  have := sf.hasCompactOpenSubgroupBasis_local u
  obtain ⟨μ, _⟩ : ∃ μ : Measure (GLv (Fin n) u), IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.localHaarTwoSided u _ inferInstance⟩
  obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by by_contra! h; exact φ0 (LinearMap.ext h)
  obtain ⟨-, ⟨l, y', sl, ly⟩, -, -, c, c0, h⟩ := (supercuspidalCoefficients_holds K u n μ hn).2 ρ sc
  obtain ⟨A, F, a, b, c, ψ, d⟩ := exists_integratedOperator_ne_zero_factor m (fun A t => T4.cc sf t) (fun U => ex_T4 sf m) (sf.tdS S) m' (ur X)
    ((cp u).comp (FiniteAdelicGLAwayFrom₂ n S).subtype) ((MonoidHom.snd _ _).comp ((MonoidHom.fst _ _).comp
      (e.toMulEquiv.toMonoidHom.comp (finitePlaceEmbeddingGL u)))) ((sf.continuousLocalComponent u).comp continuous_subtype_val)
    (e.continuous.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding u)).fst.snd (fun b => ((splitting_localEmbedding_of_notMem he hu b).2.2 u).trans (Glob.cp_jF_self₂ u b))
    (fun k b hk => Subtype.ext (sf.ext _ _ fun w => by
      show cp w (k.1 * (e (finitePlaceEmbeddingGL u b)).1.2.1) = cp w ((e (finitePlaceEmbeddingGL u b)).1.2.1 * k.1)
      rw [map_mul, map_mul, (splitting_localEmbedding_of_notMem he hu b).2.2]
      by_cases h : w = u
      · subst h; rw [show cp w k.1 = 1 from hk, one_mul, mul_one]
      · rw [Glob.cp_jF_of_ne h, one_mul, mul_one])) ρ φ sc.2.1.1
    (fun g y => (it g y).trans (congrArg (fun g => X.ρ g (φ y)) (Prod.ext (splitting_localEmbedding_of_notMem he hu g).1 rfl))) μ (h l y sl).1
    fun ν _ => by
      obtain ⟨-, -, -, -, c, c0, h⟩ := (supercuspidalCoefficients_holds K u n ν hn).2 ρ sc
      exact ⟨y', by rw [(h l y sl).2.2.1, ly, map_smul]; exact smul_ne_zero (by simpa using c0) hy⟩
  exact ⟨A, F, a, b, c, ψ, _, (h l y sl).2.1, d⟩
end SimpleTraceFormula.JacquetLanglandsIdentity
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsIdentity
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction SimpleTraceFormula.Sep
theorem finiteRankTrace_eq_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (A : Module.End ℂ V) :
    finiteRankTrace₃ A = LinearMap.trace ℂ V A := by
  have := SmoothConvolutionOperator.finiteRankTrace_comp A (LinearMap.id : V →ₗ[ℂ] V)
  rwa [LinearMap.comp_id, LinearMap.id_comp] at this
section
variable {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G × G')
  {m' : Measure G'} [IsTwoSidedHaarMeasure m'] (X : URep G) (π : UnitaryContinuousRep H)
theorem trM [FiniteDimensional ℂ (BoundedIntertwiners X (π.comp (j1 e) (j1_cont e)) (MonoidHom.id G))] {f : G' → ℂ} (jf : Integrable f m') :
    finiteRankTrace₃ (onM X (π.comp (j1 e) (j1_cont e)) _ (comm12 e π jf)) = ∫ b, f b * LinearMap.trace ℂ _ (MultiplicitySpaceRep e X π b) ∂m' := by
  obtain ⟨k, b₀, hb⟩ := exists_orthonormal_basis_intertwiners X (π := π.comp (j1 e) (j1_cont e)) ⊤
  let b := b₀.map (Submodule.topEquiv)
  have := X.nontriv
  obtain ⟨u, u0⟩ := exists_ne (0 : X.E)
  have n0 : (⟪u, u⟫_ℂ) ≠ 0 := inner_self_ne_zero.2 u0
  have r : ∀ x i, b.repr x i = (⟪u, u⟫_ℂ)⁻¹ * ⟪(b i).1 u, x.1 u⟫_ℂ := fun x i => by
    have := hb ⟨x, trivial⟩ i u
    rw [← ContinuousLinearMap.adjoint_inner_right, show adjoint (b i).1 (x.1 u) = b.repr x i • u from this,
      inner_smul_right]; field_simp
  have t : ∀ A : Module.End ℂ (BoundedIntertwiners X (π.comp (j1 e) (j1_cont e)) (MonoidHom.id G)),
      LinearMap.trace ℂ _ A = ∑ i, (⟪u, u⟫_ℂ)⁻¹ * ⟪(b i).1 u, (A (b i)).1 u⟫_ℂ := fun A => by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, r]
  have i1 := fun i => (((π.comp (j2 e) (j2_cont e)).op_int jf ((b i).1 u)).const_inner (𝕜 := ℂ) ((b i).1 u)).const_mul (⟪u, u⟫_ℂ)⁻¹
  rw [finiteRankTrace_eq_trace, t]
  have : ∀ x, f x * LinearMap.trace ℂ _ (MultiplicitySpaceRep e X π x) =
      ∑ i, (⟪u, u⟫_ℂ)⁻¹ * ⟪(b i).1 u, f x • (π.comp (j2 e) (j2_cont e)).ρ x ((b i).1 u)⟫_ℂ := fun x => by
    rw [show LinearMap.trace ℂ _ (MultiplicitySpaceRep e X π x) = _ from t (MultiplicitySpaceRep e X π x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, mul_left_comm]; rfl
  simp only [this]
  rw [integral_finsetSum _ fun i _ => i1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_inner ((π.comp (j2 e) (j2_cont e)).op_int jf _), ← Op_eq _ jf]; rfl
variable {π} (dc : π.Disc)
include dc
theorem iso_le' {Z₀ : Submodule ℂ π.E} (h₀ : π.IsClosedInvariant Z₀) (h : ∀ Z, π.IrrSub Z → Has X π (j1 e) Z → Z ≤ Z₀) :
    ∀ T ∈ BoundedIntertwiners X π (j1 e), ∀ u, T u ∈ Z₀ := by
  have ci := Res.iso_ci (generates_factorInclusions e) π X
  have W : π.IsClosedInvariant (Iso X (π.comp (j1 e) (j1_cont e)) ⊓ Z₀ᗮ) := ⟨ci.1.inter h₀.orth.1, fun g x hx =>
    ⟨ci.2 g x hx.1, h₀.orth.2 g x hx.2⟩⟩
  have z : Iso X (π.comp (j1 e) (j1_cont e)) ⊓ Z₀ᗮ = ⊥ := by
    by_contra n
    obtain ⟨Z, le, hZ⟩ := dc.gelfandGraevPiatetskiShapiro_irreducible_le_of_discrete W n
    have r := res H G G' _ _ (generates_factorInclusions e) π dc Z hZ X
    refine hZ.2.1 (eq_bot_iff.2 fun x hx => ?_)
    by_cases a : Has X π (j1 e) Z
    · exact inner_self_eq_zero.1 ((le hx).2 x (h Z hZ a hx))
    · exact inner_self_eq_zero.1 ((r.2 a) hx x (le hx).1)
  intro T hT u
  have := h₀.hop
  let p : π.E →L[ℂ] π.E := Z₀ᗮ.starProjection
  have hp : p ∘L T ∈ BoundedIntertwiners X (π.comp (j1 e) (j1_cont e)) (MonoidHom.id G) := fun g u => by
    show p (T _) = π.ρ (j1 e g) (p (T u))
    rw [hT g u]; exact h₀.orth.proj _ _
  have : p (T u) ∈ (⊥ : Submodule ℂ π.E) := z ▸ ⟨iso_mem X ⟨_, hp⟩ u, Submodule.starProjection_apply_mem _ _⟩
  have k := (Submodule.starProjection_apply_eq_zero_iff _).1 this
  rwa [Submodule.orthogonal_orthogonal] at k
theorem to_X {Z} (hZ : π.IrrSub Z) (a : Has X π (j1 e) Z) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (φ : Y →ₗ[ℂ] π.E)
    (φ0 : φ ≠ 0) (iZ : ∀ y, φ y ∈ Z) : ∃ ψ : Y →ₗ[ℂ] X.E, ψ ≠ 0 ∧
      ∀ g y y', φ y' = π.ρ (j1 e g) (φ y) → ψ y' = X.ρ g (ψ y) := by
  have le := (res H G G' _ _ (generates_factorInclusions e) π dc Z hZ X).1 a
  by_contra! h
  refine φ0 (LinearMap.ext fun y => (inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
  have : Iso X (π.comp (j1 e) (j1_cont e)) ≤ (ℂ ∙ φ y)ᗮ := iso_le X (Submodule.isClosed_orthogonal _) fun T u => by
    have z : (adjoint T.1).toLinearMap ∘ₗ φ = 0 := by
      by_contra n
      obtain ⟨g, y, y', a, b⟩ := h _ n
      refine b (ext_inner_left ℂ fun v => ?_)
      show ⟪v, adjoint T.1 (φ y')⟫_ℂ = ⟪v, X.ρ g (adjoint T.1 (φ y))⟫_ℂ
      have a1 := (ur X).adj g⁻¹ v (adjoint T.1 (φ y))
      have a2 := π.adj (j1 e g⁻¹) (T.1 v) (φ y)
      rw [inv_inv] at a1
      rw [map_inv, inv_inv, ← map_inv] at a2
      rw [a, ContinuousLinearMap.adjoint_inner_right, ← a2]
      refine .trans ?_ a1
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact congrArg (⟪·, φ y⟫_ℂ) (T.2 g⁻¹ v).symm
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← ContinuousLinearMap.adjoint_inner_right,
      show adjoint T.1 (φ y) = 0 from congrArg (· y) z, inner_zero_right]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this (le (iZ y)))
end
end SimpleTraceFormula.JacquetLanglandsIdentity
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate Pointwise Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsIdentity
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction SimpleTraceFormula.Sep
theorem lGrp_prod_of_lGrp {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (h : HasCompactOpenSubgroupBasis G)
    (h' : HasCompactOpenSubgroupBasis G') : HasCompactOpenSubgroupBasis (G × G') := fun U hU => by
  obtain ⟨U₁, h₁, U₂, h₂, s⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨J, a, b, c⟩ := h _ h₁
  obtain ⟨J', a', b', c'⟩ := h' _ h₂
  exact ⟨J.prod J', a.prod a', b.prod b', fun x hx => s ⟨c hx.1, c' hx.2⟩⟩
theorem lGrp_pi_of_lGrp {ι : Type} [Fintype ι] {G : ι → Type} [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)]
    (h : ∀ k, HasCompactOpenSubgroupBasis (G k)) : HasCompactOpenSubgroupBasis (∀ k, G k) := fun U hU => by
  rw [nhds_pi, mem_pi'] at hU
  obtain ⟨I, t, ht, s⟩ := hU
  choose J a b c using fun k => h k _ (ht k)
  exact ⟨Subgroup.pi Set.univ J, isOpen_set_pi Set.finite_univ fun k _ => a k, isCompact_univ_pi b,
    fun x hx => s fun k _ => c k (hx k trivial)⟩
section
variable {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H} (hD : IsFundamentalDomain Γ D μ)
theorem adm_cpt (e : H ≃ₜ* G × G') (lg : HasCompactOpenSubgroupBasis G') (m : Measure G) [IsTwoSidedHaarMeasure m] (m₀ : Measure G') [IsTwoSidedHaarMeasure m₀]
    (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {D₀ Q : Set H} (h₀ : IsFundamentalDomain Γ D₀ μ) (hQ : IsCompact Q)
    (s₀ : D₀ ⊆ Q) {a₁ b₁ b₂ a₂ : G → ℂ} (h1 : Continuous a₁ ∧ HasCompactSupport a₁) (h2 : Continuous b₁ ∧ HasCompactSupport b₁)
    (h3 : Continuous b₂ ∧ HasCompactSupport b₂) (h4 : Continuous a₂ ∧ HasCompactSupport a₂) {F : G' → ℂ} (hF : IsLocallyConstantCompactSupport₂ F) :
    μ D < ⊤ ∧ Adm ∅ hD (tp e (cv m (cv m a₁ b₁) (cv m b₂ a₂)) F) := by
  have fin : μ D < ⊤ := (hD.measure_eq h₀).trans_lt ((measure_mono s₀).trans_lt hQ.measure_lt_top)
  obtain ⟨r, r0, hm⟩ := ex_prod e μ m m₀
  have : NeZero r := ⟨r0⟩
  obtain ⟨J, o, k, bi⟩ := (operatorDatum _ (r • m₀) lg).1 F hF
  have u := lcc_eJ (m := r • m₀) o k
  have ad := adm _ _ μ D ∅ hD fin disc
  have x := continuous_hasCompactSupport_convolution m h1.1 h1.2 h2.1 h2.2
  have y := continuous_hasCompactSupport_convolution m h3.1 h3.2 h4.1 h4.2
  have cc := continuous_hasCompactSupport_convolution m x.1 x.2 y.1 y.2
  have c1 := continuous_tensorTestFunction e cc.1 hF.1.continuous
  have c2 := hasCompactSupport_tensorTestFunction e cc.2 hF.2
  have S : ∀ a b G', Continuous a → HasCompactSupport a → Continuous b → HasCompactSupport b → IsLocallyConstantCompactSupport₂ G' →
      (∀ k ∈ J, ∀ x, G' (x * k) = G' x) → IsSmoothingFunction ∅ hD (tp e (cv m a b) G') := fun a b G' ca sa cb sb l i => by
    rw [← cv_eJ_eq_self_of_right_invariant (m := r • m₀) o k i, ← cv_tp_tp e hm]
    have t1 := continuous_tensorTestFunction e ca l.1.continuous
    have t2 := hasCompactSupport_tensorTestFunction e sa l.2
    refine ad.2.2.2.2.1 _ _ t1 t2 (continuous_tensorTestFunction e cb u.1.continuous) (hasCompactSupport_tensorTestFunction e sb u.2) fun f hf => ?_
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hf.1.continuousOn
    have b : ∀ x, ‖f x‖ ≤ C := by
      have := ae_inv h₀ (P := fun x => ‖f x‖ ≤ C) (fun γ hγ x h => by rwa [hf.2.1 γ hγ])
        ((ae_restrict_mem₀ h₀.nullMeasurableSet).mono fun x hx => hC x (s₀ hx))
      exact fun x => (isClosed_le hf.1.norm continuous_const).closure_subset (Measure.dense_of_ae this x)
    exact ⟨_, fun g => norm_integral_le_of_norm_le ((t1.integrable_of_hasCompactSupport t2).norm.mul_const C)
      (.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))⟩
  refine ⟨fin, c1, (ad.1 _ c1 c2).1, ⟨1, fun _ => tp e (cv m a₁ b₁) F, fun _ => tp e (cv m b₂ a₂) (eJ (r • m₀) J),
    fun _ => ⟨S _ _ _ h1.1 h1.2 h2.1 h2.2 hF fun k hk x => (bi k hk x).2, ?_⟩, .of_forall fun g => ?_⟩,
    (ad.1 _ c1 c2).2 (by simp) (by simp [CuspFn])⟩
  · rw [adj_tp, adjoint_convolution₂, adjoint_subgroupIdempotent]
    exact S _ _ _ (adj_cont h4.1) (adj_cs h4.2) (adj_cont h3.1) (adj_cs h3.2) u eJ_mul_right_of_mem
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [cv_tp_tp e hm, cv_eJ_eq_self_of_right_invariant o k fun k hk x => (bi k hk x).2]
theorem side' {𝒩 : Set (Subgroup H)} (e : H ≃ₜ* G × G') (m : Measure G) [IsTwoSidedHaarMeasure m] (m' : Measure G') [IsTwoSidedHaarMeasure m'] (fin : μ D < ⊤)
    (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) : ∃ c : NNReal, c ≠ 0 ∧ (c • μ).map e = m.prod m' ∧
    ∀ h f, Integrable h m → Integrable f m' → ∀ g, Adm 𝒩 hD (tp e (fun y => h (g⁻¹ * y)) f) →
    HasTr (((LC 𝒩 hD).comp (j1 e) (j1_cont e)).L g * Op ((LC 𝒩 hD).comp (j1 e) (j1_cont e)) m h *
      Op ((LC 𝒩 hD).comp (j2 e) (j2_cont e)) m' f) (∫ x in D, AutomorphicKernel Γ (tp e (fun y => h (g⁻¹ * y)) f) x x ∂(c • μ)) := by
  obtain ⟨r, r0, hm⟩ := ex_prod e μ m m'
  have : NeZero r := ⟨r0⟩
  refine ⟨r⁻¹, inv_ne_zero r0, by rw [Measure.map_smul, hm, Measure.prod_smul_right, smul_smul, inv_mul_cancel₀ r0, one_smul]
                                  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim),
    fun h f ih jf g a => ?_⟩
  have := tr_smul ((r⁻¹ : NNReal) : ℂ) (side hD e hm fin disc ih jf.smul_measure_nnreal g a)
  convert this using 1
  · ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]
    rw [Op_eq _ jf.smul_measure_nnreal, Op_eq _ jf, integral_smul_nnreal_measure, NNReal.smul_def, ← Complex.coe_smul,
      map_smul, map_smul, smul_smul, ← Complex.ofReal_mul, ← NNReal.coe_mul, inv_mul_cancel₀ r0]; simp
  · rw [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (sf : Soft K n)
  {S : Finset (Pl K)} {e : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1} (he : IsSplA S e)
include sf he
theorem splitting_symm_fst_localEmbedding {u} (hu : u ∉ S) (b) : e.symm ((e (finitePlaceEmbeddingGL u b)).1, 1) = finitePlaceEmbeddingGL u b := by
  rw [← (splitting_localEmbedding_of_notMem he hu b).2.1]; exact e.symm_apply_apply _
theorem splitting_symm_mulSingle (w : S) (b) : e.symm (1, Pi.mulSingle w b) = finitePlaceEmbeddingGL w.1 b := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  refine Prod.ext (Prod.ext (((he _).1.trans (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst])).symm) (Subtype.ext (sf.ext _ _ fun u => ?_)))
    (funext fun u => ?_)
  · by_cases h : u ∈ S
    · rw [Glob.component_awayFrom_eq_one _ h, Glob.component_awayFrom_eq_one _ h]
    · rw [(he _).2.1 u h, Glob.cp_jF_of_ne (fun e : u = w.1 => h (e ▸ w.2))]; exact map_one _
  · rw [(he _).2.2 u]
    by_cases h : u = w
    · subst h; rw [Glob.cp_jF_self₂]; exact Pi.mulSingle_eq_same _ _
    · rw [Glob.cp_jF_of_ne (fun e => h (Subtype.ext e))]; exact Pi.mulSingle_eq_of_ne h _
end SimpleTraceFormula.JacquetLanglandsIdentity
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsIdentity
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction SimpleTraceFormula.Sep
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (hn : 0 < n) {c : ℝ} (hc : 0 < c)
  [LG (GA K (Fin n))] [Countable (Gam K n c)] {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA K (Fin n))}
  (hD : IsFundamentalDomain (Gam K n c) D μ)
  {S : Finset (Pl K)} {e : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1} (he : IsSplA S e)
  [LG (ArchimedeanGL₄ K n)] [LG (FiniteAdelicGLAwayFrom₂ n S)] [∀ w : Pl K, LG (GLv (Fin n) w)]
include sf smt hn hc
theorem disc_gl : (LC (AdelicUnipotentRadicals K n) hD).Disc :=
  have : NeZero n := ⟨hn.ne'⟩
  (compactApproximateIdentity_of_smoother _ hD (sf.disc hn c hc) ((sf.fd hn c hc μ inferInstance).2 D hD)
    (CuspidalSpectrum.smoother sf (smt K n c μ D hD hn hc))).disc
include he
theorem cuspidal_eq_of_common_component (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) (brg : CuspidalModelComparison) (X : URep (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S)) {P P' : Cusp K (Fin n)} (t : Triv c P) (t' : Triv c P')
    (a : Has X (LC (AdelicUnipotentRadicals K n) hD) (j1 e) (fwd (cuspidalL2Space_closed_invariant hD) P.1))
    (a' : Has X (LC (AdelicUnipotentRadicals K n) hD) (j1 e) (fwd (cuspidalL2Space_closed_invariant hD) P'.1)) : P = P' := by
  have b := brg K n c μ D hD hn hc
  refine smo K n P P' (S.finite_toSet.eventually_cofinite_notMem.mono fun w hw => ?_)
  obtain ⟨il, φ, φ0, iφ, it⟩ := b.2.2.2.2.2.2.1 P t w
  obtain ⟨il', φ', φ0', iφ', it'⟩ := b.2.2.2.2.2.2.1 P' t' w
  obtain ⟨ψ, ψ0, hψ⟩ := to_X e X (disc_gl sf smt hn hc hD) ((b.2.2.1 _).2 ⟨P, t, rfl⟩) a φ φ0 iφ
  obtain ⟨T, hT, T0, TZ⟩ := a'
  obtain ⟨E, -, -, -, e4⟩ := Glob.ex_E sf w
  have lS := sf.lgS {w}
  have j2 : ∀ g, TensorTestFunction.j2 E g = finitePlaceEmbeddingGL w g := fun g => by
    show E.symm (1, g) = _
    rw [e4]; exact one_mul _
  obtain ⟨ν, _⟩ : ∃ ν : Measure (GLv (Fin n) w), IsTwoSidedHaarMeasure ν := ⟨Measure.haar, sf.localHaarTwoSided w _ inferInstance⟩
  have k := (fac traceCalculus_holds _ _ _ ν _ _ (generates_factorInclusions E) lGrp_GLv (LC (AdelicUnipotentRadicals K n) hD) _ ((b.2.2.1 _).2 ⟨P', t', rfl⟩) _ φ' il'.1 (adm_gl il'.1)
    φ0' iφ' fun g y => by rw [j2]; exact it' g y).1 (P.loc w) (T.toLinearMap ∘ₗ ψ) il.1 (fun z => ψ0 (LinearMap.ext fun y => by
      by_contra m
      exact T0 (hom_zero hT m (congrArg (· y) z)))) (fun y => TZ _) fun g y => by
    show T (ψ _) = _
    rw [hψ (e (finitePlaceEmbeddingGL w g)).1 y _ ((it g y).trans (congrArg (fun g => (LC (AdelicUnipotentRadicals K n) hD).ρ g (φ y)) (splitting_symm_fst_localEmbedding sf he hw g).symm)),
      hT, j2]
    exact congrArg (fun g => (LC (AdelicUnipotentRadicals K n) hD).ρ g (T (ψ y))) (splitting_symm_fst_localEmbedding sf he hw g)
  obtain ⟨q, hq⟩ := k
  exact ⟨q.symm, fun g y => q.injective (by rw [hq, q.apply_symm_apply, q.apply_symm_apply])⟩
theorem adm_G {m : Measure (ArchimedeanGL₄ K n)} [IsTwoSidedHaarMeasure m] {A : ArchimedeanGL₄ K n → ℂ} {F : FiniteAdelicGLAwayFrom₂ n S → ℂ} (hA : T4 m A) (hF : IsLocallyConstantCompactSupport₂ F)
    {f : ∀ w : S, GLv (Fin n) w.1 → ℂ} (lf : ∀ w, IsLocallyConstantCompactSupport₂ (f w))
    (cu : (∃ w, CuspLoc (f w)) ∨ ∃ u ∉ S, ∃ (ψ : FiniteAdelicGLAwayFrom₂ n S → ℂ) (f : GLv (Fin n) u → ℂ), CuspLoc f ∧
        (∀ g, F g = ψ g * f (cp u g.1)) ∧ ∀ g b, ψ (g * (e (finitePlaceEmbeddingGL u b)).1.2) = ψ g) (g : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) :
    Adm (AdelicUnipotentRadicals K n) hD (tp e (fun y => (fun y : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S => A y.1 * F y.2) (g⁻¹ * y)) fun x => ∏ w, f w (x w)) := by
  have := sf.lgF
  have cc := continuous_and_hasCompactSupport_fst_mul_snd (hA.cc sf) hF
  have lP := lcc_prod_pi lf
  have c1 := continuous_tensorTestFunction e cc.1 lP.1.continuous
  have c2 := hasCompactSupport_tensorTestFunction e cc.2 lP.2
  have C : CuspFn (AdelicUnipotentRadicals K n) (tp e (fun y : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S => A y.1 * F y.2) fun x => ∏ w, f w (x w)) := by
    rcases cu with ⟨w, h⟩ | ⟨u, hu, ψ, f', h, h1, h2⟩
    · have q : (tp e (fun y : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S => A y.1 * F y.2) fun x => ∏ w, f w (x w)) = fun x =>
          (A (e x).1.1 * F (e x).1.2 * ∏ u ∈ Finset.univ.erase w, f u ((e x).2 u)) * f w (cp w.1 x.2) := funext fun x => by
        rw [tp, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w), (he x).2.2 w, mul_assoc (_ * _)]
      rw [q] at c1 c2 ⊢
      refine sf.cuspFn w.1 _ _ (fun x b => ?_) h c1 c2
      rw [map_mul, ← splitting_symm_mulSingle sf he w b, e.apply_symm_apply]
      simp only [Prod.fst_mul, Prod.snd_mul, mul_one, Pi.mul_apply]
      exact congrArg _ (Finset.prod_congr rfl fun u hu => by
        rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hu), mul_one])
    · have q : (tp e (fun y : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S => A y.1 * F y.2) fun x => ∏ w, f w (x w)) = fun x =>
          (A (e x).1.1 * ψ (e x).1.2 * ∏ u, f u ((e x).2 u)) * f' (cp u x.2) := funext fun x => by
        rw [tp, h1, (he x).2.1 u hu]; ring
      rw [q] at c1 c2 ⊢
      refine sf.cuspFn u _ _ (fun x b => ?_) h c1 c2
      rw [map_mul]
      simp only [Prod.fst_mul, Prod.snd_mul, (splitting_localEmbedding_of_notMem he hu b).1, (splitting_localEmbedding_of_notMem he hu b).2.1, mul_one, h2]
  rw [← tp_left_translate e (fun y : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S => A y.1 * F y.2)]
  obtain ⟨E, hE⟩ := sf.spl S
  have q : (fun x => tp e (fun y : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S => A y.1 * F y.2) (fun x => ∏ w, f w (x w)) ((j1 e g)⁻¹ * x)) =
      fun x => A (g.1⁻¹ * x.1) * tp E (fun y => F (g.2⁻¹ * y)) (fun x => ∏ w, f w (x w)) x.2 := by
    rw [tp_left_translate]
    ext x
    have e1 : (E x.2).1 = (e x).1.2 := Subtype.ext (sf.ext _ _ fun w => by
      by_cases h : w ∈ S
      · rw [Glob.component_awayFrom_eq_one _ h, Glob.component_awayFrom_eq_one _ h]
      · rw [(hE _).2 w h, (he _).2.1 w h])
    have e2 : (E x.2).2 = (e x).2 := funext fun w => ((hE _).1 w).trans ((he _).2.2 w).symm
    simp only [tp, e1, e2, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, (he x).1, mul_assoc]
  have C' : CuspFn (AdelicUnipotentRadicals K n) fun x => tp e (fun y : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S => A y.1 * F y.2) (fun x => ∏ w, f w (x w))
      ((j1 e g)⁻¹ * x) := fun U hU ν hν x y => by simpa only [mul_assoc] using C U hU ν hν ((j1 e g)⁻¹ * x) y
  rw [q] at C' ⊢
  exact TensorTestFunction.adm_gl sf smt hn hc hD (hA.left sf g.1) (isLocallyConstantCompactSupport_tensor E (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left hF g.2) lP) C'
end SimpleTraceFormula.JacquetLanglandsIdentity
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate Classical
open MeasureTheory Filter
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ApproxIdentitySeparation
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction SimpleTraceFormula.Sep JacquetLanglandsIdentity
section
variable {H G G' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
theorem gen_ker (p : H →* G) (j : G →* H) (cj : Continuous j) (pj : ∀ b, p (j b) = b)
    (cm : ∀ k b, p k = 1 → Commute k (j b)) : Gen2 j p.ker.subtype :=
  ⟨cj, continuous_subtype_val, fun a b => (cm b a b.2).symm.eq, fun h =>
    ⟨p h, ⟨(j (p h))⁻¹ * h, by simp [MonoidHom.mem_ker, pj]⟩, by simp⟩⟩
variable {j : G →* H} {j' : G' →* H} (f : Gen2 j j') {π : UnitaryContinuousRep H} (dc : π.Disc) (X : URep G) {Z : Submodule ℂ π.E}
theorem adj_int {T} (hT : T ∈ BoundedIntertwiners X π j) (g y) : adjoint T (π.ρ (j g) y) = X.ρ g (adjoint T y) :=
  ext_inner_left ℂ fun v => by
    have a1 := (ur X).adj g⁻¹ v (adjoint T y)
    have a2 := π.adj (j g⁻¹) (T v) y
    rw [inv_inv] at a1
    rw [map_inv, inv_inv, ← map_inv] at a2
    rw [ContinuousLinearMap.adjoint_inner_right, ← a2]
    refine .trans ?_ a1
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (⟪·, y⟫_ℂ) (hT g⁻¹ v).symm
include f dc
theorem ex_adj (hZ : π.IrrSub Z) (a : Has X π j Z) {x} (hx : x ∈ Z) (x0 : x ≠ 0) : ∃ T ∈ BoundedIntertwiners X π j, adjoint T x ≠ 0 := by
  have le := (res H G G' _ _ f π dc Z hZ X).1 a
  by_contra! h
  refine x0 ((inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
  have : Iso X (π.comp j f.c1) ≤ (ℂ ∙ x)ᗮ := iso_le X (Submodule.isClosed_orthogonal _) fun T u => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← ContinuousLinearMap.adjoint_inner_right, h T.1 T.2,
      inner_zero_right]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this (le hx))
theorem isotypicProjection_eq_self (hZ : π.IrrSub Z) (a : Has X π j Z) {x} (hx : x ∈ Z) : IsotypicProjection₂ X (π.comp j f.c1) x = x :=
  isotypicProj_eq_self X ((res H G G' _ _ f π dc Z hZ X).1 a hx)
theorem isotypicProjection_eq_zero (hZ : π.IrrSub Z) (a : ¬ Has X π j Z) {x} (hx : x ∈ Z) : IsotypicProjection₂ X (π.comp j f.c1) x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 ((res H G G' _ _ f π dc Z hZ X).2 a hx)
omit dc
theorem commute_isotypicProjection (h : H) : Commute (π.L h) (IsotypicProjection₂ X (π.comp j f.c1)) := ContinuousLinearMap.ext fun y =>
  have := (Res.iso_ci f π X).hop
  ((Res.iso_ci f π X).proj h y).symm
theorem ex_map {H' : Type} [Group H'] [TopologicalSpace H'] {π' : UnitaryContinuousRep H'} {i : G →* H'} {Z'} (dc : π.Disc)
    (hZ : π.IrrSub Z) (a : Has X π j Z) (a' : Has X π' i Z') {x} (hx : x ∈ Z) (x0 : x ≠ 0) :
    ∃ B : π.E →L[ℂ] π'.E, B x ≠ 0 ∧ (∀ y, B y ∈ Z') ∧ ∀ g y, B (π.ρ (j g) y) = π'.ρ (i g) (B y) := by
  obtain ⟨T, hT, n⟩ := ex_adj f dc X hZ a hx x0
  obtain ⟨T', hT', T0, TZ⟩ := a'
  exact ⟨T' ∘L adjoint T, fun z => T0 (hom_zero hT' n z), fun y => TZ _, fun g y => by
    show T' (adjoint T _) = _
    rw [adj_int X hT, hT']; rfl⟩
end
theorem op_int {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m] (π π' : UnitaryContinuousRep G)
    (B : π.E →L[ℂ] π'.E) (hB : ∀ g y, B (π.ρ g y) = π'.ρ g (B y)) {h} (ih : Integrable h m) (y) :
    B (Op π m h y) = Op π' m h (B y) := by
  rw [Op_eq π ih, Op_eq π' ih, ← B.integral_comp_comm (π.op_int ih y)]
  exact integral_congr_ae (.of_forall fun g => by simp only [map_smul, hB])
theorem op_comm {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m] (π : UnitaryContinuousRep G)
    {B : π.E →L[ℂ] π.E} (hB : ∀ g, Commute (π.L g) B) (h) : Commute (Op π m h) B := by
  by_cases ih : Integrable h m
  · exact ContinuousLinearMap.ext fun y => (op_int π π B (fun g y => (congrArg (· y) (hB g).eq).symm) ih y).symm
  · rw [Op, dif_neg ih]; exact Commute.zero_left _
theorem op_mem' {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m] (π : UnitaryContinuousRep G)
    {Z} (hZ : π.IsClosedInvariant Z) (h) {y} (hy : y ∈ Z) : Op π m h y ∈ Z := by
  by_cases ih : Integrable h m
  · exact Glob.op_mem π hZ ih hy
  · rw [Op, dif_neg ih]; exact Z.zero_mem
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open Fin.NatCast Fin.CommRing in
theorem all_P {m : ℕ} (P : Fin (m + 1) → E →L[ℂ] E) (W : E →L[ℂ] E) (cm : ∀ k k', Commute (P k) (P k'))
    (id : ∀ k, P k * P k = P k) (hW : ∀ k, P (k + 1) * W = W * P k) {c c₀} (h₀ : HasTr W c₀) (h : HasTr (P 0 * W) c) :
    ∃ Q : E →L[ℂ] E, HasTr (W * Q) c ∧ (∀ k, Q * P k = Q) ∧ ∀ x, (∀ k, P k x = x) → Q x = x := by
  have : ∀ i : ℕ, ∃ Q : E →L[ℂ] E, HasTr (W * Q) c ∧ (∀ k, Commute Q (P k)) ∧
      (∀ l ≤ i, Q * P (-(l : Fin (m + 1))) = Q) ∧ ∀ x, (∀ k, P k x = x) → Q x = x := fun i => by
    induction i with
    | zero =>
      obtain ⟨c', a, b⟩ := cyc (P 0) h₀
      exact ⟨P 0, uniq a h ▸ b, cm 0, fun l hl => by simp [Nat.le_zero.1 hl, id], fun x hx => hx 0⟩
    | succ i ih =>
      obtain ⟨Q, a, b, d, e⟩ := ih
      obtain ⟨c', a1, a2⟩ := cyc (P (-(i : Fin (m + 1)))) a
      rw [mul_assoc, d i le_rfl] at a2
      rw [show -(i : Fin (m + 1)) = -((i + 1 : ℕ) : Fin (m + 1)) + 1 by push_cast; ring, ← mul_assoc, hW, mul_assoc] at a1
      refine ⟨_, uniq a2 a ▸ a1, fun k => (cm _ k).mul_left (b k), fun l hl => ?_, fun x hx => by
        rw [ContinuousLinearMap.mul_apply, e x hx, hx]⟩
      rcases hl.eq_or_lt with rfl | hl
      · rw [mul_assoc, (b _).eq, ← mul_assoc, id]
      · rw [mul_assoc, d l (Nat.lt_succ_iff.1 hl)]
  obtain ⟨Q, a, -, d, e⟩ := this m
  exact ⟨Q, a, fun k => by simpa using d (-k).val (Nat.lt_succ_iff.1 (-k).2), e⟩
end
end SimpleTraceFormula.ApproxIdentitySeparation
end
end
