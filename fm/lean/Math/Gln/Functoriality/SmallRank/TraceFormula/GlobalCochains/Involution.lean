import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PeriodicExtension
import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.InvariantMultiplierCommutation
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  (hD : IsFundamentalDomain Γ D μ)
theorem aut_empty_of_aut {𝒩 : Set (Subgroup H)} {θ : H ≃ₜ* H} (A : Aut Γ 𝒩 μ θ) : Aut Γ (∅ : Set (Subgroup H)) μ θ :=
  ⟨A.meas, A.lat, fun _ _ _ => ⟨fun _ U hU => hU.elim, fun _ U hU => hU.elim⟩⟩
include hD in
theorem int_θ {θ : H ≃ₜ* H} (A : Aut Γ (∅ : Set (Subgroup H)) μ θ) {h : H → ℂ}
    (hh : ∀ γ ∈ Γ, ∀ x, h (γ * x) = h x) : ∫ x in D, h (θ x) ∂μ = ∫ x in D, h x ∂μ := by
  rw [hD.setIntegral_eq (SimpleTraceFormula.SimpleTraceFormulaKernel.fdθ hD A) (f := fun x => h (θ x))
    fun g x => by show h (θ (g.1 * x)) = _; rw [map_mul, hh _ ((A.lat _).2 g.2)]]
  exact (SimpleTraceFormula.SimpleTraceFormulaKernel.mpθ A).setIntegral_preimage_emb θ.toHomeomorph.measurableEmbedding h D
theorem j_ae (f : C2S Γ μ D (∅ : Set (Subgroup H))) :
    (((jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD) f).val : Lp ℂ 2 (μ.restrict D)) : H → ℂ) =ᵐ[μ.restrict D] f.1 :=
  MemLp.coeFn_toLp f.2.2.2.1
theorem inner_ae {u w : (LC (∅ : Set (Subgroup H)) hD).E} {a b : H → ℂ}
    (hu : (u.val : H → ℂ) =ᵐ[μ.restrict D] a) (hw : (w.val : H → ℂ) =ᵐ[μ.restrict D] b) :
    ⟪u, w⟫_ℂ = ∫ x in D, ⟪a x, b x⟫_ℂ ∂μ := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [hu, hw] with x h1 h2
  exact congrArg₂ (fun p q : ℂ => ⟪p, q⟫_ℂ) h1 h2
theorem comm {θ : H ≃ₜ* H} (A : Aut Γ (∅ : Set (Subgroup H)) μ θ)
    {I : (LC (∅ : Set (Subgroup H)) hD).E ≃ₗᵢ[ℂ] (LC (∅ : Set (Subgroup H)) hD).E} (hI : IsCompositionOperator ∅ hD θ I)
    {F : H → ℝ} {M : (LC (∅ : Set (Subgroup H)) hD).E →L[ℂ] (LC (∅ : Set (Subgroup H)) hD).E}
    (hM : ∀ v : (LC (∅ : Set (Subgroup H)) hD).E, ((M v).val : H → ℂ) =ᵐ[μ.restrict D] fun x => (F x : ℂ) * (v.val : H → ℂ) x)
    (hθ : ∀ x, F (θ x) = F x) (hΓ : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) (v : (LC (∅ : Set (Subgroup H)) hD).E) :
    M (I v) = I (M v) := by
  have dn := denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD)
  have key : ∀ f g : C2S Γ μ D (∅ : Set (Subgroup H)),
      ⟪M (I (jH _ f)), I (jH _ g)⟫_ℂ = ⟪I (M (jH _ f)), I (jH _ g)⟫_ℂ := fun f g => by
    have mf := SimpleTraceFormula.SimpleTraceFormulaKernel.memθ hD A f.2
    have mg := SimpleTraceFormula.SimpleTraceFormulaKernel.memθ hD A g.2
    rw [LinearIsometryEquiv.inner_map_map, hI.fn f ⟨_, mf⟩ rfl, hI.fn g ⟨_, mg⟩ rfl]
    have ma : ∀ k : C2S Γ μ D (∅ : Set (Subgroup H)),
        ((M (jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD) k)).val : H → ℂ) =ᵐ[μ.restrict D] fun x => (F x : ℂ) * k.1 x :=
      fun k => (hM _).trans ((j_ae hD k).mono fun x h => by simp only [h])
    rw [inner_ae hD (ma ⟨_, mf⟩) (j_ae hD ⟨_, mg⟩), inner_ae hD (ma f) (j_ae hD g)]
    have := int_θ hD A (h := fun x => ⟪(F x : ℂ) * f.1 x, g.1 x⟫_ℂ) fun γ hγ x => by
      simp only [hΓ γ hγ, f.2.2.1 γ hγ, g.2.2.1 γ hγ]
    simpa only [hθ, Function.comp] using this
  have key2 : ∀ (f : C2S Γ μ D (∅ : Set (Subgroup H))) (w : (LC (∅ : Set (Subgroup H)) hD).E),
      ⟪M (I (jH _ f)), I w⟫_ℂ = ⟪I (M (jH _ f)), I w⟫_ℂ := fun f w =>
    dn.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) (key f)
  refine dn.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ext_inner_right ℂ fun w => ?_
  simpa using key2 f (I.symm w)
end UnitaryTraceFormula.InvariantMultiplierCommutation
end
end
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.InvolutionCommutation
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
def inc (f : C2S Γ μ D 𝒩) : C2S Γ μ D (∅ : Set (Subgroup H)) :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, fun U hU => hU.elim⟩
theorem le_cl : (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD))).topologicalClosure ≤
    (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD))).topologicalClosure :=
  Submodule.topologicalClosure_mono (by rintro _ ⟨f, rfl⟩; exact ⟨inc f, rfl⟩)
def J : (LC 𝒩 hD).E →ₗᵢ[ℂ] (LC (∅ : Set (Subgroup H)) hD).E where
  toFun u := ⟨u.1, le_cl hD u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl
theorem J_j (f : C2S Γ μ D 𝒩) : J hD (jH (cuspidalL2Space_closed_invariant hD) f) = jH (cuspidalL2Space_closed_invariant hD) (inc f) := rfl
theorem J_mem (v : (LC (∅ : Set (Subgroup H)) hD).E) :
    v ∈ (Submodule.span ℂ {v | ∃ (φ : H → ℂ) (h : φ ∈ C2S Γ μ D (∅ : Set (Subgroup H))), Cuspidal Γ 𝒩 φ ∧
      v = jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD) ⟨φ, h⟩}).topologicalClosure ↔ ∃ u, J (𝒩 := 𝒩) hD u = v := by
  constructor
  · intro hv
    have hc : IsClosed ((LinearMap.range (J (𝒩 := 𝒩) hD).toLinearMap : Submodule ℂ _) : Set (LC (∅ : Set (Subgroup H)) hD).E) := by
      rw [LinearMap.coe_range]
      exact (J (𝒩 := 𝒩) hD).isometry.isClosedEmbedding.isClosed_range
    refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hc) hv
    rintro _ ⟨φ, h, hc, rfl⟩
    exact ⟨jH (cuspidalL2Space_closed_invariant hD) ⟨φ, h.1, h.2.1, h.2.2.1, hc⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine (denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)).induction_on u
      ((Submodule.isClosed_topologicalClosure _).preimage (J hD).continuous) fun φ => ?_
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ.1, (inc φ).2, φ.2.2.2.2, rfl⟩)
theorem J_ρ (x : H) (u : (LC 𝒩 hD).E) :
    J hD ((LC 𝒩 hD).ρ x u) = (LC (∅ : Set (Subgroup H)) hD).ρ x (J hD u) := by
  show J hD (π0 _ x u) = π0 _ x (J hD u)
  refine (denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)).induction_on u
    (isClosed_eq ((J hD).continuous.comp (π0 _ x).continuous) ((π0 _ x).continuous.comp (J hD).continuous)) fun φ => ?_
  rw [π0_j _ hD, J_j, J_j, π0_j _ hD]
  rfl
theorem J_θ {θ : H ≃ₜ* H} (A : Aut Γ 𝒩 μ θ) (I₀ : (LC 𝒩 hD).E ≃ₗᵢ[ℂ] (LC 𝒩 hD).E)
    (Iθ : (LC (∅ : Set (Subgroup H)) hD).E ≃ₗᵢ[ℂ] (LC (∅ : Set (Subgroup H)) hD).E)
    (h₀ : IsCompositionOperator 𝒩 hD θ I₀) (hθ : IsCompositionOperator ∅ hD θ Iθ) (u : (LC 𝒩 hD).E) : J hD (I₀ u) = Iθ (J hD u) := by
  refine (denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)).induction_on u
    (isClosed_eq ((J hD).continuous.comp I₀.continuous) (Iθ.continuous.comp (J hD).continuous)) fun φ => ?_
  have m := SimpleTraceFormula.SimpleTraceFormulaKernel.memθ hD A φ.2
  rw [h₀.fn φ ⟨_, m⟩ rfl, J_j, J_j, hθ.fn (inc φ) (inc ⟨_, m⟩) rfl]
end UnitaryTraceFormula.InvolutionCommutation
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula.ProductIntegratedOperator
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N UnitaryTraceComparison.Tr
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  (hD : IsFundamentalDomain Γ D μ)
abbrev hs : ClosedInv Γ (∅ : Set (Subgroup H)) μ D (C2S Γ μ D (∅ : Set (Subgroup H))) := cuspidalL2Space_closed_invariant hD
def rv {a : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a) (g : H) : (LC (∅ : Set (Subgroup H)) hD).E :=
  (InnerProductSpace.toDual ℂ _).symm (ev (hs hD) ca sa g)
variable (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {a b : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a)
  (cb : Continuous b) (sb : HasCompactSupport b)
theorem inner_rv_eq_ev (g v) : ⟪rv hD ca sa g, v⟫_ℂ = ev (hs hD) ca sa g v := by
  simp only [rv, InnerProductSpace.toDual_symm_apply]
include hΓ
theorem ev_op (v) : ∃ m : (fun g => ev (hs hD) ca sa g v) ∈ C2S Γ μ D (∅ : Set (Subgroup H)),
    jH (hs hD) ⟨_, m⟩ = Op (LC (∅ : Set (Subgroup H)) hD) μ a v := by
  obtain ⟨m, e⟩ := ev_mem (hs hD) hD hΓ ca sa v
  exact ⟨m, by rw [e, Op_eq _ (ca.integrable_of_hasCompactSupport sa)]; rfl⟩
theorem exists_norm_rv_le_of_isCompact {K : Set H} (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ K, ‖rv hD ca sa g‖ ≤ C := by
  obtain ⟨C, h0, hC⟩ := ev_bd (hs hD) hD hΓ ca sa hK
  refine ⟨C, h0, fun g hg => ?_⟩
  rw [rv, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ h0 fun v => hC v g hg
theorem rv_mul_left_of_mem {γ} (hγ : γ ∈ Γ) (g) : rv hD ca sa (γ * g) = rv hD ca sa g :=
  ext_inner_right ℂ fun v => by
    obtain ⟨m, -⟩ := ev_op hD hΓ ca sa v
    rw [inner_rv_eq_ev, inner_rv_eq_ev]
    exact m.2.1 γ hγ g
theorem continuous_inner_rv (v) : Continuous fun g => ⟪rv hD ca sa g, v⟫_ℂ := by
  obtain ⟨m, -⟩ := ev_op hD hΓ ca sa v
  rw [show (fun g => ⟪rv hD ca sa g, v⟫_ℂ) = fun g => ev (hs hD) ca sa g v from funext fun g => inner_rv_eq_ev hD ca sa g v]
  exact m.1
include hD ca sa
theorem conj_kernel_mem_C2S (hf : μ D < ⊤) (x) : (fun y => conj (AutomorphicKernel Γ a x y)) ∈ C2S Γ μ D (∅ : Set (Subgroup H)) :=
  ((SimpleTraceFormula.adm H Γ μ D ∅ hD hf hΓ).1 a ca sa).2 (by simp) (fun U hU => by simp at hU) x
theorem rv_eq_jH_conj_kernel (hf : μ D < ⊤) (x) : rv hD ca sa x = jH (hs hD) ⟨_, conj_kernel_mem_C2S hD hΓ ca sa hf x⟩ := by
  refine ext_inner_right ℂ fun v => ?_
  refine (denseRange_jH (hs hD)).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => ?_
  rw [inner_rv_eq_ev, ev_j (hs hD) hD hΓ ca sa, inner_hilbertEmbedding]
  have c := φ.2.1
  have h := EisensteinContinuation.N.integrable_testFunction_mul_translate (μ := μ) ca sa c x
  refine (integral_eq_setIntegral_kernel hD ca.measurable c.measurable φ.2.2.1 h).trans (integral_congr_ae ?_)
  filter_upwards [jH_ae_eq_restrict (hs hD) ⟨_, conj_kernel_mem_C2S hD hΓ ca sa hf x⟩] with y hy
  rw [hy]; simp [mul_comm]
omit hD ca in
include sb in
theorem exists_finset_convolution_integrand_eq_zero (x' x : H) : ∃ F : Finset Γ, ∀ δ ∉ F, ∀ t ∈ tsupport a, b (t⁻¹ * x'⁻¹ * δ * x) = 0 := by
  obtain ⟨F, hF⟩ := exists_finset_vanishing_of_isCompact hΓ sb (sa.isCompact.inv.mul (isCompact_singleton (x := x'⁻¹))) (isCompact_singleton (x := x))
  exact ⟨F, fun δ hδ t ht => hF _ ⟨_, Set.inv_mem_inv.2 ht, _, rfl, rfl⟩ _ rfl δ hδ⟩
omit hD ca in
theorem convolution_eq_zero_of_notMem_finset {F : Finset Γ} {x' x : H} (h : ∀ δ ∉ F, ∀ t ∈ tsupport a, b (t⁻¹ * x'⁻¹ * δ * x) = 0) (δ) (hδ : δ ∉ F) :
    cv μ a b (x'⁻¹ * δ * x) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ tsupport a
  · have := h δ hδ t ht
    simp only [Pi.zero_apply]
    rw [show t⁻¹ * (x'⁻¹ * δ * x) = t⁻¹ * x'⁻¹ * δ * x by group, this, mul_zero]
  · simp [image_eq_zero_of_notMem_tsupport ht]
omit hD in
include ca cb sb in
theorem kernel_conv_eq_integral (x' x : H) : AutomorphicKernel Γ (cv μ a b) x' x = ∫ t, a t * AutomorphicKernel Γ b (x' * t) x ∂μ := by
  obtain ⟨F, hF⟩ := exists_finset_convolution_integrand_eq_zero hΓ sa sb x' x
  rw [AutomorphicKernel, tsum_eq_sum (s := F) (convolution_eq_zero_of_notMem_finset hΓ sa hF)]
  simp only [cv]
  rw [← integral_finsetSum (f := fun (δ : Γ) (t : H) => a t * b (t⁻¹ * (x'⁻¹ * δ * x))) _ fun δ _ =>
    (ca.mul (cb.comp (by fun_prop : Continuous fun t : H => t⁻¹ * (x'⁻¹ * δ * x)))).integrable_of_hasCompactSupport sa.mul_right]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ tsupport a
  · show ∑ δ ∈ F, a t * b (t⁻¹ * (x'⁻¹ * δ * x)) = a t * AutomorphicKernel Γ b (x' * t) x
    rw [AutomorphicKernel, tsum_eq_sum (s := F) fun δ hδ => by rw [mul_inv_rev]; exact hF δ hδ t ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [mul_inv_rev]; congr 2; group
  · simp [image_eq_zero_of_notMem_tsupport ht]
omit hD ca sa cb sb hΓ in
theorem conj_kernel_adjoint (x y : H) : conj (AutomorphicKernel Γ (adj b) x y) = AutomorphicKernel Γ b y x := by
  rw [AutomorphicKernel, Complex.conj_tsum, AutomorphicKernel, ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun δ => ?_
  simp [adj, mul_assoc]
include cb sb in
theorem inner_rv_pairing_eq_kernel_convolution (hf : μ D < ⊤) (ib : Continuous (adj b)) (ibs : HasCompactSupport (adj b)) (x' x : H) :
    ⟪rv hD ca sa x', rv hD ib ibs x⟫_ℂ = AutomorphicKernel Γ (cv μ a b) x' x := by
  rw [inner_rv_eq_ev, rv_eq_jH_conj_kernel hD hΓ ib ibs hf x, ev_j (hs hD) hD hΓ ca sa, kernel_conv_eq_integral hΓ ca sa cb sb]
  simp only [WhittakerL2Bounds.conv, conj_kernel_adjoint, id]
section core
omit ca sa hΓ
def IsMultiplicationOperator (g : H → ℝ) (M : (LC (∅ : Set (Subgroup H)) hD).E →L[ℂ] (LC (∅ : Set (Subgroup H)) hD).E) : Prop :=
  ∀ v : (LC (∅ : Set (Subgroup H)) hD).E, ((M v).1 : H → ℂ) =ᵐ[μ.restrict D] fun x => (g x : ℂ) * (v.1 : H → ℂ) x
variable {hD}
theorem star_M {g : H → ℝ} {M} (h : IsMultiplicationOperator hD g M) : star M = M := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  show inner ℂ (M x).1 y.1 = inner ℂ x.1 (M y).1
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h x, h y] with z h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring
theorem inner_of {S S' : (LC (∅ : Set (Subgroup H)) hD).E →L[ℂ] (LC (∅ : Set (Subgroup H)) hD).E}
    {w u : H → (LC (∅ : Set (Subgroup H)) hD).E}
    (hS : ∀ v, ((S v).1 : H → ℂ) =ᵐ[μ.restrict D] fun z => ⟪w z, v⟫_ℂ)
    (hS' : ∀ v, ((S' v).1 : H → ℂ) =ᵐ[μ.restrict D] fun z => ⟪u z, v⟫_ℂ) (v) :
    ⟪S' v, S v⟫_ℂ = ∫ z in D, ⟪v, u z⟫_ℂ * ⟪w z, v⟫_ℂ ∂μ := by
  show inner ℂ (S' v).1 (S v).1 = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hS v, hS' v] with z h1 h2
  rw [h1, h2, ← inner_conj_symm v (u z)]
  simp only [RCLike.inner_apply]
  ring
theorem tr_of (hf : μ D < ⊤) {S S' : (LC (∅ : Set (Subgroup H)) hD).E →L[ℂ] (LC (∅ : Set (Subgroup H)) hD).E}
    {w u : H → (LC (∅ : Set (Subgroup H)) hD).E} (mw : IsBoundedMeasurable (μ.restrict D) w) (mu : IsBoundedMeasurable (μ.restrict D) u)
    (hS : ∀ v, ((S v).1 : H → ℂ) =ᵐ[μ.restrict D] fun z => ⟪w z, v⟫_ℂ)
    (hS' : ∀ v, ((S' v).1 : H → ℂ) =ᵐ[μ.restrict D] fun z => ⟪u z, v⟫_ℂ) :
    HasTr (S * star S') (∫ z in D, ⟪w z, u z⟫_ℂ ∂μ) ∧ Integrable (fun z => ⟪w z, u z⟫_ℂ) (μ.restrict D) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have := sep (𝒩 := (∅ : Set (Subgroup H))) hD hf
  exact ⟨abs_tr mu mw (inner_of hS hS) (inner_of hS' hS') (inner_of hS hS'), (mu.inn mw).int⟩
variable (hD)
include ca sa hΓ in
theorem S_ae {θ : H ≃ₜ* H} (A : Aut Γ (∅ : Set (Subgroup H)) μ θ)
    {I : (LC (∅ : Set (Subgroup H)) hD).E ≃ₗᵢ[ℂ] (LC (∅ : Set (Subgroup H)) hD).E} (hI : IsCompositionOperator ∅ hD θ I) (v) :
    ((I (Op (LC (∅ : Set (Subgroup H)) hD) μ a v)).1 : H → ℂ) =ᵐ[μ.restrict D] fun z => ev (hs hD) ca sa (θ z) v := by
  obtain ⟨m, e⟩ := ev_op hD hΓ ca sa v
  have e2 : I (Op (LC (∅ : Set (Subgroup H)) hD) μ a v) = jH (hs hD) ⟨_, memθ hD A m⟩ := by
    rw [← e]; exact hI.fn ⟨_, m⟩ _ rfl
  rw [e2]
  exact jH_ae_eq_restrict (hs hD) ⟨_, memθ hD A m⟩
include ca sa hΓ in
theorem O_ae (v) :
    ((Op (LC (∅ : Set (Subgroup H)) hD) μ a v).1 : H → ℂ) =ᵐ[μ.restrict D] fun z => ev (hs hD) ca sa z v := by
  obtain ⟨m, e⟩ := ev_op hD hΓ ca sa v
  rw [← e]
  exact jH_ae_eq_restrict (hs hD) ⟨_, m⟩
include ca sa cb sb hΓ
theorem core {θ : H ≃ₜ* H} (A : Aut Γ (∅ : Set (Subgroup H)) μ θ) (hf : μ D < ⊤)
    {I : (LC (∅ : Set (Subgroup H)) hD).E ≃ₗᵢ[ℂ] (LC (∅ : Set (Subgroup H)) hD).E} (hI : IsCompositionOperator ∅ hD θ I)
    {g : H → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : ∀ x, g x ≤ C) {M} (hM : IsMultiplicationOperator hD g M)
    {Ω : Set H} (hΩ : IsCompact Ω) (hsp : ∀ x, g x ≠ 0 → ∃ γ ∈ Γ, γ * x ∈ Ω) :
    HasTr (M * (I.toContinuousLinearEquiv : _ →L[ℂ] _) * Op (LC (∅ : Set (Subgroup H)) hD) μ a *
        (Op (LC (∅ : Set (Subgroup H)) hD) μ b * M))
      (∫ x in D, ((g x : ℂ) ^ 2) * AutomorphicKernel Γ (cv μ a b) (θ x) x ∂μ) ∧
    Integrable (fun x => ((g x : ℂ) ^ 2) * AutomorphicKernel Γ (cv μ a b) (θ x) x) (μ.restrict D) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have := sep (𝒩 := (∅ : Set (Subgroup H))) hD hf
  have ib : Continuous (adj b) := Complex.continuous_conj.comp (cb.comp continuous_inv)
  have ibs : HasCompactSupport (adj b) :=
    (sb.comp_homeomorph (Homeomorph.inv H)).comp_left (g := conj) (map_zero _)
  have C0 : 0 ≤ C := (hg0 1).trans (hC 1)
  let W := fun x => (g x : ℂ) • rv hD ca sa (θ x)
  let U := fun x => (g x : ℂ) • rv hD ib ibs x
  obtain ⟨Ca, Ca0, hCa⟩ := exists_norm_rv_le_of_isCompact hD hΓ ca sa (hΩ.image θ.continuous)
  obtain ⟨Cb, Cb0, hCb⟩ := exists_norm_rv_le_of_isCompact hD hΓ ib ibs hΩ
  have bW : ∀ x, ‖W x‖ ≤ C * Ca := fun x => by
    by_cases h : g x = 0
    · simp only [W, h, Complex.ofReal_zero, zero_smul, norm_zero]; positivity
    · obtain ⟨γ, hγ, m⟩ := hsp x h
      have e : rv hD ca sa (θ x) = rv hD ca sa (θ (γ * x)) := by
        rw [map_mul, rv_mul_left_of_mem hD hΓ ca sa ((A.lat γ).2 hγ)]
      simp only [W]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hg0 x), e]
      exact mul_le_mul (hC x) (hCa _ ⟨_, m, rfl⟩) (norm_nonneg _) C0
  have bU : ∀ x, ‖U x‖ ≤ C * Cb := fun x => by
    by_cases h : g x = 0
    · simp only [U, h, Complex.ofReal_zero, zero_smul, norm_zero]; positivity
    · obtain ⟨γ, hγ, m⟩ := hsp x h
      simp only [U]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hg0 x), ← rv_mul_left_of_mem hD hΓ ib ibs hγ]
      exact mul_le_mul (hC x) (hCb _ m) (norm_nonneg _) C0
  have rc : ∀ {c : H → ℂ} (cc : Continuous c) (sc : HasCompactSupport c) (e), Continuous fun x => ⟪e, rv hD cc sc x⟫_ℂ :=
    fun cc sc e => by
      simpa only [Function.comp_def, inner_conj_symm] using Complex.continuous_conj.comp (continuous_inner_rv hD hΓ cc sc e)
  have mW : IsBoundedMeasurable (μ.restrict D) W := ⟨pettis_aeStronglyMeasurable fun e => by
    simp only [W, inner_smul_right]
    exact ((Complex.measurable_ofReal.comp hg).mul ((rc ca sa e).comp θ.continuous).measurable).aestronglyMeasurable,
    _, bW⟩
  have mU : IsBoundedMeasurable (μ.restrict D) U := ⟨pettis_aeStronglyMeasurable fun e => by
    simp only [U, inner_smul_right]
    exact ((Complex.measurable_ofReal.comp hg).mul (rc ib ibs e).measurable).aestronglyMeasurable, _, bU⟩
  have hS : ∀ v, ((M (I (Op (LC (∅ : Set (Subgroup H)) hD) μ a v))).1 : H → ℂ)
      =ᵐ[μ.restrict D] fun z => ⟪W z, v⟫_ℂ := fun v => by
    filter_upwards [hM (I (Op (LC (∅ : Set (Subgroup H)) hD) μ a v)), S_ae hD hΓ ca sa A hI v] with z h1 h2
    rw [h1, h2]
    simp only [W, inner_smul_left, Complex.conj_ofReal, inner_rv_eq_ev hD ca sa]
  have hS' : ∀ v, ((M (Op (LC (∅ : Set (Subgroup H)) hD) μ (adj b) v)).1 : H → ℂ)
      =ᵐ[μ.restrict D] fun z => ⟪U z, v⟫_ℂ := fun v => by
    filter_upwards [hM (Op (LC (∅ : Set (Subgroup H)) hD) μ (adj b) v), O_ae hD hΓ ib ibs v] with z h1 h2
    rw [h1, h2]
    simp only [U, inner_smul_left, Complex.conj_ofReal, inner_rv_eq_ev hD ib ibs]
  have st : star (M * Op (LC (∅ : Set (Subgroup H)) hD) μ (adj b)) = Op (LC (∅ : Set (Subgroup H)) hD) μ b * M := by
    rw [star_mul, star_M hM, Op_adj _ (cb.integrable_of_hasCompactSupport sb), star_star]
  have val : ∀ x, ⟪W x, U x⟫_ℂ = ((g x : ℂ) ^ 2) * AutomorphicKernel Γ (cv μ a b) (θ x) x := fun x => by
    simp only [W, U, inner_smul_left, inner_smul_right, inner_rv_pairing_eq_kernel_convolution hD hΓ ca sa cb sb hf ib ibs, Complex.conj_ofReal]
    ring
  have t := tr_of (S := M * (I.toContinuousLinearEquiv : _ →L[ℂ] _) * Op (LC (∅ : Set (Subgroup H)) hD) μ a)
    (S' := M * Op (LC (∅ : Set (Subgroup H)) hD) μ (adj b)) hf mW mU hS hS'
  rw [st] at t
  simp only [val] at t
  exact t
end core
end TwistedTraceFormula.ProductIntegratedOperator
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula.HilbertSchmidtConvolution
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N WhittakerL2Bounds TwistedTraceFormula.ProductIntegratedOperator
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
def ConjugateCount (Γ : Subgroup H) (U : Set H) (x : H) : ℝ := ∑' γ : Γ, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ * x)
theorem fin_conj (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {U : Set H} (hU : IsCompact U) (x : H) :
    {γ : Γ | x⁻¹ * γ.1 * x ∈ U}.Finite := by
  have hc : IsCompact ((fun u => x * u * x⁻¹) '' U) := hU.image (by fun_prop)
  refine Set.Finite.of_injOn (f := Subtype.val) (t := ((fun u => x * u * x⁻¹) '' U) ∩ Γ) ?_
    Subtype.val_injective.injOn (hΓ _ hc)
  intro γ hγ
  exact ⟨⟨_, hγ, by group⟩, γ.2⟩
theorem Nc_eq_ncard {U : Set H} {x : H} (hf : {γ : Γ | x⁻¹ * γ.1 * x ∈ U}.Finite) :
    ConjugateCount Γ U x = ({γ : Γ | x⁻¹ * γ.1 * x ∈ U}.ncard : ℝ) := by
  classical
  rw [ConjugateCount, tsum_eq_sum (s := hf.toFinset) fun γ h => by
    rw [Set.indicator_of_notMem]
    simpa using h]
  rw [Finset.sum_congr rfl fun γ h => Set.indicator_of_mem (by simpa using h) _,
    Set.ncard_eq_toFinset_card _ hf]
  simp
theorem conjCount_Nc_nonneg (Γ : Subgroup H) (U : Set H) (x : H) : 0 ≤ ConjugateCount Γ U x :=
  tsum_nonneg fun γ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
theorem cnt_le (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {S U : Set H} (hU : IsCompact U) (hSU : S * S⁻¹ ⊆ U)
    (x y : H) : {γ : Γ | γ.1 * y ∈ (fun s => x * s) '' S}.Finite ∧
      ({γ : Γ | γ.1 * y ∈ (fun s => x * s) '' S}.ncard : ℝ) ≤ ConjugateCount Γ U x := by
  have fin := fin_conj hΓ hU x
  rcases {γ : Γ | γ.1 * y ∈ (fun s => x * s) '' S}.eq_empty_or_nonempty with e | ⟨γ₀, s₀, hs₀, h₀⟩
  · rw [e]
    simp [conjCount_Nc_nonneg]
  have m : ∀ γ ∈ {γ : Γ | γ.1 * y ∈ (fun s => x * s) '' S}, γ * γ₀⁻¹ ∈ {γ : Γ | x⁻¹ * γ.1 * x ∈ U} := by
    rintro γ ⟨s, hs, h⟩
    refine hSU ⟨s, hs, s₀⁻¹, Set.inv_mem_inv.2 hs₀, ?_⟩
    simp only at h h₀
    have e1 : γ.1 = x * s * y⁻¹ := by rw [h]; group
    have e2 : γ₀.1 = x * s₀ * y⁻¹ := by rw [h₀]; group
    show s * s₀⁻¹ = x⁻¹ * (γ.1 * (γ₀.1)⁻¹) * x
    rw [e1, e2]
    group
  have i : Set.InjOn (fun γ : Γ => γ * γ₀⁻¹) {γ : Γ | γ.1 * y ∈ (fun s => x * s) '' S} := fun a _ b _ h =>
    mul_right_cancel h
  refine ⟨Set.Finite.of_injOn m i fin, ?_⟩
  rw [Nc_eq_ncard fin]
  exact_mod_cast Set.ncard_le_ncard_of_injOn _ m i fin
variable {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
  (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {a : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a)
  {U : Set H} (hU : IsCompact U) (hSU : tsupport a * (tsupport a)⁻¹ ⊆ U)
include hD hΓ hU hSU ca sa
theorem conv_le (φ : σ) (g : H) : ‖conv μ id a φ.1 g‖ ≤
    (eLpNorm a 2 μ).toReal * Real.sqrt (ConjugateCount Γ U g) * ‖jH hσ φ‖ := by
  have N0 := conjCount_Nc_nonneg Γ U g
  have aL : MemLp a 2 μ := ca.memLp_of_hasCompactSupport sa
  have c := hσ.1 φ.2
  set S := (fun s => g * s) '' tsupport a with hS
  have Sc : IsCompact S := sa.isCompact.image (by fun_prop)
  have Sm : MeasurableSet S := Sc.measurableSet
  have m1 : Measurable fun x => S.indicator φ.1 (g * x) :=
    (c.1.measurable.indicator Sm).comp (measurable_const_mul g)
  have h1 : ‖conv μ id a φ.1 g‖ₑ ≤ eLpNorm a 2 μ * eLpNorm (fun x => S.indicator φ.1 (g * x)) 2 μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono fun x => ?_)
      (holder ca.aestronglyMeasurable m1.aestronglyMeasurable))
    by_cases e : a x = 0
    · simp [e]
    · have hm : g * x ∈ S := ⟨x, subset_tsupport _ e, rfl⟩
      rw [enorm_mul, Set.indicator_of_mem hm]; rfl
  have h2 : eLpNorm (fun x => S.indicator φ.1 (g * x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (ConjugateCount Γ U g)) * eLpNorm φ.1 2 (μ.restrict D) := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq₂ _ m1.aestronglyMeasurable,
      eLpNorm_two_sq₂ _ c.2.2.1.aestronglyMeasurable,
      lintegral_mul_left_eq_self (fun x => ‖S.indicator φ.1 x‖ₑ ^ 2) g, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt N0]
    refine le_trans (le_of_eq ?_) (lint_count hD Sm (cnt_le hΓ hU hSU g) (f := fun x => ‖φ.1 x‖ₑ ^ 2)
      (c.1.measurable.enorm.pow_const 2) fun γ hγ g => by rw [c.2.1 γ hγ])
    rw [← lintegral_indicator Sm]
    exact lintegral_congr fun x => by by_cases e : x ∈ S <;> simp [e]
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top aL.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    c.2.2.1.eLpNorm_ne_top)) (h1.trans (mul_le_mul_right h2 _))
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h3
  rw [norm_hilbertEmbedding, mul_assoc]; exact h3
theorem ev_le (v : HS hσ) (g : H) : ‖ev hσ ca sa g v‖ ≤
    (eLpNorm a 2 μ).toReal * Real.sqrt (ConjugateCount Γ U g) * ‖v‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_jH hσ) _ (fun φ => conv_le hσ hD hΓ ca sa hU hSU φ g) v
theorem norm_rv_sq_le_conjugateCount (g : H) : ‖rv hD ca sa g‖ ^ 2 ≤ (eLpNorm a 2 μ).toReal ^ 2 * ConjugateCount Γ U g := by
  have h0 : 0 ≤ (eLpNorm a 2 μ).toReal * Real.sqrt (ConjugateCount Γ U g) := by positivity
  have : ‖rv hD ca sa g‖ ≤ (eLpNorm a 2 μ).toReal * Real.sqrt (ConjugateCount Γ U g) := by
    rw [rv, LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ev_le (hs hD) hD hΓ ca sa hU hSU v g
  calc _ ≤ ((eLpNorm a 2 μ).toReal * Real.sqrt (ConjugateCount Γ U g)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (conjCount_Nc_nonneg _ _ _)]
end TwistedTraceFormula.HilbertSchmidtConvolution
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace WeightedCountingBound
open HilbertSchmidtConvolution
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H} {r : ℕ}
def a0 (Γ : Subgroup H) (f : H → Fin r → Fin r → ℂ) (y y' : H) (p q : Fin r) : ℂ :=
  ∑' γ : Γ, f (y⁻¹ * γ * y') p q
section
variable {f : H → Fin r → Fin r → ℂ} {S U : Set H} (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
  (hU : IsCompact U) (hSU : S * S⁻¹ ⊆ U) (hf0 : ∀ x, x ∉ S → f x = 0)
include hΓ hU hSU hf0
theorem sub_fin (y y' : H) (k l : Fin r) :
    (Function.support fun γ : Γ => f (y⁻¹ * γ * y') k l) ⊆ {γ : Γ | γ.1 * y' ∈ (fun s => y * s) '' S} := by
  intro γ hγ
  have : y⁻¹ * γ * y' ∈ S := by
    by_contra h
    exact hγ (by simp [hf0 _ h])
  exact ⟨_, this, by group⟩
theorem summable_kernel_entry (y y' : H) (k l : Fin r) : Summable fun γ : Γ => f (y⁻¹ * γ * y') k l :=
  summable_of_finite_support ((cnt_le hΓ hU hSU y y').1.subset (sub_fin hΓ hU hSU hf0 y y' k l))
theorem a0_meas (hfm : ∀ k l, Measurable fun x => f x k l) : Measurable fun p : H × H => a0 Γ f p.1 p.2 := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun k => CompatibilityTheory.measurable_pi_lambda _ fun l => ?_
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset Γ))
    (f := fun (s : Finset Γ) (p : H × H) => ∑ γ ∈ s, f (p.1⁻¹ * (γ : H) * p.2) k l) (fun s => ?_) ?_
  · refine Finset.measurable_sum _ fun γ _ => (hfm k l).comp ?_
    exact (show Continuous fun p : H × H => p.1⁻¹ * (γ : H) * p.2 by fun_prop).measurable
  · rw [tendsto_pi_nhds]
    intro p
    exact (summable_kernel_entry hΓ hU hSU hf0 p.1 p.2 k l).hasSum
theorem sq_bd (y y' : H) (k l : Fin r) : ENNReal.ofReal (‖a0 Γ f y y' k l‖ ^ 2) ≤
    ENNReal.ofReal (ConjugateCount Γ U y) * ∑' γ : Γ, ‖f (y⁻¹ * γ * y') k l‖ₑ ^ 2 := by
  obtain ⟨hfin, hcard⟩ := cnt_le hΓ hU hSU y y'
  set s := hfin.toFinset with hs
  have e : a0 Γ f y y' k l = ∑ γ ∈ s, f (y⁻¹ * γ * y') k l := by
    refine tsum_eq_sum fun γ hγ => ?_
    by_contra h
    exact hγ (hfin.mem_toFinset.2 (sub_fin hΓ hU hSU hf0 y y' k l h))
  have h1 : ‖a0 Γ f y y' k l‖ ^ 2 ≤ (s.card : ℝ) * ∑ γ ∈ s, ‖f (y⁻¹ * γ * y') k l‖ ^ 2 := by
    rw [e]
    calc _ ≤ (∑ γ ∈ s, ‖f (y⁻¹ * γ * y') k l‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have h2 : (s.card : ℝ) ≤ ConjugateCount Γ U y := by
    rwa [Set.ncard_eq_toFinset_card _ hfin] at hcard
  calc _ ≤ ENNReal.ofReal (ConjugateCount Γ U y * ∑ γ ∈ s, ‖f (y⁻¹ * γ * y') k l‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (h1.trans (by gcongr))
    _ = ENNReal.ofReal (ConjugateCount Γ U y) * ∑ γ ∈ s, ‖f (y⁻¹ * γ * y') k l‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (conjCount_Nc_nonneg _ _ _), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        congr 1
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _
end
theorem inner_eq (hD : IsFundamentalDomain Γ D μ) {g : H → ℂ} (hg : Measurable g) (y : H) :
    ∫⁻ y' in D, ∑' γ : Γ, ‖g (y⁻¹ * γ * y')‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have hmγ : ∀ γ : Γ, Measurable fun z => ‖g (y⁻¹ * γ * z)‖ₑ ^ 2 := fun γ =>
    (hg.comp (show Continuous fun z : H => y⁻¹ * (γ : H) * z by fun_prop).measurable).enorm.pow_const 2
  rw [lintegral_tsum fun γ : Γ => (hmγ γ).aemeasurable,
    ← lintegral_mul_left_eq_self (fun x => ‖g x‖ₑ ^ 2) y⁻¹, hD.lintegral_eq_tsum'' (fun z => ‖g (y⁻¹ * z)‖ₑ ^ 2)]
  refine tsum_congr fun γ => lintegral_congr fun z => ?_
  simp [Subgroup.smul_def, mul_assoc]
theorem ker_int (hD : IsFundamentalDomain Γ D μ) {f : H → Fin r → Fin r → ℂ} {S U : Set H}
    (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (hU : IsCompact U) (hSU : S * S⁻¹ ⊆ U)
    (hf0 : ∀ x, x ∉ S → f x = 0) (hfm : ∀ k l, Measurable fun x => f x k l)
    (hL : ∀ k l, ∫⁻ x, ‖f x k l‖ₑ ^ 2 ∂μ ≠ ⊤) {w : H → ℝ} (hwm : Measurable w)
    (hc : ∫⁻ y in D, ENNReal.ofReal (w y ^ 2 * ConjugateCount Γ U y) ∂μ ≠ ⊤) :
    Integrable (fun p : H × H => w p.1 ^ 2 * ∑ k, ∑ l, ‖a0 Γ f p.1 p.2 k l‖ ^ 2)
      ((μ.restrict D).prod (μ.restrict D)) := by
  have ha := a0_meas hΓ hU hSU hf0 hfm
  have hkl : ∀ k l, Measurable fun p : H × H => a0 Γ f p.1 p.2 k l := fun k l =>
    (measurable_pi_apply l).comp ((measurable_pi_apply k).comp ha)
  have hm : Measurable fun p : H × H => w p.1 ^ 2 * ∑ k, ∑ l, ‖a0 Γ f p.1 p.2 k l‖ ^ 2 :=
    ((hwm.comp measurable_fst).pow_const 2).mul (Finset.measurable_sum _ fun k _ =>
      Finset.measurable_sum _ fun l _ => (hkl k l).norm.pow_const 2)
  have h0 : ∀ p : H × H, 0 ≤ w p.1 ^ 2 * ∑ k, ∑ l, ‖a0 Γ f p.1 p.2 k l‖ ^ 2 := fun p => by positivity
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall h0), lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  set Cf : ℝ≥0∞ := ∑ k, ∑ l, ∫⁻ x, ‖f x k l‖ₑ ^ 2 ∂μ with hCf
  have hCft : Cf ≠ ⊤ := by
    simp only [hCf, ne_eq, ENNReal.sum_eq_top, not_exists, not_and]
    exact fun k _ l _ => hL k l
  have hTm : ∀ y k l, Measurable fun y' => ∑' γ : Γ, ‖f (y⁻¹ * γ * y') k l‖ₑ ^ 2 := fun y k l =>
    Measurable.ennreal_tsum fun γ => ((hfm k l).comp
      (show Continuous fun z : H => y⁻¹ * (γ : H) * z by fun_prop).measurable).enorm.pow_const 2
  have hb : ∀ y, ∫⁻ y', ENNReal.ofReal (w y ^ 2 * ∑ k, ∑ l, ‖a0 Γ f y y' k l‖ ^ 2) ∂μ.restrict D ≤
      ENNReal.ofReal (w y ^ 2 * ConjugateCount Γ U y) * Cf := by
    intro y
    have hpt : ∀ y', ENNReal.ofReal (w y ^ 2 * ∑ k, ∑ l, ‖a0 Γ f y y' k l‖ ^ 2) ≤
        ENNReal.ofReal (w y ^ 2 * ConjugateCount Γ U y) * ∑ k, ∑ l, ∑' γ : Γ, ‖f (y⁻¹ * γ * y') k l‖ₑ ^ 2 := by
      intro y'
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      gcongr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => sq_bd hΓ hU hSU hf0 y y' k l
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hCf,
      lintegral_finset_sum _ fun k _ => Finset.measurable_sum _ fun l _ => hTm y k l]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_finset_sum _ fun l _ => hTm y k l]
    exact Finset.sum_congr rfl fun l _ => inner_eq hD (g := fun x => f x k l) (hfm k l) y
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_mul_const' _ _ hCft]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc) (lt_top_iff_ne_top.2 hCft)
end WeightedCountingBound
end TwistedTraceFormula
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ProductIntegratedOperator
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis
section blocks
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {P : Type} [Fintype P] [DecidableEq P]
def inj (p : P) : E →L[ℂ] PiLp 2 (fun _ : P => E) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : P => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : P => E) p)
def prj (q : P) : PiLp 2 (fun _ : P => E) →L[ℂ] E :=
  (ContinuousLinearMap.proj q).comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : P => E)).toContinuousLinearMap
theorem inj_apply (p : P) (x : E) (q : P) : inj p x q = (Pi.single p x : P → E) q := rfl
theorem prj_apply (q : P) (v : PiLp 2 (fun _ : P => E)) : prj q v = v q := rfl
theorem norm_inj (p : P) (x : E) : ‖inj p x‖ = ‖x‖ := PiLp.norm_single 2 (fun _ : P => E) p x
theorem inner_inj (q : P) (x : E) (v : PiLp 2 (fun _ : P => E)) : ⟪inj q x, v⟫_ℂ = ⟪x, v q⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single q]
  · simp [inj_apply]
  · intro b _ hb
    simp [inj_apply, Pi.single_eq_of_ne hb]
  · simp
theorem hasTr_blk (p q : P) {X : E →L[ℂ] E} {c : ℂ} (h : HasTr X c) :
    HasTr (inj p ∘L X ∘L prj q) (if p = q then c else 0) := by
  obtain ⟨u, w, su, sw, hv, hc⟩ := h
  refine ⟨fun i => inj p (u i), fun i => inj q (w i), by simpa only [norm_inj] using su,
    by simpa only [norm_inj] using sw, fun v => ?_, ?_⟩
  · have := (inj p).hasSum (hv (v q))
    simp only [map_smul] at this
    simp only [inner_inj]
    exact this
  · simp only [inner_inj, inj_apply]
    by_cases e : p = q
    · subst e; simpa using hc
    · simp only [if_neg e]
      simpa [Pi.single_eq_of_ne (Ne.symm e)] using hasSum_zero
theorem hasTr_blocks (Y : P → P → E →L[ℂ] E) (c : P → P → ℂ) (h : ∀ p q, HasTr (Y p q) (c p q)) :
    ∃ T : PiLp 2 (fun _ : P => E) →L[ℂ] PiLp 2 (fun _ : P => E), (∀ x p, T x p = ∑ q, Y p q (x q)) ∧
      HasTr T (∑ p, c p p) := by
  refine ⟨∑ z : P × P, inj z.1 ∘L Y z.1 z.2 ∘L prj z.2, fun x p => ?_, ?_⟩
  · rw [← prj_apply p, ContinuousLinearMap.sum_apply, map_sum, Fintype.sum_prod_type, Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp [inj_apply, prj_apply]
    · intro b _ hb
      refine Finset.sum_eq_zero fun q _ => ?_
      show inj b (Y b q (x q)) p = 0
      rw [inj_apply, Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  · have := hasTr_sum traceCalculus_holds Finset.univ (fun z : P × P => inj z.1 ∘L Y z.1 z.2 ∘L prj z.2)
      (fun z => if z.1 = z.2 then c z.1 z.2 else 0) fun z => hasTr_blk _ _ (h _ _)
    convert this using 1
    rw [Fintype.sum_prod_type]
    simp
theorem hasTr_smul {X : E →L[ℂ] E} {c : ℂ} (a : ℂ) (h : HasTr X c) : HasTr (a • X) (a * c) := by
  have z : HasTr (0 : E →L[ℂ] E) 0 := ⟨0, 0, by simp [summable_zero], by simp [summable_zero], by simp [hasSum_zero], by simp [hasSum_zero]⟩
  simpa using (traceCalculus_holds E).2.1 X 0 c 0 a h z
end blocks
section kr
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
include hΓ
theorem summable_convolution_translates {a b : H → ℂ} (sa : HasCompactSupport a) (sb : HasCompactSupport b) (x' x : H) :
    Summable fun δ : Γ => cv μ a b (x'⁻¹ * δ * x) := by
  obtain ⟨F, hF⟩ := exists_finset_convolution_integrand_eq_zero hΓ sa sb x' x
  exact summable_of_ne_finset_zero (convolution_eq_zero_of_notMem_finset hΓ sa hF)
theorem kernel_sum_mul_conv {J : Type} (s : Finset J) (c : J → ℂ) {a b : J → H → ℂ} (sa : ∀ j, HasCompactSupport (a j))
    (sb : ∀ j, HasCompactSupport (b j)) (x' x : H) :
    AutomorphicKernel Γ (fun g => ∑ j ∈ s, c j * cv μ (a j) (b j) g) x' x = ∑ j ∈ s, c j * AutomorphicKernel Γ (cv μ (a j) (b j)) x' x := by
  simp only [AutomorphicKernel]
  rw [Summable.tsum_finsetSum fun j _ => (summable_convolution_translates hΓ (sa j) (sb j) x' x).mul_left (c j)]
  exact Finset.sum_congr rfl fun j _ => tsum_mul_left
end kr
end TwistedTraceFormula.ProductIntegratedOperator
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula.ProductIntegratedOperator
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis
theorem prod_tr {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (X Y : ∀ i, Matrix (A i) (A i) ℂ) : ∏ i, (X i * Y i).trace =
      ∑ p : ∀ i, A i, ∑ s : ∀ i, A i, (∏ i, X i (p i) (s i)) * ∏ i, Y i (s i) (p i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun s _ => Finset.prod_mul_distrib
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
include hΓ in
theorem assemble {θ : H ≃ₜ* H} (A : Aut Γ (∅ : Set (Subgroup H)) μ θ) (hf : μ D < ⊤)
    {I : (LC (∅ : Set (Subgroup H)) hD).E ≃ₗᵢ[ℂ] (LC (∅ : Set (Subgroup H)) hD).E} (hI : IsCompositionOperator ∅ hD θ I)
    {g : H → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : ∀ x, g x ≤ C) {M} (hM : IsMultiplicationOperator hD g M)
    {Ω : Set H} (hΩ : IsCompact Ω) (hsp : ∀ x, g x ≠ 0 → ∃ γ ∈ Γ, γ * x ∈ Ω)
    {P : Type} [Fintype P] [DecidableEq P] (S : P → P → ℂ) {a b : P → P → H → ℂ} (ca : ∀ s r, Continuous (a s r))
    (sa : ∀ s r, HasCompactSupport (a s r)) (cb : ∀ s r, Continuous (b s r)) (sb : ∀ s r, HasCompactSupport (b s r)) :
    ∃ T : PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E) →L[ℂ] PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E),
      (∀ x p, T x p = ∑ q, ∑ z : P × P, S p z.1 • M (I (Op (LC (∅ : Set (Subgroup H)) hD) μ (a z.1 z.2)
          (Op (LC (∅ : Set (Subgroup H)) hD) μ (b z.2 q) (M (x q)))))) ∧
      HasTr T (∫ x in D, ((g x : ℂ) ^ 2) * AutomorphicKernel Γ (fun y => ∑ j : P × P × P, S j.1 j.2.1 *
        cv μ (a j.2.1 j.2.2) (b j.2.2 j.1) y) (θ x) x ∂μ) := by
  have hX := fun (z : P × P) (q : P) => core hD hΓ (ca z.1 z.2) (sa z.1 z.2) (cb z.2 q) (sb z.2 q) A hf hI hg hg0 hC hM hΩ hsp
  obtain ⟨T, hT, hTr⟩ := hasTr_blocks (fun p q => ∑ z : P × P, S p z.1 • (M * (I.toContinuousLinearEquiv : _ →L[ℂ] _) *
      Op (LC (∅ : Set (Subgroup H)) hD) μ (a z.1 z.2) * (Op (LC (∅ : Set (Subgroup H)) hD) μ (b z.2 q) * M)))
    (fun p q => ∑ z : P × P, S p z.1 * ∫ x in D, ((g x : ℂ) ^ 2) * AutomorphicKernel Γ (cv μ (a z.1 z.2) (b z.2 q)) (θ x) x ∂μ)
    fun p q => hasTr_sum traceCalculus_holds Finset.univ _ _ fun z => hasTr_smul _ (hX z q).1
  refine ⟨T, fun x p => ?_, ?_⟩
  · rw [hT]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ContinuousLinearMap.sum_apply]
    rfl
  · convert hTr using 1
    have k : ∀ x, AutomorphicKernel Γ (fun y => ∑ j : P × P × P, S j.1 j.2.1 * cv μ (a j.2.1 j.2.2) (b j.2.2 j.1) y) (θ x) x =
        ∑ j : P × P × P, S j.1 j.2.1 * AutomorphicKernel Γ (cv μ (a j.2.1 j.2.2) (b j.2.2 j.1)) (θ x) x := fun x =>
      kernel_sum_mul_conv hΓ Finset.univ _ (fun j => sa _ _) (fun j => sb _ _) _ _
    simp only [k, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => by
      have := ((hX (j.2.1, j.2.2) j.1).2).const_mul (S j.1 j.2.1)
      refine this.congr (.of_forall fun x => ?_)
      simp only []
      ring]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun z _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only []
    ring
end TwistedTraceFormula.ProductIntegratedOperator
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace WeightedCountingBound
open HilbertSchmidtConvolution S S.E4 S.E5 S.E6 S.PeriodicExtensionCongruence S.E8
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H} {r : ℕ}
theorem unfold (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ} (hφ : Integrable φ μ) :
    ∫ z, φ z ∂μ = ∫ z in D, ∑' γ : Γ, φ (γ * z) ∂μ := by
  rw [hD.integral_eq_tsum'' φ hφ, integral_tsum]
  · rfl
  · intro γ
    exact (hφ.1.comp_quasiMeasurePreserving
      (measurePreserving_mul_left μ (γ : H)).quasiMeasurePreserving).mono_measure Measure.restrict_le_self
  · have := hD.lintegral_eq_tsum'' (fun z => ‖φ z‖ₑ)
    have e : ∑' γ : Γ, ∫⁻ z in D, ‖φ (γ * z)‖ₑ ∂μ = ∫⁻ z, ‖φ z‖ₑ ∂μ := this.symm
    rw [e]
    exact hφ.2.ne
theorem hasKer_of_ae_eq_TO (hD : IsFundamentalDomain Γ D μ) {f : H → Fin r → Fin r → ℂ} {S U : Set H}
    (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (hU : IsCompact U) (hSU : S * S⁻¹ ⊆ U)
    (hf0 : ∀ x, x ∉ S → f x = 0)
    {A : H → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)}
    (hA : ∀ x v p, A x v p = ∑ q, f x p q * v q) {b : H → ℝ≥0∞}
    (h : IntegralOperatorBounds μ id A b 1 (fun _ => (1 : ℝ)))
    (B : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r)
    (hB : ∀ u, (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D]
      fun y => (1 : ℝ) • TranslationIntegralOperator μ id A (gu Γ D (fun _ => (1 : ℝ)) u) y) :
    HasKer B (a0 Γ f) := by
  intro u
  have hw : ∀ y : H, (0 : ℝ) < (fun _ => (1 : ℝ)) y := fun _ => one_pos
  have hwm : Measurable fun _ : H => (1 : ℝ) := measurable_const
  have hwp : ∀ γ ∈ Γ, ∀ a, (fun _ : H => (1 : ℝ)) (γ * a) = (fun _ : H => (1 : ℝ)) a := fun _ _ _ => rfl
  set G := gu Γ D (fun _ => (1 : ℝ)) (u : H → EuclideanSpace ℂ (Fin r)) with hGd
  have hG : AEStronglyMeasurable G μ := aestronglyMeasurable_gu hD hw hwm hwp (Lp.aestronglyMeasurable u)
  have hp : ∀ γ ∈ Γ, ∀ a, G (γ * a) = G a := gu_mul_left_of_mem hD hw hwm hwp _
  have hfin : ∫⁻ y in D, ‖(fun _ : H => (1 : ℝ)) y • G y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    rw [lintegral_smul_gu_eq_eLpNorm_sq hD hw hwm hwp u]
    exact ENNReal.pow_ne_top (Lp.memLp u).eLpNorm_ne_top
  have hint := to_int hD h hw hwm hwp hG hp hfin
  have hGu : ∀ᵐ z ∂μ.restrict D, G z = u z := by
    filter_upwards [smul_gu_ae_eq hD hw hwm hwp (u : H → EuclideanSpace ℂ (Fin r))] with z hz
    simpa using hz
  filter_upwards [hB u, hint] with y h1 h2 p
  have c1 : Integrable (fun x => ∑ q, f x p q * G (y * x) q) μ := by
    have := (EuclideanSpace.proj p : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).integrable_comp h2
    refine this.congr (.of_forall fun x => ?_)
    show A x (G (y * x)) p = _
    exact hA _ _ _
  set φ : H → ℂ := fun z => ∑ q, f (y⁻¹ * z) p q * G z q with hφd
  have hφ : Integrable φ μ := by
    have := c1.comp_mul_left y⁻¹
    refine this.congr (.of_forall fun z => ?_)
    simp [hφd]
  have e1 : (B u : H → EuclideanSpace ℂ (Fin r)) y p = ∫ z, φ z ∂μ := by
    rw [h1, one_smul, ← integral_mul_left_eq_self φ y]
    have e2 := (EuclideanSpace.proj p : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).integral_comp_comm h2
    show (∫ x, A x (G (y * x)) ∂μ) p = _
    refine Eq.trans e2.symm (integral_congr_ae (.of_forall fun x => ?_))
    show A x (G (y * x)) p = _
    rw [hA]
    simp [hφd]
  rw [e1, unfold hD hφ]
  refine integral_congr_ae ?_
  filter_upwards [hGu] with z hz
  have e3 : ∀ γ : Γ, φ (γ * z) = ∑ q, f (y⁻¹ * γ * z) p q * (u : H → EuclideanSpace ℂ (Fin r)) z q := by
    intro γ
    simp only [hφd, hp γ γ.2, hz, mul_assoc]
  simp only [e3]
  rw [Summable.tsum_finsetSum fun q _ => (summable_kernel_entry hΓ hU hSU hf0 y z p q).mul_right _]
  exact Finset.sum_congr rfl fun q _ => tsum_mul_right
end WeightedCountingBound
end TwistedTraceFormula
end
end
