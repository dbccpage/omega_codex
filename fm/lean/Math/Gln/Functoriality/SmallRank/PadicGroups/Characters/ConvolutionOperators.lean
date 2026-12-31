import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.CanonicalAverage
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.PositiveForms
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.DensityAndComplements
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
section
open scoped Topology ENNReal ComplexConjugate Classical InnerProductSpace Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {ρ : Rp G} {f f' : G → ℂ} {K : Subgroup G}
theorem intg (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (l : ρ.Y →ₗ[ℂ] ℂ) (y) : Integrable (fun g => f g * l (ρ.π g y)) μ :=
  (hf.1.continuous.mul ((orb_lc hs y).comp l).continuous).integrable_of_hasCompactSupport hf.2.mul_right
theorem IsLocallyConstantCompactSupport.int (hf : IsLocallyConstantCompactSupport₂ f) : Integrable f μ := hf.1.continuous.integrable_of_hasCompactSupport hf.2
theorem ex_vec (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (y : ρ.Y) :
    ∃ z, ∀ l : ρ.Y →ₗ[ℂ] ℂ, l z = ∫ g, f g * l (ρ.π g y) ∂μ := by
  obtain ⟨s, r, c, -, e⟩ := SymplecticTransfer.GeometricLemmaDoubleCoset.quad _ (hf.1.prodMk (orb_lc hs y)) μ _ hf.2
  refine ⟨∑ m ∈ s, c m • f (r m) • ρ.π (r m) y, fun l => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
  simpa [map_sum] using (e fun m => m.1 * l m.2).symm
theorem isOp (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) : IsOp μ ρ f (opR μ ρ f) := by
  choose z hz using ex_vec (μ := μ) hs hf
  refine Classical.epsilon_spec (p := IsOp μ ρ f) ⟨⟨⟨z, fun a b => dual_ext fun l => ?_⟩, fun c a => dual_ext fun l => ?_⟩, fun l y => hz y l⟩
  · simp only [map_add, hz, mul_add]; exact integral_add (intg hs hf l a) (intg hs hf l b)
  · simp only [map_smul, hz, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, integral_const_mul]
theorem uniq (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) {A} (h : IsOp μ ρ f A) : A = opR μ ρ f :=
  LinearMap.ext fun y => dual_ext fun l => (h l y).trans (isOp hs hf l y).symm
theorem IsLocallyConstantCompactSupport.lin (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') (c : ℂ) : IsLocallyConstantCompactSupport₂ (c • f + f') :=
  ⟨(hf.1.comp (c * ·)).add hf'.1, hf.2.smul_left (f := fun _ => c) |>.add hf'.2⟩
theorem IsLocallyConstantCompactSupport.left (hf : IsLocallyConstantCompactSupport₂ f) (g : G) : IsLocallyConstantCompactSupport₂ fun x => f (g⁻¹ * x) :=
  ⟨hf.1.comp_continuous (by fun_prop), hf.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩
theorem IsLocallyConstantCompactSupport.right (hf : IsLocallyConstantCompactSupport₂ f) (g : G) : IsLocallyConstantCompactSupport₂ fun x => f (x * g⁻¹) :=
  ⟨hf.1.comp_continuous (by fun_prop), hf.2.comp_homeomorph (Homeomorph.mulRight g⁻¹)⟩
theorem isLocallyConstantCompactSupport_zero : IsLocallyConstantCompactSupport₂ (0 : G → ℂ) := ⟨IsLocallyConstant.const _, HasCompactSupport.zero⟩
theorem op_zero (hs : SymplecticTransfer.Smooth ρ.π) : opR μ ρ 0 = 0 := (uniq hs isLocallyConstantCompactSupport_zero fun l y => by simp).symm
theorem op_lin (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') (c : ℂ) :
    opR μ ρ (c • f + f') = c • opR μ ρ f + opR μ ρ f' := (uniq hs (IsLocallyConstantCompactSupport.lin hf hf' c) fun l y => by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, isOp hs hf l y, isOp hs hf' l y,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [integral_add ((intg hs hf l y).const_mul c) (intg hs hf' l y), integral_const_mul]).symm
theorem op_left (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (g : G) :
    opR μ ρ (fun x => f (g⁻¹ * x)) = ρ.π g * opR μ ρ f := (uniq hs (IsLocallyConstantCompactSupport.left hf g) fun l y => by
  refine (isOp hs hf (l ∘ₗ ρ.π g) y).trans ?_
  rw [← integral_mul_left_eq_self (fun x => f (g⁻¹ * x) * l (ρ.π x y)) g]
  simp).symm
theorem op_right (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (g : G) :
    opR μ ρ (fun x => f (x * g⁻¹)) = opR μ ρ f * ρ.π g := (uniq hs (IsLocallyConstantCompactSupport.right hf g) fun l y => by
  refine (isOp hs hf l (ρ.π g y)).trans ?_
  rw [← integral_mul_right_eq_self (fun x => f (x * g⁻¹) * l (ρ.π x y)) g]
  simp).symm
theorem ex_bi (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hf : IsLocallyConstantCompactSupport₂ f) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ BiInv K f := by
  have o : ∀ a : G × G → G, Continuous a → IsOpen {p : G × G | f (a p) = f p.2} := fun a ha =>
    ((hf.1.comp_continuous ha).prodMk (hf.1.comp_continuous continuous_snd)) {q | q.1 = q.2}
  have : ∀ᶠ u in 𝓝 (1 : G), ∀ x ∈ tsupport f, f (u * x) = f x ∧ f (x * u) = f x :=
    hf.2.isCompact.eventually_forall_of_forall_eventually fun x _ =>
      ((o (fun p => p.1 * p.2) (by fun_prop)).inter (o (fun p => p.2 * p.1) (by fun_prop))).mem_nhds (by simp)
  obtain ⟨K, h1, h2, h3⟩ := lg _ this
  refine ⟨K, h1, h2, fun k hk x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact h3 hk x hx
  have z := @image_eq_zero_of_notMem_tsupport _ _ _ _ f
  constructor
  · by_cases h : k * x ∈ tsupport f
    · simpa using (h3 (K.inv_mem hk) _ h).1.symm
    · rw [z h, z hx]
  · by_cases h : x * k ∈ tsupport f
    · simpa using (h3 (K.inv_mem hk) _ h).2.symm
    · rw [z h, z hx]
theorem lc_of_right (ho : IsOpen (K : Set G)) (h : ∀ k ∈ K, ∀ x, f (x * k) = f x) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun g : G => x⁻¹ * g := by fun_prop
  have : ∀ᶠ g in 𝓝 x, x⁻¹ * g ∈ K := hc.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simp))
  filter_upwards [this] with g hg
  simpa using h _ hg x
theorem IsLocallyConstantCompactSupport.cv (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') : IsLocallyConstantCompactSupport₂ fun g => ∫ y, f y * f' (y⁻¹ * g) ∂μ := by
  obtain ⟨K, h1, -, h3⟩ := ex_bi lg hf'
  refine ⟨lc_of_right h1 fun k hk x => by simp only [← mul_assoc, (h3 k hk _).2],
    HasCompactSupport.intro (hf.2.isCompact.mul hf'.2.isCompact) fun x hx => ?_⟩
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_contra h
  exact hx ⟨y, subset_tsupport _ (left_ne_zero_of_mul h), _, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩
theorem convolutionOperator_convolution (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') :
    opR μ ρ (fun g => ∫ y, f y * f' (y⁻¹ * g) ∂μ) = opR μ ρ f * opR μ ρ f' := (uniq hs (IsLocallyConstantCompactSupport.cv lg hf hf') fun l y => by
  refine (isOp hs hf l _).trans ?_
  have e : ∀ g, l (ρ.π g (opR μ ρ f' y)) = ∫ x, f' (g⁻¹ * x) * l (ρ.π x y) ∂μ := fun g => by
    rw [← isOp hs (IsLocallyConstantCompactSupport.left hf' g) l y, op_left hs hf']; rfl
  simp only [e, ← integral_const_mul, ← integral_mul_const, ← mul_assoc]
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport ?_ ?_)
  · have := hf.1.continuous
    have := hf'.1.continuous
    have := ((orb_lc hs y).comp l).continuous
    exact Continuous.mul (by fun_prop) (this.comp continuous_snd)
  · refine HasCompactSupport.intro (hf.2.isCompact.prod (hf.2.isCompact.mul hf'.2.isCompact)) fun p hp => ?_
    by_contra h
    have h := left_ne_zero_of_mul h
    have a := subset_tsupport _ (left_ne_zero_of_mul h)
    exact hp ⟨a, _, a, _, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩).symm
theorem doubleCosetFun_one_eq_indicator (x : G) : doubleCosetIndicator₄ K 1 x = (K : Set G).indicator 1 x := by
  have : (∃ a ∈ K, ∃ b ∈ K, x = a * 1 * b) ↔ x ∈ K :=
    ⟨by rintro ⟨a, ha, b, hb, rfl⟩; simpa using K.mul_mem ha hb, fun h => ⟨x, h, 1, K.one_mem, by simp⟩⟩
  simp only [doubleCosetIndicator₄, this, Set.indicator_apply]; rfl
theorem subgroupIndicator_biInvariant : BiInv K (doubleCosetIndicator₄ K 1) := fun k hk x => by
  simp only [doubleCosetFun_one_eq_indicator, Set.indicator_apply, SetLike.mem_coe, K.mul_mem_cancel_left hk, K.mul_mem_cancel_right hk]
  exact ⟨rfl, rfl⟩
theorem doubleCoset_locConstCompact (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ K 1) :=
  ⟨lc_of_right ho fun k hk x => (subgroupIndicator_biInvariant k hk x).2, HasCompactSupport.intro hc fun x hx => by
    rw [doubleCosetFun_one_eq_indicator, Set.indicator_of_notMem hx]⟩
theorem op_fix (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (h : BiInv K f) {k} (hk : k ∈ K) (y) :
    ρ.π k (opR μ ρ f y) = opR μ ρ f y ∧ opR μ ρ f (ρ.π k y) = opR μ ρ f y := by
  have a := op_left (μ := μ) hs hf k
  have b := op_right (μ := μ) hs hf k
  simp only [(h _ (K.inv_mem hk) _).1, (h _ (K.inv_mem hk) _).2] at a b
  exact ⟨(LinearMap.congr_fun a y).symm, (LinearMap.congr_fun b y).symm⟩
theorem dual_opR_dcf_eq_measureReal_mul (hs : SymplecticTransfer.Smooth ρ.π) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (l : ρ.Y →ₗ[ℂ] ℂ) {y}
    (h : ∀ k ∈ K, l (ρ.π k y) = l y) : l (opR μ ρ (doubleCosetIndicator₄ K 1) y) = μ.real K * l y := by
  rw [isOp hs (doubleCoset_locConstCompact ho hc) l y, ← Complex.real_smul, ← integral_indicator_const _ ho.measurableSet]
  congr 1; ext g
  by_cases hg : g ∈ K <;> simp [doubleCosetFun_one_eq_indicator, hg, h]
theorem vol_ne (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) : (μ.real K : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨(ho.measure_pos μ ⟨1, K.one_mem⟩).ne', hc.measure_lt_top.ne⟩)
theorem opR_dcf_eq_smul_of_fixed (hs : SymplecticTransfer.Smooth ρ.π) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {y}
    (h : ∀ k ∈ K, ρ.π k y = y) : opR μ ρ (doubleCosetIndicator₄ K 1) y = (μ.real K : ℂ) • y := dual_ext fun l => by
  rw [dual_opR_dcf_eq_measureReal_mul hs ho hc l fun k hk => by rw [h k hk], map_smul, smul_eq_mul]
end SimpleTraceFormula.SmoothConvolutionOperator
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical InnerProductSpace Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {ρ : Rp G} {f f' : G → ℂ} {K : Subgroup G}
section lin
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem finiteRankTrace_eq_trace_restrict₂ (A : Module.End ℂ V) (U : Submodule ℂ V) [FiniteDimensional ℂ U] (h : ∀ x, A x ∈ U) :
    finiteRankTrace₃ A = LinearMap.trace ℂ U (A.restrict fun x _ => h x) := by
  have le : LinearMap.range A ≤ U := by rintro _ ⟨x, rfl⟩; exact h x
  have := Submodule.finiteDimensional_of_le le
  exact LinearMap.trace_comp_comm' (Submodule.inclusion le) (A.rangeRestrict ∘ₗ U.subtype)
theorem finiteRankTrace_comp [FiniteDimensional ℂ W] (a : W →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) :
    finiteRankTrace₃ (a ∘ₗ b) = LinearMap.trace ℂ W (b ∘ₗ a) := by
  rw [finiteRankTrace_eq_trace_restrict₂ (a ∘ₗ b) (LinearMap.range a) fun x => ⟨_, rfl⟩]
  exact LinearMap.trace_comp_comm' (b ∘ₗ (LinearMap.range a).subtype) a.rangeRestrict
theorem finiteRankTrace_conj (e : V ≃ₗ[ℂ] W) {A : Module.End ℂ V} {B : Module.End ℂ W} (h : ∀ x, e (A x) = B (e x)) :
    finiteRankTrace₃ A = finiteRankTrace₃ B := by
  have : (LinearMap.range A).map (e : V →ₗ[ℂ] W) = LinearMap.range B := by
    ext w
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (h x).symm⟩
    · rintro ⟨w, rfl⟩; exact ⟨_, ⟨e.symm w, rfl⟩, by simp [h]⟩
  rw [finiteRankTrace₃, finiteRankTrace₃, ← LinearMap.trace_conj' _ (e.ofSubmodules _ _ this)]
  congr 1
  ext w
  obtain ⟨w, rfl⟩ := (e.ofSubmodules _ _ this).surjective w
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact h w
theorem finiteRankTrace_smul_add {A B : Module.End ℂ V} [FiniteDimensional ℂ (LinearMap.range A)]
    [FiniteDimensional ℂ (LinearMap.range B)] (c : ℂ) : finiteRankTrace₃ (c • A + B) = c * finiteRankTrace₃ A + finiteRankTrace₃ B := by
  let U := LinearMap.range A ⊔ LinearMap.range B
  have a : ∀ x, A x ∈ U := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have b : ∀ x, B x ∈ U := fun x => Submodule.mem_sup_right ⟨x, rfl⟩
  rw [finiteRankTrace_eq_trace_restrict₂ A U a, finiteRankTrace_eq_trace_restrict₂ B U b, finiteRankTrace_eq_trace_restrict₂ (c • A + B) U fun x => U.add_mem (U.smul_mem c (a x)) (b x),
    ← smul_eq_mul, ← map_smul, ← map_add]
  rfl
theorem finiteRankTrace_zero : finiteRankTrace₃ (0 : Module.End ℂ V) = 0 := by
  rw [finiteRankTrace_eq_trace_restrict₂ 0 ⊥ fun _ => Submodule.zero_mem _, Subsingleton.elim (LinearMap.restrict _ _) 0, map_zero]
end lin
theorem smooth_iso {ρ' : Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : SymplecticTransfer.Smooth ρ'.π := fun y => by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, rfl⟩ := e.surjective y
  simpa only [← he, e.injective.eq_iff] using hs y
theorem op_map {ρ' : Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (hs' : SymplecticTransfer.Smooth ρ'.π) (hf : IsLocallyConstantCompactSupport₂ f) (e : ρ.Y →ₗ[ℂ] ρ'.Y)
    (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) (y) : e (opR μ ρ f y) = opR μ ρ' f (e y) := dual_ext fun l => by
  rw [isOp hs' hf l]
  simpa only [LinearMap.comp_apply, he] using isOp (μ := μ) hs hf (l ∘ₗ e) y
theorem tr_iso {ρ' : Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (hf : IsLocallyConstantCompactSupport₂ f) : trR μ ρ f = trR μ ρ' f :=
  let ⟨e, he⟩ := h
  finiteRankTrace_conj e (op_map hs (smooth_iso hs h) hf e.toLinearMap he)
theorem op_mem (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (h : BiInv K f) (y) : opR μ ρ f y ∈ SymplecticTransfer.LB.fx ρ.π K :=
  fun _ hk => (op_fix hs hf h hk y).1
theorem op_fd (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ha : SymplecticTransfer.Admis ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) :
    FiniteDimensional ℂ (LinearMap.range (opR μ ρ f)) := by
  obtain ⟨K, h1, -, h3⟩ := ex_bi lg hf
  have := SymplecticTransfer.LB.fd_adm ha h1
  exact Submodule.finiteDimensional_of_le (S₂ := SymplecticTransfer.LB.fx ρ.π K) (by rintro _ ⟨y, rfl⟩; exact op_mem ha.1 hf h3 y)
theorem tr_lin (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ha : SymplecticTransfer.Admis ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') (c : ℂ) :
    trR μ ρ (c • f + f') = c * trR μ ρ f + trR μ ρ f' := by
  have := op_fd (μ := μ) lg ha hf
  have := op_fd (μ := μ) lg ha hf'
  rw [trR, op_lin ha.1 hf hf', finiteRankTrace_smul_add]; rfl
theorem trR_dcf_eq_measureReal_mul_finrank (ha : SymplecticTransfer.Admis ρ.π) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) :
    trR μ ρ (doubleCosetIndicator₄ K 1) = μ.real K * Module.finrank ℂ (SymplecticTransfer.LB.fx ρ.π K) := by
  have := SymplecticTransfer.LB.fd_adm ha ho
  rw [trR, finiteRankTrace_eq_trace_restrict₂ _ _ (op_mem ha.1 (doubleCoset_locConstCompact ho hc) subgroupIndicator_biInvariant), ← LinearMap.trace_id, ← smul_eq_mul, ← map_smul]
  congr 1
  ext y
  exact opR_dcf_eq_smul_of_fixed ha.1 ho hc y.2
theorem trace_indicator_eq_finrank_invariants (ha : SymplecticTransfer.Admis ρ.π) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) :
    trR μ ρ (doubleCosetIndicator₄ K 1) = μ.real K * Module.finrank ℂ (Representation.invariants (ρ.π.comp K.subtype)) := by
  have : Representation.invariants (ρ.π.comp K.subtype) = SymplecticTransfer.LB.fx ρ.π K :=
    Submodule.ext fun y => ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩
  rw [this, trR_dcf_eq_measureReal_mul_finrank ha ho hc]
end SimpleTraceFormula.SmoothConvolutionOperator
namespace SimpleTraceFormula
open SmoothConvolutionOperator
theorem operatorDatum : SmoothOperatorCalculus := fun _ _ _ _ _ _ _ lg => ⟨fun _ => ex_bi lg, fun _ hs => ⟨fun _ => isOp hs,
  fun _ _ hf => uniq hs hf, fun _ _ c hf hf' => ⟨op_lin hs hf hf' c, IsLocallyConstantCompactSupport.cv lg hf hf', convolutionOperator_convolution lg hs hf hf'⟩,
  fun _ g hf => ⟨op_left hs hf g, op_right hs hf g⟩, fun _ h _ => tr_iso hs h,
  fun ha => ⟨fun _ => op_fd lg ha, fun _ _ c hf hf' => tr_lin lg ha hf hf' c, fun _ => trace_indicator_eq_finrank_invariants ha⟩⟩⟩
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical InnerProductSpace Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {ρ : Rp G} {f f' : G → ℂ} {K : Subgroup G}
section lin
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
theorem tau (τ : Module.End ℂ W →ₗ[ℂ] ℂ) (h : ∀ A B, τ (A * B) = τ (B * A)) :
    ∃ c, ∀ A, τ A = c * LinearMap.trace ℂ W A := by
  rcases subsingleton_or_nontrivial W with _ | _
  · exact ⟨0, fun A => by rw [Subsingleton.elim A 0, map_zero, zero_mul]⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨l, hl⟩ := not_forall.1 ((Module.forall_dual_apply_eq_zero_iff ℂ y).not.2 hy)
  have k : ∀ (m : W →ₗ[ℂ] ℂ) x, τ (m.smulRight x) =
      τ (l.smulRight y) / l y * LinearMap.trace ℂ W (m.smulRight x) := fun m x => by
    have := h (l.smulRight x) (m.smulRight y)
    rw [show l.smulRight x * m.smulRight y = l y • m.smulRight x by ext; simp [smul_smul, mul_comm],
      show m.smulRight y * l.smulRight x = m x • l.smulRight y by ext; simp [smul_smul, mul_comm],
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    rw [LinearMap.trace_smulRight]
    field_simp
    linear_combination this
  refine ⟨τ (l.smulRight y) / l y, fun A => ?_⟩
  let b := Module.finBasis ℂ W
  have : A = ∑ i, (b.coord i).smulRight (A (b i)) := LinearMap.ext fun x => by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp
  rw [this, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => k _ _
theorem abs_fac (N : TraceCalculus) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} {b} (hB : HasTr B b) (P : Module.End ℂ W → (E →L[ℂ] E) → Prop) (tot : ∀ A, ∃ T, P A T)
    (lin : ∀ (c : ℂ) A A' T T', P A T → P A' T' → P (c • A + A') (c • T + T'))
    (mul : ∀ A A' T T', P A T → P A' T' → P (A * A') (T * T')) (cm : ∀ A T, P A T → Commute B T)
    (un : ∀ A T T', P A T → P A T' → B * T = B * T') :
    ∃ c, ∀ A T, P A T → HasTr (B * T) (c * LinearMap.trace ℂ W A) := by
  obtain ⟨n1, n2, n3, -⟩ := N E
  choose T hT using tot
  choose t _ ht using fun A => n3 B (T A) b hB
  have k : ∀ A S, P A S → HasTr (B * S) (t A) := fun A S h => un A _ _ (hT A) h ▸ ht A
  have l : ∀ (c : ℂ) A A', t (c • A + A') = c * t A + t A' := fun c A A' =>
    n1 _ _ _ (k _ _ (lin c _ _ _ _ (hT A) (hT A'))) (by
      rw [mul_add, mul_smul_comm]; exact n2 _ _ _ _ c (ht A) (ht A'))
  have z : t 0 = 0 := by simpa using l 1 0 0
  obtain ⟨c, hc⟩ := tau ⟨⟨t, fun A A' => by simpa using l 1 A A'⟩, fun c A => by simpa [z] using l c A 0⟩ fun A A' => by
    obtain ⟨s, s1, s2⟩ := n3 _ (T A') _ (ht A)
    rw [← mul_assoc, ← (cm _ _ (hT A')).eq, mul_assoc] at s1
    rw [mul_assoc] at s2
    exact (n1 _ _ _ (k _ _ (mul _ _ _ _ (hT A) (hT A'))) s2).trans (n1 _ _ _ s1 (k _ _ (mul _ _ _ _ (hT A') (hT A))))
  exact ⟨c, fun A S h => hc A ▸ k A S h⟩
end lin
theorem intertwiner_convolutionOperator (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (π : LocalHarmonicAnalysis.UnitaryContinuousRep G) (ψ : ρ.Y →ₗ[ℂ] π.E)
    (h : ∀ g y, ψ (ρ.π g y) = π.ρ g (ψ y)) (y) : ψ (opR μ ρ f y) = Op π μ f (ψ y) := ext_inner_left ℂ fun x => by
  have i := IsLocallyConstantCompactSupport.int (μ := μ) hf
  rw [Op, dif_pos i]
  change _ = ⟪x, ∫ g, f g • π.ρ g (ψ y) ∂μ⟫_ℂ
  rw [← integral_inner (π.op_int i _)]
  simpa [h, inner_smul_right] using isOp (μ := μ) hs hf (innerₛₗ ℂ x ∘ₗ ψ) y
theorem iso_of_pair (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) {ρ' : Rp G} (hρ : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π) (hρ' : ρ'.Good) (π : LocalHarmonicAnalysis.UnitaryContinuousRep G)
    (ψ : ρ.Y →ₗ[ℂ] π.E) (ψ' : ρ'.Y →ₗ[ℂ] π.E) (h : ∀ g y, ψ (ρ.π g y) = π.ρ g (ψ y))
    (h' : ∀ g y, ψ' (ρ'.π g y) = π.ρ g (ψ' y)) {y y'} (ne : ⟪ψ' y', ψ y⟫_ℂ ≠ 0) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  have inj : Function.Injective ψ := LocalHarmonicAnalysis.inj_of hρ.2.2 (fun e => ne (by simp [e]))
    (ρ := fun g => (π.L g).toLinearMap) h
  have ex : ∀ y', ∃ z, ∀ y, ⟪ψ z, ψ y⟫_ℂ = ⟪ψ' y', ψ y⟫_ℂ := fun y' => by
    obtain ⟨K, ho, hc, hK⟩ := lg.fix hρ'.1 y'
    have := SymplecticTransfer.LB.fd_adm ha ho
    let U := (SymplecticTransfer.LB.fx ρ.π K).map ψ
    obtain ⟨z, hz, e⟩ := U.starProjection_apply_mem (ψ' y')
    refine ⟨z, fun y => ?_⟩
    obtain ⟨w, hw, e'⟩ := LocalHarmonicAnalysis.exists_fixed_average_mem_invariant hρ.1 hc (W := ⊤) (fun _ _ _ => trivial) (w := y) trivial
    have := e' (innerₛₗ ℂ (ψ' y' - ψ z) ∘ₗ ψ) fun k hk x => by
      change ⟪_, ψ _⟫_ℂ = ⟪_, ψ _⟫_ℂ
      rw [h, ← inv_inv k, ← π.adj, map_sub, ← h, ← h', hK _ (K.inv_mem hk), hz _ (K.inv_mem hk)]
    change ⟪_, ψ _⟫_ℂ = ⟪_, ψ _⟫_ℂ at this
    rw [e, U.starProjection_inner_eq_zero _ _ ⟨w, hw.2, rfl⟩, ← e, inner_sub_left] at this
    exact (sub_eq_zero.1 this.symm).symm
  have un : ∀ z z', (∀ y, ⟪ψ z, ψ y⟫_ℂ = ⟪ψ z', ψ y⟫_ℂ) → z = z' := fun z z' e => by
    rw [← sub_eq_zero, ← map_eq_zero_iff ψ inj, ← inner_self_eq_zero (𝕜 := ℂ)]
    conv_lhs => rw [map_sub, inner_sub_left, ← map_sub, e, sub_self]
  choose T hT using ex
  let S : ρ'.Y →ₗ[ℂ] ρ.Y :=
    { toFun := T
      map_add' := fun a b => un _ _ fun y => by simp only [hT, map_add, inner_add_left]
      map_smul' := fun a b => un _ _ fun y => by simp only [hT, map_smul, inner_smul_left, RingHom.id_apply] }
  obtain ⟨e, he⟩ := LocalHarmonicAnalysis.iso_of_irreducible_of_ne_zero₂ hρ'.2 hρ.2 (φ := S) (fun e => ne (by
    rw [← hT, show T y' = 0 from LinearMap.congr_fun e y']; simp)) fun g x => un _ _ fun y => by
      change ⟪ψ (T _), _⟫_ℂ = ⟪ψ (ρ.π g (T _)), _⟫_ℂ
      rw [hT, h, h', π.adj, π.adj, ← h, hT]
  exact ⟨e.symm, fun g y => e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])⟩
theorem eq_span {V : Type} [AddCommGroup V] [Module ℂ V] (f g : V →ₗ[ℂ] V) (S : Finset V) (h : ∀ x ∈ S, f x = g x) {x}
    (hx : x ∈ Submodule.span ℂ (S : Set V)) : f x = g x := LinearMap.eqOn_span (fun x hx => h x hx) hx
theorem ex_left' (hs : SymplecticTransfer.Smooth ρ.π) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {r}
    (hr : r ∈ Submodule.span ℂ (Set.range ρ.π)) :
    ∃ h, IsLocallyConstantCompactSupport₂ h ∧ (∀ k ∈ K, ∀ x, h (x * k) = h x) ∧ opR μ ρ h = r * opR μ ρ (doubleCosetIndicator₄ K 1) := by
  have d := doubleCoset_locConstCompact ho hc
  induction hr using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    exact ⟨_, IsLocallyConstantCompactSupport.left d g, fun k hk x => by rw [← mul_assoc, (subgroupIndicator_biInvariant k hk _).2], op_left hs d g⟩
  | zero => exact ⟨0, isLocallyConstantCompactSupport_zero, fun _ _ _ => rfl, by rw [op_zero hs, zero_mul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', a1, a3, a2⟩ := ha
    obtain ⟨b', b1, b3, b2⟩ := hb
    exact ⟨_, IsLocallyConstantCompactSupport.lin a1 b1 1, fun k hk x => by simp [a3 k hk, b3 k hk],
      by rw [op_lin hs a1 b1, a2, b2, one_smul, add_mul]⟩
  | smul c a _ ha =>
    obtain ⟨a', a1, a3, a2⟩ := ha
    exact ⟨_, IsLocallyConstantCompactSupport.lin a1 isLocallyConstantCompactSupport_zero c, fun k hk x => by simp [a3 k hk],
      by rw [op_lin hs a1 isLocallyConstantCompactSupport_zero, a2, op_zero hs, add_zero, smul_mul_assoc]⟩
theorem burnside (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hρ : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π) (ho : IsOpen (K : Set G))
    (hc : IsCompact (K : Set G)) (A : Module.End ℂ ρ.Y) :
    ∃ h, IsLocallyConstantCompactSupport₂ h ∧ BiInv K h ∧ opR μ ρ h = opR μ ρ (doubleCosetIndicator₄ K 1) * A * opR μ ρ (doubleCosetIndicator₄ K 1) := by
  have d := doubleCoset_locConstCompact ho hc
  have := SymplecticTransfer.LB.fd_adm ha ho
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional (SymplecticTransfer.LB.fx ρ.π K)).2 inferInstance
  obtain ⟨r, hr, e⟩ := SymplecticTransfer.GenericIrreducibility.dens ρ.π hρ.2.1 hρ.2.2 (LocalHarmonicAnalysis.schur_adm ha hρ.2) A S
  obtain ⟨h, h1, h2, h3⟩ := ex_left' (μ := μ) hρ.1 ho hc hr
  refine ⟨_, IsLocallyConstantCompactSupport.cv (μ := μ) lg d h1, fun k hk x => ⟨?_, by simp only [← mul_assoc, h2 k hk]⟩, ?_⟩
  · beta_reduce
    rw [← integral_mul_left_eq_self _ k]
    simp only [(subgroupIndicator_biInvariant k hk _).1, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · rw [convolutionOperator_convolution lg hρ.1 d h1, h3, mul_assoc]
    congr 1
    ext y
    have m := op_mem (μ := μ) hρ.1 d subgroupIndicator_biInvariant y
    rw [← hS] at m
    have := eq_span A r S e m
    exact this.symm
end SimpleTraceFormula.SmoothConvolutionOperator
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SimpleSupercuspidal
structure NormalisedCharacterType (G : Type) [Group G] [TopologicalSpace G] where
  J : Subgroup G
  χ : G → ℂ
  g : G
  op : IsOpen (J : Set G)
  cpt : IsCompact (J : Set G)
  mul : ∀ a ∈ J, ∀ b ∈ J, χ (a * b) = χ a * χ b
  one : ∀ᶠ a in 𝓝 1, χ a = 1
  nrm : ∀ a, (g⁻¹ * a * g ∈ J ↔ a ∈ J) ∧ (a ∈ J → χ (g⁻¹ * a * g) = χ a)
  inf : ∀ k : ℤ, g ^ k ∈ J → k = 0
  int : ∀ x, (∀ a ∈ J, x * a * x⁻¹ ∈ J → χ (x * a * x⁻¹) = χ a) → ∃ k : ℤ, (g ^ k)⁻¹ * x ∈ J
namespace NormalisedCharacterType
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (t : NormalisedCharacterType G) {a b x h : G} {l : ℂ}
theorem typeCharacter_one : t.χ 1 = 1 := t.one.self_of_nhds
theorem chi_inv (ha : a ∈ t.J) : t.χ a⁻¹ * t.χ a = 1 := by rw [← t.mul _ (inv_mem ha) _ ha, inv_mul_cancel, typeCharacter_one]
def K : Subgroup G where
  carrier := {a | a ∈ t.J ∧ t.χ a = 1}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by rw [t.mul _ ha.1 _ hb.1, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨one_mem _, t.typeCharacter_one⟩
  inv_mem' ha := ⟨inv_mem ha.1, by simpa [ha.2] using t.chi_inv ha.1⟩
theorem K_open : IsOpen (t.K : Set G) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.inter_mem (t.op.mem_nhds (one_mem _)) t.one)
theorem chi_pow (ha : a ∈ t.J) (m : ℕ) : t.χ (a ^ m) = t.χ a ^ m := by
  induction m with
  | zero => simp [typeCharacter_one]
  | succ m ih => rw [pow_succ, t.mul _ (pow_mem ha m) _ ha, ih, pow_succ]
theorem chi_norm (ha : a ∈ t.J) : ‖t.χ a‖ = 1 := by
  have := isCompact_iff_compactSpace.1 t.cpt
  have : CompactSpace t.J := this
  have := (t.K.subgroupOf t.J).quotient_finite_of_isOpen (t.K_open.preimage continuous_subtype_val)
  obtain ⟨m, h0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := t.K.subgroupOf t.J)) ⟨a, ha⟩
  have : t.χ a ^ m = 1 := (t.chi_pow ha m).symm.trans (Subgroup.mem_subgroupOf.1 hm).2
  exact Complex.norm_eq_one_of_pow_eq_one this h0.ne'
theorem conj_mul (ha : a ∈ t.J) : conj (t.χ a) * t.χ a = 1 := by
  rw [Complex.conj_mul', t.chi_norm ha]; simp
theorem conj_inv (ha : a ∈ t.J) : conj (t.χ a⁻¹) = t.χ a := by
  rw [← mul_one (conj _), ← t.chi_inv ha, ← mul_assoc, t.conj_mul (inv_mem ha), one_mul]
theorem zpow_normalizes_subgroup_and_character (k : ℤ) : ∀ a, ((t.g ^ k)⁻¹ * a * t.g ^ k ∈ t.J ↔ a ∈ t.J) ∧
    (a ∈ t.J → t.χ ((t.g ^ k)⁻¹ * a * t.g ^ k) = t.χ a) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ e ih =>
    intro a
    rw [show (t.g ^ (e + 1 : ℤ))⁻¹ * a * t.g ^ (e + 1 : ℤ) = (t.g ^ (e : ℤ))⁻¹ * (t.g⁻¹ * a * t.g) * t.g ^ (e : ℤ) by group]
    exact ⟨(ih _).1.trans (t.nrm a).1, fun ha => ((ih _).2 ((t.nrm a).1.2 ha)).trans ((t.nrm a).2 ha)⟩
  | pred e ih =>
    intro a
    have := t.nrm (t.g * a * t.g⁻¹)
    rw [show t.g⁻¹ * (t.g * a * t.g⁻¹) * t.g = a by group] at this
    rw [show (t.g ^ (-e - 1 : ℤ))⁻¹ * a * t.g ^ (-e - 1 : ℤ) = (t.g ^ (-e : ℤ))⁻¹ * (t.g * a * t.g⁻¹) * t.g ^ (-e : ℤ) by group]
    exact ⟨(ih _).1.trans this.1.symm, fun ha => ((ih _).2 (this.1.1 ha)).trans (this.2 (this.1.1 ha)).symm⟩
def f (k : ℤ) (x : G) : ℂ := if (t.g ^ k)⁻¹ * x ∈ t.J then conj (t.χ ((t.g ^ k)⁻¹ * x)) else 0
theorem f_r (k) (ha : a ∈ t.J) (x) : t.f k (x * a) = t.f k x * conj (t.χ a) := by
  simp only [f, ← mul_assoc, t.J.mul_mem_cancel_right ha]
  split_ifs with h
  · rw [t.mul _ h _ ha, map_mul]
  · simp
theorem f_l (k) (ha : a ∈ t.J) (x) : t.f k (a * x) = conj (t.χ a) * t.f k x := by
  have h1 := (t.zpow_normalizes_subgroup_and_character k a).1.2 ha
  simp only [f]
  rw [show (t.g ^ k)⁻¹ * (a * x) = (t.g ^ k)⁻¹ * a * t.g ^ k * ((t.g ^ k)⁻¹ * x) by group]
  simp only [t.J.mul_mem_cancel_left h1]
  split_ifs with h
  · rw [t.mul _ h1 _ h, map_mul, (t.zpow_normalizes_subgroup_and_character k a).2 ha]
  · simp
theorem f_gl (j k : ℤ) (x) : t.f k ((t.g ^ j)⁻¹ * x) = t.f (j + k) x := by
  simp only [f]; rw [show (t.g ^ k)⁻¹ * ((t.g ^ j)⁻¹ * x) = (t.g ^ (j + k))⁻¹ * x by group]
theorem f_gr (k : ℤ) (x) : t.f 0 (x * (t.g ^ k)⁻¹) = t.f k x := by
  have := t.zpow_normalizes_subgroup_and_character k (x * (t.g ^ k)⁻¹)
  rw [show (t.g ^ k)⁻¹ * (x * (t.g ^ k)⁻¹) * t.g ^ k = (t.g ^ k)⁻¹ * x by group] at this
  simp only [f, zpow_zero, inv_one, one_mul, this.1]
  split_ifs with h
  · rw [this.2 h]
  · rfl
def H : Subgroup G where
  carrier := {x | ∃ k : ℤ, ∃ a ∈ t.J, x = t.g ^ k * a}
  mul_mem' := by
    rintro _ _ ⟨k, a, ha, rfl⟩ ⟨j, b, hb, rfl⟩
    exact ⟨k + j, _, mul_mem ((t.zpow_normalizes_subgroup_and_character j a).1.2 ha) hb, by group⟩
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  inv_mem' := by
    rintro _ ⟨k, a, ha, rfl⟩
    exact ⟨-k, _, (t.zpow_normalizes_subgroup_and_character (-k) _).1.2 (inv_mem ha), by group⟩
def C (l : ℂ) (x : G) : ℂ := if h : x ∈ t.H then l ^ h.choose * t.χ ((t.g ^ h.choose)⁻¹ * x) else 0
theorem C_eq (k : ℤ) (ha : a ∈ t.J) : t.C l (t.g ^ k * a) = l ^ k * t.χ a := by
  have h : t.g ^ k * a ∈ t.H := ⟨k, a, ha, rfl⟩
  have : h.choose = k := by
    obtain ⟨b, hb, e⟩ := h.choose_spec
    generalize h.choose = j at e
    have := t.inf (k - j) (by
      rw [show t.g ^ (k - j) = (t.g ^ j)⁻¹ * (t.g ^ k * a) * a⁻¹ by group, e]; simpa using mul_mem hb (inv_mem ha))
    omega
  rw [C, dif_pos h, this, inv_mul_cancel_left]
theorem C_not (h : x ∉ t.H) : t.C l x = 0 := dif_neg h
theorem C_J (ha : a ∈ t.J) : t.C l a = t.χ a := by simpa using t.C_eq (l := l) 0 ha
theorem C_one : t.C l 1 = 1 := by rw [t.C_J (one_mem _), typeCharacter_one]
theorem C_g : t.C l t.g = l := by simpa [typeCharacter_one] using t.C_eq (l := l) 1 (one_mem _)
theorem J_le : t.J ≤ t.H := fun a ha => ⟨0, a, ha, by simp⟩
theorem g_mem : t.g ∈ t.H := ⟨1, 1, one_mem _, by simp⟩
theorem C_mul (hl : l ≠ 0) (ha : a ∈ t.H) (hb : b ∈ t.H) : t.C l (a * b) = t.C l a * t.C l b := by
  obtain ⟨k, a, ha, rfl⟩ := ha
  obtain ⟨j, b, hb, rfl⟩ := hb
  have h1 := (t.zpow_normalizes_subgroup_and_character j a).1.2 ha
  rw [show t.g ^ k * a * (t.g ^ j * b) = t.g ^ (k + j) * ((t.g ^ j)⁻¹ * a * t.g ^ j * b) by group,
    t.C_eq _ (mul_mem h1 hb), t.C_eq _ ha, t.C_eq _ hb, t.mul _ h1 _ hb, (t.zpow_normalizes_subgroup_and_character j a).2 ha, zpow_add₀ hl]
  ring
theorem C_l (hl : l ≠ 0) (hh : h ∈ t.H) (x) : t.C l (h * x) = t.C l h * t.C l x := by
  by_cases e : x ∈ t.H
  · exact t.C_mul hl hh e
  · rw [t.C_not e, t.C_not (by rwa [t.H.mul_mem_cancel_left hh]), mul_zero]
theorem C_r (hl : l ≠ 0) (hh : h ∈ t.H) (x) : t.C l (x * h) = t.C l h * t.C l x := by
  by_cases e : x ∈ t.H
  · rw [t.C_mul hl e hh, mul_comm]
  · rw [t.C_not e, t.C_not (by rwa [t.H.mul_mem_cancel_right hh]), mul_zero]
theorem C_norm (hl : ‖l‖ = 1) (hh : h ∈ t.H) : conj (t.C l h) * t.C l h = 1 := by
  obtain ⟨k, a, ha, rfl⟩ := hh
  rw [Complex.conj_mul', t.C_eq _ ha, norm_mul, norm_zpow, hl, t.chi_norm ha]; simp
def W (l : ℂ) : Submodule ℂ (G → ℂ) := Submodule.span ℂ (Set.range fun x => SymplecticTransfer.rt x (t.C l))
theorem W_inv (l) : SymplecticTransfer.IsRightInvariantSpace (t.W l) := SymplecticTransfer.isRightInvariantSpace_span (by
  rintro h _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨h * x, funext fun y => congrArg (t.C l) (mul_assoc y h x).symm⟩)
@[reducible] def R (l : ℂ) : Rp G := ⟨t.W l, (t.W_inv l).rep⟩
theorem smooth_of_param_ne_zero (hl : l ≠ 0) : SymplecticTransfer.Smooth (t.R l).π := fun ξ => by
  have : SymplecticTransfer.FSmooth ξ.1 := SymplecticTransfer.smooth_of_mem_span (by
    rintro _ ⟨x, rfl⟩
    refine SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨t.K.comap (MulAut.conj x⁻¹).toMonoidHom, t.K_open.preimage (by
      change Continuous fun y => x⁻¹ * y * x⁻¹⁻¹; fun_prop), fun j hj => funext fun y => ?_⟩
    have hj : x⁻¹ * j * x⁻¹⁻¹ ∈ t.K := hj
    change t.C l (y * j * x) = t.C l (y * x)
    rw [show y * j * x = y * x * (x⁻¹ * j * x⁻¹⁻¹) by group, t.C_r hl (t.J_le hj.1), t.C_J hj.1, hj.2, one_mul]) ξ.2
  unfold SymplecticTransfer.FSmooth at this
  convert this using 1
  ext h; exact Subtype.ext_iff
theorem W_l (hl : l ≠ 0) (hh : h ∈ t.H) {φ} (hφ : φ ∈ t.W l) (x) : φ (h * x) = t.C l h * φ x := by
  induction hφ using Submodule.span_induction with
  | mem _ e => obtain ⟨y, rfl⟩ := e; simp only [SymplecticTransfer.rt, mul_assoc, t.C_l hl hh]
  | zero => simp
  | add _ _ _ _ a b => simp [a, b, mul_add]
  | smul c _ _ a => simp [a, mul_left_comm]
theorem W_fin {φ} (hφ : φ ∈ t.W l) : (Function.support fun q : G ⧸ t.H => φ q.out⁻¹).Finite := by
  induction hφ using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨y, rfl⟩ := e
    refine (Set.finite_singleton (y : G ⧸ t.H)).subset fun q hq => ?_
    rw [← q.out_eq']
    exact QuotientGroup.eq.2 (by by_contra c; exact hq (t.C_not c))
  | zero => simp
  | add _ _ _ _ a b => exact (a.union b).subset (Function.support_add _ _)
  | smul c _ _ a => exact a.subset fun q hq e => hq (by simp [e])
theorem R_unit (hl : ‖l‖ = 1) : LocalHarmonicAnalysis.IsUnitarizableSmooth (t.R l).π := by
  have l0 : l ≠ 0 := norm_pos_iff.1 (hl ▸ one_pos)
  have sm : ∀ φ φ' : t.W l, Summable fun q : G ⧸ t.H => conj (φ.1 q.out⁻¹) * φ'.1 q.out⁻¹ := fun φ φ' =>
    summable_of_hasFiniteSupport ((t.W_fin φ'.2).subset fun q hq e => hq (by simp [e]))
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun φ φ' : t.W l => ∑' q : G ⧸ t.H, conj (φ.1 q.out⁻¹) * φ'.1 q.out⁻¹)
    (fun a b c => ?_) (fun a b c => ?_) (fun a b c => ?_) (fun a b c => ?_), fun φ h0 => ?_, fun a b => ?_,
    fun g φ φ' => ?_⟩
  · rw [← (sm a c).tsum_add (sm b c)]; simp [add_mul]
  · simp [← tsum_mul_left, mul_assoc]
  · rw [← (sm a b).tsum_add (sm a c)]; simp [mul_add]
  · simp [← tsum_mul_left, mul_left_comm]
  · change 0 < (∑' q : G ⧸ t.H, conj (φ.1 q.out⁻¹) * φ.1 q.out⁻¹).re
    obtain ⟨x, hx⟩ : ∃ x, φ.1 x ≠ 0 := Function.ne_iff.1 fun e => h0 (Subtype.ext e)
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul t.H x⁻¹
    rw [Complex.re_tsum (sm φ φ)]
    refine (Complex.reCLM.summable (sm φ φ)).tsum_pos (fun q => ?_) (x⁻¹ : G) ?_
    · simp only [Complex.conj_mul', Complex.reCLM_apply]; norm_cast; positivity
    · have : φ.1 (x⁻¹ * h)⁻¹ ≠ 0 := fun c => hx (by
        rw [show x = h * (x⁻¹ * h)⁻¹ by group, t.W_l l0 h.2 φ.2, c, mul_zero])
      simp only [Complex.conj_mul', Complex.reCLM_apply, e]; norm_cast; positivity
  · change (∑' q : G ⧸ t.H, _) = conj (∑' q : G ⧸ t.H, _)
    rw [Complex.conj_tsum]; simp [mul_comm]
  · change ∑' q : G ⧸ t.H, conj (φ.1 (q.out⁻¹ * g)) * φ'.1 (q.out⁻¹ * g) =
      ∑' q : G ⧸ t.H, conj (φ.1 q.out⁻¹) * φ'.1 q.out⁻¹
    rw [← (MulAction.toPerm g⁻¹).tsum_eq fun q : G ⧸ t.H => conj (φ.1 q.out⁻¹) * φ'.1 q.out⁻¹]
    refine tsum_congr fun q => ?_
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul t.H (g⁻¹ * q.out)
    have : (MulAction.toPerm g⁻¹ q).out⁻¹ = (h : G)⁻¹ * (q.out⁻¹ * g) := by
      rw [show MulAction.toPerm g⁻¹ q = ((g⁻¹ * q.out : G) : G ⧸ t.H) from (MulAction.Quotient.mk_smul_out _ _ _).symm, e]
      group
    rw [this, t.W_l l0 (inv_mem h.2) φ.2, t.W_l l0 (inv_mem h.2) φ'.2, map_mul, mul_mul_mul_comm,
      t.C_norm hl (inv_mem h.2), one_mul]
end NormalisedCharacterType
end SimpleTraceFormula.SimpleSupercuspidal
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SimpleSupercuspidal.NormalisedCharacterType
open SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext)
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
  (t : NormalisedCharacterType G) {ρ : Rp G} {a x : G} {l : ℂ} {y : ρ.Y}
theorem f_k (k : ℤ) : t.f k = fun x => t.f 0 ((t.g ^ k)⁻¹ * x) := funext fun x => by rw [t.f_gl, add_zero]
theorem locConstCompact_typeFunction_zero : IsLocallyConstantCompactSupport₂ (t.f 0) :=
  ⟨lc_of_right t.K_open fun a ha x => by rw [t.f_r 0 ha.1, ha.2]; simp,
    HasCompactSupport.intro t.cpt fun x hx => if_neg (by simpa using hx)⟩
theorem testFunction_locallyConstant_compactSupport (k : ℤ) : IsLocallyConstantCompactSupport₂ (t.f k) := by rw [t.f_k]; exact IsLocallyConstantCompactSupport.left t.locConstCompact_typeFunction_zero _
theorem integral_graded_convolution (k k' : ℤ) (x) : ∫ y, t.f k y * t.f k' (y⁻¹ * x) ∂μ = μ.real t.J * t.f (k + k') x := by
  rw [← integral_mul_left_eq_self _ (t.g ^ k), ← Complex.real_smul, ← integral_indicator_const _ t.op.measurableSet]
  congr 1; ext y
  by_cases h : y ∈ t.J
  · rw [Set.indicator_of_mem h, mul_inv_rev, mul_assoc y⁻¹, t.f_l _ (inv_mem h), t.conj_inv h, t.f_gl, ← mul_assoc]
    simp [f, h, t.conj_mul h]
  · simp [f, h]
variable (ρ) in
abbrev P : Module.End ℂ ρ.Y := opR μ ρ (t.f 0)
def Eig (ρ : Rp G) (y : ρ.Y) : Prop := ∀ a ∈ t.J, ρ.π a y = t.χ a • y
def In (ρ : Rp G) (l : ℂ) (y : ρ.Y) : Prop := y ≠ 0 ∧ t.Eig ρ y ∧ ρ.π t.g y = l • y
section sm
variable (hs : SymplecticTransfer.Smooth ρ.π)
include hs
theorem op_k (k : ℤ) : opR μ ρ (t.f k) = ρ.π (t.g ^ k) * t.P μ ρ := by rw [t.f_k, op_left hs t.locConstCompact_typeFunction_zero]
theorem op_k' (k : ℤ) : opR μ ρ (t.f k) = t.P μ ρ * ρ.π (t.g ^ k) := by
  rw [← op_right hs t.locConstCompact_typeFunction_zero]; congr 1; ext x; rw [t.f_gr]
theorem P_l (ha : a ∈ t.J) (w) : ρ.π a (t.P μ ρ w) = t.χ a • t.P μ ρ w := by
  have := op_lin (μ := μ) hs t.locConstCompact_typeFunction_zero isLocallyConstantCompactSupport_zero (t.χ a)
  rw [show t.χ a • t.f 0 + 0 = fun x => t.f 0 (a⁻¹ * x) from funext fun x => by
    simp [t.f_l _ (inv_mem ha), t.conj_inv ha], op_left hs t.locConstCompact_typeFunction_zero, op_zero hs, add_zero] at this
  exact LinearMap.congr_fun this w
theorem P_r (ha : a ∈ t.J) (w) : t.P μ ρ (ρ.π a w) = t.χ a • t.P μ ρ w := by
  have := op_lin (μ := μ) hs t.locConstCompact_typeFunction_zero isLocallyConstantCompactSupport_zero (t.χ a)
  rw [show t.χ a • t.f 0 + 0 = fun x => t.f 0 (x * a⁻¹) from funext fun x => by
    simp [t.f_r _ (inv_mem ha), t.conj_inv ha, mul_comm], op_right hs t.locConstCompact_typeFunction_zero, op_zero hs, add_zero] at this
  exact LinearMap.congr_fun this w
theorem P_g (k : ℤ) (w) : t.P μ ρ (ρ.π (t.g ^ k) w) = ρ.π (t.g ^ k) (t.P μ ρ w) :=
  LinearMap.congr_fun ((t.op_k' μ hs k).symm.trans (t.op_k μ hs k)) w
theorem P_fix (h : t.Eig ρ y) : t.P μ ρ y = (μ.real t.J : ℂ) • y := dual_ext fun φ => by
  rw [isOp hs t.locConstCompact_typeFunction_zero φ y, map_smul, smul_eq_mul, ← Complex.real_smul, ← integral_indicator_const _ t.op.measurableSet]
  congr 1; ext x
  by_cases e : x ∈ t.J
  · simp [f, e, h x e, ← mul_assoc, t.conj_mul e]
  · simp [f, e]
theorem P_inv {W : Submodule ℂ ρ.Y} (hW : ∀ h, ∀ ξ ∈ W, ρ.π h ξ ∈ W) {w} (hw : w ∈ W) : t.P μ ρ w ∈ W := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine dual_ext fun φ => (isOp hs t.locConstCompact_typeFunction_zero (φ ∘ₗ W.mkQ) w).trans ?_
  simp [fun g => (Submodule.Quotient.mk_eq_zero W).2 (hW g w hw)]
end sm
theorem In.ne (h : t.In ρ l y) : l ≠ 0 := fun e => h.1 (by
  have := congrArg (ρ.π t.g⁻¹) h.2.2
  simpa [e] using this)
theorem In.zpow (h : t.In ρ l y) (k : ℤ) : ρ.π (t.g ^ k) y = l ^ k • y := by
  have l0 := h.ne
  induction k using Int.induction_on with
  | zero => simp
  | succ e ih => rw [zpow_add_one, map_mul, Module.End.mul_apply, h.2.2, map_smul, ih, smul_smul, zpow_add_one₀ l0, mul_comm]
  | pred e ih =>
    have : ρ.π t.g⁻¹ y = l⁻¹ • y := by
      rw [eq_inv_smul_iff₀ l0, ← map_smul, ← h.2.2]; simp
    rw [zpow_sub_one, map_mul, Module.End.mul_apply, this, map_smul, ih, smul_smul, zpow_sub_one₀ l0, mul_comm]
theorem In.key (hs : SymplecticTransfer.Smooth ρ.π) (h : t.In ρ l y) (x) : t.P μ ρ (ρ.π x y) = (μ.real t.J * t.C l x) • y := by
  by_cases e : x ∈ t.H
  · obtain ⟨k, a, ha, rfl⟩ := e
    rw [map_mul, Module.End.mul_apply, t.P_g μ hs, h.2.1 a ha, map_smul, t.P_fix μ hs h.2.1, map_smul, map_smul,
      h.zpow, t.C_eq _ ha, smul_smul, smul_smul]
    congr 1; ring
  rw [t.C_not e, mul_zero, zero_smul]
  by_contra c
  obtain ⟨k, hk⟩ := t.int x fun a ha ha' => by
    have := t.P_r μ hs ha' (ρ.π x y)
    rw [← Module.End.mul_apply (ρ.π _), ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply, h.2.1 a ha,
      map_smul, map_smul] at this
    exact (smul_left_injective ℂ c this).symm
  exact e ⟨k, _, hk, by group⟩
omit [TopologicalSpace G] [MeasurableSpace G] [LG G] in
theorem span_top (hi : SymplecticTransfer.Irred ρ.π) (h : y ≠ 0) : Submodule.span ℂ (Set.range fun x => ρ.π x y) = ⊤ := by
  refine (hi.2 _ fun g w hw => Submodule.span_le (p := Submodule.comap (ρ.π g) _).2 ?_ hw).resolve_left fun e => h ?_
  · rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨g * x, by simp⟩
  · exact Submodule.span_eq_bot.1 e _ ⟨1, by simp⟩
theorem In.lam (hg : ρ.Good) (h : t.In ρ l y) : ∃ φ : ρ.Y →ₗ[ℂ] ℂ,
    (∀ w, t.P μ ρ w = (μ.real t.J * φ w) • y) ∧ ∀ x, φ (ρ.π x y) = t.C l x := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ h.1
  have m0 := vol_ne (μ := μ) t.op t.cpt
  have : ∀ x, (((μ.real t.J : ℂ)⁻¹ • φ) ∘ₗ t.P μ ρ) (ρ.π x y) = t.C l x := fun x => by
    simp [h.key μ _ hg.1, hφ, m0]
  refine ⟨_, fun w => ?_, this⟩
  generalize ((μ.real t.J : ℂ)⁻¹ • φ) ∘ₗ t.P μ ρ = ψ at this
  have hw : w ∈ Submodule.span ℂ (Set.range fun x => ρ.π x y) := span_top hg.2 h.1 ▸ trivial
  induction hw using Submodule.span_induction with
  | mem _ e => obtain ⟨x, rfl⟩ := e; rw [this, h.key μ _ hg.1]
  | zero => simp
  | add _ _ _ _ a b => simp [a, b, mul_add, add_smul]
  | smul c _ _ a => simp [a, smul_smul, mul_left_comm]
include μ in
theorem In.iso (hg : ρ.Good) (h : t.In ρ l y) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (t.R l) := by
  obtain ⟨φ, -, h2⟩ := h.lam μ t hg
  let Φ : ρ.Y →ₗ[ℂ] G → ℂ := LinearMap.pi fun x => φ ∘ₗ ρ.π x
  have e : ∀ g w, Φ (ρ.π g w) = SymplecticTransfer.rt g (Φ w) := fun g w => funext fun x => by simp [Φ, SymplecticTransfer.rt]
  have e1 : Φ y = t.C l := funext h2
  have inj : Function.Injective Φ := LinearMap.ker_eq_bot.1 ((hg.2.2 _ fun g w hw => by
    rw [LinearMap.mem_ker] at hw ⊢; rw [e, hw]; rfl).resolve_right fun c => by
      have : Φ y = 0 := LinearMap.mem_ker.1 (c ▸ trivial)
      simpa [this, t.C_one] using congrFun e1 1)
  have rg : LinearMap.range Φ = t.W l := by
    rw [LinearMap.range_eq_map, ← span_top hg.2 h.1, Submodule.map_span, ← Set.range_comp, W]
    congr 2; ext1 x; rw [Function.comp_apply, e, e1]
  exact ⟨(LinearEquiv.ofInjective Φ inj).trans (LinearEquiv.ofEq _ _ rg), fun g w => Subtype.ext (e g w)⟩
def c0 (l : ℂ) : (t.R l).Y := ⟨t.C l, Submodule.subset_span ⟨1, SymplecticTransfer.rightTranslate_one₃ _⟩⟩
theorem R_in (hl : l ≠ 0) : t.In (t.R l) l (t.c0 l) :=
  ⟨fun e => by simpa [c0, t.C_one] using congrFun (congrArg Subtype.val e) 1,
    fun a ha => Subtype.ext (funext fun x => (t.C_r hl (t.J_le ha) x).trans (by rw [t.C_J ha]; rfl)),
    Subtype.ext (funext fun x => (t.C_r hl t.g_mem x).trans (by rw [t.C_g]; rfl))⟩
include μ in
theorem R_good (hl : l ≠ 0) : (t.R l).Good := by
  have hs := t.smooth_of_param_ne_zero hl
  have hy := t.R_in hl
  have key : ∀ φ (h : φ ∈ t.W l), t.P μ (t.R l) ⟨φ, h⟩ = (μ.real t.J * φ 1) • t.c0 l := fun φ h => by
    induction h using Submodule.span_induction with
    | mem _ e => obtain ⟨x, rfl⟩ := e; exact (hy.key μ t hs x).trans (by simp [SymplecticTransfer.rt])
    | zero => exact (t.P μ (t.R l)).map_zero.trans (by simp)
    | add φ φ' h h' a b =>
      refine ((t.P μ (t.R l)).map_add ⟨φ, h⟩ ⟨φ', h'⟩).trans ?_
      rw [a, b, Pi.add_apply, mul_add, add_smul]
    | smul c φ h a =>
      refine ((t.P μ (t.R l)).map_smul c ⟨φ, h⟩).trans ?_
      rw [a, smul_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  refine ⟨hs, ⟨_, _, hy.1⟩, fun U hU => or_iff_not_imp_left.2 fun h => ?_⟩
  obtain ⟨φ, h1, h2⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨x, hx⟩ : ∃ x, φ.1 x ≠ 0 := Function.ne_iff.1 fun e => h2 (Subtype.ext e)
  have h3 := t.P_inv μ hs hU (hU x φ h1)
  rw [show t.P μ (t.R l) ((t.R l).π x φ) = _ from key _ ((t.R l).π x φ).2, U.smul_mem_iff (mul_ne_zero
    (vol_ne t.op t.cpt) (by change φ.1 (1 * x) ≠ 0; rwa [one_mul]))] at h3
  refine eq_top_iff.2 fun ⟨ψ, hψ⟩ _ => ?_
  induction hψ using Submodule.span_induction with
  | mem _ e => obtain ⟨x, rfl⟩ := e; exact hU x _ h3
  | zero => exact U.zero_mem
  | add _ _ _ _ a b => exact U.add_mem (a trivial) (b trivial)
  | smul c _ _ a => exact U.smul_mem c (a trivial)
theorem exists_in_or_forall_operator_eq_zero (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ha : SymplecticTransfer.Admis ρ.π) : (∃ l y, t.In ρ l y) ∨ ∀ k, opR μ ρ (t.f k) = 0 := by
  refine or_iff_not_imp_right.2 fun h => ?_
  have h0 : t.P μ ρ ≠ 0 := fun e => h fun k => by rw [t.op_k μ ha.1, e, mul_zero]
  have := op_fd (μ := μ) lg ha t.locConstCompact_typeFunction_zero
  have : Nontrivial (LinearMap.range (t.P μ ρ)) := Submodule.nontrivial_iff_ne_bot.2 (mt LinearMap.range_eq_bot.1 h0)
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((ρ.π t.g).restrict (p := LinearMap.range (t.P μ ρ)) (q := LinearMap.range (t.P μ ρ)) (by
    rintro _ ⟨w, rfl⟩; exact ⟨_, by simpa using t.P_g μ ha.1 1 w⟩))
  obtain ⟨⟨_, w, rfl⟩, h1⟩ := hl.exists_hasEigenvector
  exact ⟨l, _, fun e => h1.2 (Subtype.ext e), fun a h => t.P_l μ ha.1 h w, congrArg Subtype.val h1.apply_eq_smul⟩
include μ in
theorem In.uniq (hg : ρ.Good) (h : t.In ρ l y) {l' y'} (h' : t.In ρ l' y') : l' = l := by
  obtain ⟨φ, h1, -⟩ := h.lam μ t hg
  have e := h1 y'
  rw [t.P_fix μ hg.1 h'.2.1, mul_smul] at e
  have e := smul_right_injective _ (vol_ne (μ := μ) t.op t.cpt) e
  have := h'.2.2
  rw [e, map_smul, h.2.2, smul_comm, ← e] at this
  exact (smul_left_injective ℂ h'.1 this).symm
theorem In.op (hg : ρ.Good) (h : t.In ρ l y) (k : ℤ) : opR μ ρ (t.f k) = l ^ k • opR μ ρ (t.f 0) := by
  obtain ⟨φ, h1, -⟩ := h.lam μ t hg
  ext w
  rw [t.op_k μ hg.1, Module.End.mul_apply, LinearMap.smul_apply, h1, map_smul, h.zpow, smul_comm]
theorem In.tr (hg : ρ.Good) (h : t.In ρ l y) (k : ℤ) : trR μ ρ (t.f k) = μ.real t.J * l ^ k := by
  obtain ⟨φ, h1, h2⟩ := h.lam μ t hg
  have : opR μ ρ (t.f k) = LinearMap.toSpanSingleton ℂ _ y ∘ₗ ((μ.real t.J * l ^ k) • φ) := by
    ext w
    rw [h.op μ t hg, LinearMap.smul_apply, h1]; simp [smul_smul, mul_left_comm, mul_assoc]
  have h3 : φ y = 1 := by simpa [t.C_one] using h2 1
  rw [trR, this, finiteRankTrace_comp, show _ ∘ₗ LinearMap.toSpanSingleton ℂ _ y = (μ.real t.J * l ^ k) • (1 : ℂ →ₗ[ℂ] ℂ) by
    ext; simp [h3]]
  simp
end SimpleTraceFormula.SimpleSupercuspidal.NormalisedCharacterType
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SupercuspidalOrbitalVanishing
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
open SymplecticTransfer.LB (pi_mul)
open SmoothConvolutionOperator
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
structure IsCentralZpowersDomain (z : G) (W : Set G) : Prop where
  cen : ∀ x, z * x = x * z
  cl : IsClopen W
  uq : ∀ x, ∃! k : ℤ, z ^ k * x ∈ W
  one : 1 ∈ W
  cpt : ∀ C, IsCompact C → ∃ C', IsCompact C' ∧ ∀ x ∈ W, ∀ k : ℤ, ∀ y ∈ C, x = z ^ k * y → x ∈ C'
variable {z : G} {W : Set G} {φ ψ : G → ℂ} {ρ ρ' : Rp G}
theorem IsCentralZpowersDomain.central_zpow_mul_comm (D : IsCentralZpowersDomain z W) (k : ℤ) (x) : z ^ k * x = x * z ^ k := ((show Commute z x from D.cen x).zpow_left k).eq
theorem apply_zpow_mul_of_invariant (h : ∀ x, φ (z * x) = φ x) (k : ℤ) (x) : φ (z ^ k * x) = φ x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm, zpow_one_add, mul_assoc, h, ih]
  | pred k ih => rw [← ih, ← h, ← mul_assoc, ← zpow_one_add]; congr 3; ring
theorem fd {S : Set G} (hS : MeasurableSet S) (h : ∀ x, ∃! k : ℤ, z ^ k * x ∈ S) :
    IsFundamentalDomain (Subgroup.zpowers z) S μ := IsFundamentalDomain.mk' hS.nullMeasurableSet fun x => by
  obtain ⟨k, a, b⟩ := h x
  exact ⟨⟨_, k, rfl⟩, a, by rintro ⟨_, k', rfl⟩ e; obtain rfl := b k' e; rfl⟩
theorem IsCentralZpowersDomain.I_map (D : IsCentralZpowersDomain z W) (e : G ≃ᵐ G) (m : MeasurePreserving e μ μ) (u : ∀ x, ∃! k : ℤ, e (z ^ k * x) ∈ W)
    (h : ∀ x, φ (e (z * x)) = φ (e x)) : ∫ x in W, φ (e x) ∂μ = ∫ x in W, φ x ∂μ := by
  have : Countable (Subgroup.zpowers z) := (Set.countable_range _).to_subtype
  have mW := D.cl.isOpen.measurableSet
  rw [← m.setIntegral_preimage_emb e.measurableEmbedding φ W]
  exact (fd mW D.uq).setIntegral_eq (fd (e.measurable mW) u) fun ⟨_, k, rfl⟩ x => apply_zpow_mul_of_invariant (φ := φ ∘ e) h k x
theorem IsCentralZpowersDomain.I_left (D : IsCentralZpowersDomain z W) (h : ∀ x, φ (z * x) = φ x) (a) : ∫ x in W, φ (a * x) ∂μ = ∫ x in W, φ x ∂μ :=
  D.I_map (.mulLeft a) (measurePreserving_mul_left μ a)
    (fun x => by simpa only [MeasurableEquiv.coe_mulLeft, ← mul_assoc, D.central_zpow_mul_comm] using D.uq (a * x))
    fun x => by simpa only [MeasurableEquiv.coe_mulLeft, ← mul_assoc, D.cen] using h (a * x)
theorem IsCentralZpowersDomain.I_right (D : IsCentralZpowersDomain z W) (h : ∀ x, φ (z * x) = φ x) (a) : ∫ x in W, φ (x * a) ∂μ = ∫ x in W, φ x ∂μ :=
  D.I_map (.mulRight a) (measurePreserving_mul_right μ a)
    (fun x => by simpa only [MeasurableEquiv.coe_mulRight, mul_assoc] using D.uq (x * a))
    fun x => by simpa only [MeasurableEquiv.coe_mulRight, mul_assoc] using h (x * a)
theorem IsCentralZpowersDomain.I_inv (D : IsCentralZpowersDomain z W) (h : ∀ x, φ (z * x) = φ x) : ∫ x in W, φ x⁻¹ ∂μ = ∫ x in W, φ x ∂μ :=
  D.I_map (.inv G) (Measure.measurePreserving_inv μ) (fun x => by
      obtain ⟨k, a, b⟩ := D.uq x⁻¹
      refine ⟨-k, by simpa [← D.central_zpow_mul_comm] using a, fun k' e => neg_eq_iff_eq_neg.1 (b _ ?_)⟩
      beta_reduce; rw [D.central_zpow_mul_comm]; simpa using e)
    fun x => by
      show φ (z * x)⁻¹ = φ x⁻¹
      rw [← h, D.cen]; simp
def HasCompactSupportModZpowers (z : G) (φ : G → ℂ) : Prop := ∃ C, IsCompact C ∧ ∀ x, φ x ≠ 0 → ∃ k : ℤ, ∃ y ∈ C, x = z ^ k * y
theorem HasCompactSupportModZpowers.mono (h : HasCompactSupportModZpowers z φ) (e : ∀ x, ψ x ≠ 0 → φ x ≠ 0) : HasCompactSupportModZpowers z ψ := h.imp fun _ h => ⟨h.1, fun x hx => h.2 x (e x hx)⟩
theorem HasCompactSupportModZpowers.inv (D : IsCentralZpowersDomain z W) (h : HasCompactSupportModZpowers z φ) : HasCompactSupportModZpowers z fun x => φ x⁻¹ := by
  obtain ⟨C, a, b⟩ := h
  refine ⟨C⁻¹, a.inv, fun x hx => ?_⟩
  obtain ⟨k, y, hy, e⟩ := b _ hx
  exact ⟨-k, y⁻¹, by simpa using hy, by rw [D.central_zpow_mul_comm, ← inv_inv x, e]; simp⟩
def tr (W : Set G) (φ : G → ℂ) (g : G) : ℂ := if g ∈ W then φ g else 0
theorem tr_eq : tr W φ = W.indicator φ := rfl
theorem IsCentralZpowersDomain.truncation_locallyConstant_compactSupport (D : IsCentralZpowersDomain z W) (h : HasCompactSupportModZpowers z φ) (l : IsLocallyConstant φ) : IsLocallyConstantCompactSupport₂ (tr W φ) := by
  obtain ⟨C, a, b⟩ := h
  obtain ⟨C', a', b'⟩ := D.cpt C a
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro a' fun x hx => ?_⟩
  · by_cases e : x ∈ W
    · filter_upwards [D.cl.isOpen.mem_nhds e, l.eventually_eq x] with y h1 h2
      simp [tr, *]
    · filter_upwards [D.cl.compl.isOpen.mem_nhds e] with y h1
      simp [tr, e, show y ∉ W from h1]
  · by_contra h0
    simp only [tr, ite_eq_right_iff, not_forall] at h0
    obtain ⟨k, y, hy, e⟩ := b x h0.2
    exact hx (b' x h0.1 k y hy e)
theorem IsCentralZpowersDomain.int (D : IsCentralZpowersDomain z W) (h : HasCompactSupportModZpowers z φ) (l : IsLocallyConstant φ) : IntegrableOn φ W μ :=
  (integrable_indicator_iff D.cl.isOpen.measurableSet).1 (IsLocallyConstantCompactSupport.int (D.truncation_locallyConstant_compactSupport h l))
theorem IsCentralZpowersDomain.pos (D : IsCentralZpowersDomain z W) (h : HasCompactSupportModZpowers z φ) (l : IsLocallyConstant φ) (h1 : φ 1 ≠ 0) {w : G → ℝ} (hw : ∀ x, 0 < w x)
    (lw : IsLocallyConstant w) : ∫ x in W, w x * conj (φ x) * φ x ∂μ ≠ 0 := by
  have e : ∀ x, w x * conj (φ x) * φ x = (w x * ‖φ x‖ ^ 2 : ℝ) := fun x => by
    rw [mul_assoc, Complex.conj_mul']; simp
  have c := D.truncation_locallyConstant_compactSupport (h.mono (ψ := fun x => w x * conj (φ x) * φ x) fun x => right_ne_zero_of_mul)
    (((lw.comp Complex.ofReal).mul (l.comp (starRingEnd ℂ))).mul l)
  simp only [e] at c ⊢
  have c2 : (fun x => (tr W (fun x => ((w x * ‖φ x‖ ^ 2 : ℝ) : ℂ)) x).re) = W.indicator fun x => w x * ‖φ x‖ ^ 2 := by
    ext x; by_cases e : x ∈ W <;> simp only [tr, e, if_true, if_false, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_iff, Complex.ofReal_re, Complex.zero_re]
  rw [integral_complex_ofReal, ← integral_indicator D.cl.isOpen.measurableSet]
  refine Complex.ofReal_ne_zero.2 (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (c2 ▸ Complex.continuous_re.comp c.1.continuous) (c2 ▸ c.2.comp_left (g := Complex.re) rfl)
    (Set.indicator_nonneg fun x _ => mul_nonneg (hw x).le (sq_nonneg _)) ?_).ne'
  rw [Set.indicator_of_mem D.one]
  exact mul_ne_zero (hw 1).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 h1))
def HasCompactCoefficientsModZpowers (z : G) (ρ : Rp G) : Prop := ∀ l y, IsSmoothFunctional₂ ρ l → HasCompactSupportModZpowers z fun g => l (ρ.π g y)
def fw (W : Set G) (ρ : Rp G) (l : ρ.Y →ₗ[ℂ] ℂ) (y : ρ.Y) : G → ℂ := tr W fun g => l (ρ.π g⁻¹ y)
theorem co_lc (hs : SymplecticTransfer.Smooth ρ.π) (l : ρ.Y →ₗ[ℂ] ℂ) (y) : IsLocallyConstant fun g => l (ρ.π g y) := (orb_lc hs y).comp l
theorem co_lc' (hs : SymplecticTransfer.Smooth ρ.π) (l : ρ.Y →ₗ[ℂ] ℂ) (y) : IsLocallyConstant fun g => l (ρ.π g⁻¹ y) :=
  (co_lc hs l y).comp_continuous continuous_inv
variable {l : ρ.Y →ₗ[ℂ] ℂ} {a : ℂ}
theorem IsCentralZpowersDomain.lcc_fw (D : IsCentralZpowersDomain z W) (hs : SymplecticTransfer.Smooth ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l) (y) : IsLocallyConstantCompactSupport₂ (fw W ρ l y) :=
  D.truncation_locallyConstant_compactSupport ((c l y hl).inv D) (co_lc' hs l y)
theorem IsCentralZpowersDomain.opW (D : IsCentralZpowersDomain z W) (hs : SymplecticTransfer.Smooth ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l) (hs' : SymplecticTransfer.Smooth ρ'.π) (y y')
    (m : ρ'.Y →ₗ[ℂ] ℂ) : m (opR μ ρ' (fw W ρ l y) y') = ∫ g in W, l (ρ.π g⁻¹ y) * m (ρ'.π g y') ∂μ := by
  rw [isOp hs' (D.lcc_fw hs c hl y), ← integral_indicator D.cl.isOpen.measurableSet]
  congr 1; ext g; by_cases e : g ∈ W <;> simp [fw, tr, e]
theorem IsCentralZpowersDomain.zi (D : IsCentralZpowersDomain z W) (h : ρ.π z = a • 1) (h' : ρ'.π z = a • 1) (y y') (m : ρ'.Y →ₗ[ℂ] ℂ) (x) :
    l (ρ.π (z * x)⁻¹ y) * m (ρ'.π (z * x) y') = l (ρ.π x⁻¹ y) * m (ρ'.π x y') := by
  have : ρ.π x⁻¹ y = a • ρ.π (z * x)⁻¹ y := by
    rw [show x⁻¹ = z * (z * x)⁻¹ by rw [D.cen]; group, pi_mul, h]; simp
  rw [this, pi_mul z x, h']; simp; ring
theorem IsCentralZpowersDomain.exA (D : IsCentralZpowersDomain z W) (hs : SymplecticTransfer.Smooth ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l) (hs' : SymplecticTransfer.Smooth ρ'.π)
    (h : ρ.π z = a • 1) (h' : ρ'.π z = a • 1) (y') : ∃ A : ρ.Y →ₗ[ℂ] ρ'.Y,
    (∀ y, A y = opR μ ρ' (fw W ρ l y) y') ∧ ∀ g y, A (ρ.π g y) = ρ'.π g (A y) := by
  have i := fun y (m : ρ'.Y →ₗ[ℂ] ℂ) => D.int (μ := μ) (((c l y hl).inv D).mono
    (ψ := fun g => l (ρ.π g⁻¹ y) * m (ρ'.π g y')) fun _ => left_ne_zero_of_mul) ((co_lc' hs l y).mul (co_lc hs' m y'))
  refine ⟨⟨⟨fun y => opR μ ρ' (fw W ρ l y) y', fun x y => dual_ext fun m => ?_⟩, fun c x => dual_ext fun m => ?_⟩,
    fun _ => rfl, fun g y => dual_ext fun m => ?_⟩
  · simp only [map_add, D.opW hs c hl hs', add_mul]; exact integral_add (i x m) (i y m)
  · simp only [map_smul, D.opW hs ‹_› hl hs', smul_eq_mul, RingHom.id_apply, mul_assoc, integral_const_mul]
  · refine ((D.opW hs c hl hs' _ _ m).trans ?_).trans (D.opW hs c hl hs' _ _ (m ∘ₗ ρ'.π g)).symm
    rw [← D.I_left (D.zi h h' _ y' m) g]
    simp only [← pi_mul, mul_inv_rev, inv_mul_cancel_right, LinearMap.comp_apply]
theorem IsCentralZpowersDomain.iso_of_operator_coefficient_ne_zero (D : IsCentralZpowersDomain z W) (g : ρ.Good) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l) (g' : ρ'.Good)
    (h : ρ.π z = a • 1) (h' : ρ'.π z = a • 1) {y} (h0 : opR μ ρ' (fw W ρ l y) ≠ 0) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨y', hy⟩ := not_forall.1 fun e => h0 (LinearMap.ext e)
  obtain ⟨A, e1, e2⟩ := D.exA (μ := μ) g.1 c hl g'.1 h h' y'
  have A0 : A ≠ 0 := fun e => hy (by rw [← e1, e]; rfl)
  have eq : LocalHarmonicAnalysis.Jac.EqOn ρ.π ρ'.π ⊤ A := fun g x _ => e2 g x
  exact ⟨LinearEquiv.ofBijective A ⟨eq.inj g.2 A0, LinearMap.range_eq_top.1 (by simpa using eq.surj g'.2 A0)⟩, e2⟩
theorem exists_smL_apply_eq_one (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (g : ρ.Good) : ∃ l y, IsSmoothFunctional₂ ρ l ∧ l y = 1 := by
  have := g.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  obtain ⟨J, o, c, s⟩ := lg _ ((g.1 y).mem_nhds (by simp))
  obtain ⟨m, hm⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨m ∘ₗ LocalHarmonicAnalysis.Jac.ej g.1 c, y, Filter.mem_of_superset (o.mem_nhds J.one_mem) fun j hj x => ?_, ?_⟩
  · simp [LocalHarmonicAnalysis.Jac.ej_apply_translate g.1 c hj]
  · simp [LocalHarmonicAnalysis.Jac.ej_eq_self_of_mem_fx g.1 c (x := y) s, hm]
theorem IsCentralZpowersDomain.matrixCoefficient_orthogonality (D : IsCentralZpowersDomain z W) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (g : ρ.Good) (c : HasCompactCoefficientsModZpowers z ρ) (h : ρ.π z = a • 1) :
    ∃ e : ℂ, ∀ l y, IsSmoothFunctional₂ ρ l → ∀ y', opR μ ρ (fw W ρ l y) y' = (e * l y') • y := by
  have k : ∀ l y', IsSmoothFunctional₂ ρ l → ∃ c : ℂ, ∀ y, opR μ ρ (fw W ρ l y) y' = c • y := fun l y' hl => by
    obtain ⟨A, e1, e2⟩ := D.exA (μ := μ) g.1 c hl g.1 h h y'
    obtain ⟨c, e⟩ := WhittakerFunctionals.schur_gen ρ.π g.1 g.2 A fun g => LinearMap.ext (e2 g)
    exact ⟨c, fun y => by rw [← e1, e]; rfl⟩
  obtain ⟨l0, y0, s, e0⟩ := exists_smL_apply_eq_one lg g
  obtain ⟨e, he⟩ := k l0 y0 s
  refine ⟨e, fun l y hl y' => ?_⟩
  obtain ⟨b, hb⟩ := k l y' hl
  have h1 := D.opW (μ := μ) g.1 c hl g.1 y0 y' l0
  rw [← D.I_inv (D.zi h h _ _ _)] at h1
  have h2 := D.opW (μ := μ) g.1 c s g.1 y' y0 l
  simp only [inv_inv, hb, he, map_smul, e0, smul_eq_mul, mul_one] at h1 h2
  rw [hb, h1, h2]; simp only [mul_comm]
theorem IsCentralZpowersDomain.e_ne (D : IsCentralZpowersDomain z W) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (g : ρ.Good) (c : HasCompactCoefficientsModZpowers z ρ) (h : ρ.π z = a • 1) (w : G →* ℝ)
    (hw : ∀ x, 0 < w x) (lw : IsLocallyConstant w) (wz : w z * ‖a‖ ^ 2 = 1) {e : ℂ}
    (he : ∀ l y, IsSmoothFunctional₂ ρ l → ∀ y', opR μ ρ (fw W ρ l y) y' = (e * l y') • y) : e ≠ 0 := by
  rintro rfl
  obtain ⟨l0, y0, s, e0⟩ := exists_smL_apply_eq_one lg g
  let ip : ρ.Y → ρ.Y → ℂ := fun x y => ∫ g in W, w g * conj (l0 (ρ.π g x)) * l0 (ρ.π g y) ∂μ
  have i := fun x y => D.int (μ := μ) ((c l0 y s).mono
    (ψ := fun g => w g * conj (l0 (ρ.π g x)) * l0 (ρ.π g y)) fun _ => right_ne_zero_of_mul)
    (((lw.comp Complex.ofReal).mul ((co_lc g.1 l0 x).comp (starRingEnd ℂ))).mul (co_lc g.1 l0 y))
  have wz' : (w z : ℂ) * (conj a * a) = 1 := by rw [Complex.conj_mul']; exact_mod_cast wz
  have i1 : ∀ h' x y, w h' * ip (ρ.π h' x) (ρ.π h' y) = ip x y := fun h' x y => by
    simp only [ip]
    rw [← D.I_right (φ := fun g => w g * conj (l0 (ρ.π g x)) * l0 (ρ.π g y)) (fun g => ?_) h', ← integral_const_mul]
    · simp only [map_mul, Module.End.mul_apply]; congr 1; ext; push_cast; ring
    · simp only [map_mul, Module.End.mul_apply, h, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]
      push_cast; linear_combination (w g * conj (l0 (ρ.π g x)) * l0 (ρ.π g y)) * wz'
  have i2 : ∀ x y, conj (ip x y) = ip y x := fun x y => by
    simp only [ip, ← integral_conj]; congr 1; ext; simp; ring
  let l : ρ.Y →ₗ[ℂ] ℂ := ⟨⟨ip y0, fun x y => by simp only [ip, map_add, mul_add]; exact integral_add (i _ _) (i _ _)⟩,
    fun c x => by simp only [ip, map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, integral_const_mul]⟩
  have sl : IsSmoothFunctional₂ ρ l := by
    filter_upwards [lw.eventually_eq 1, (g.1 y0).mem_nhds (show ρ.π 1 y0 = y0 by simp)] with x h1 h2 y
    have := i1 x y0 y
    rwa [h1, map_one, show ρ.π x y0 = y0 from h2, Complex.ofReal_one, one_mul] at this
  have h1 := D.opW (μ := μ) g.1 c sl g.1 y0 y0 l
  rw [he l y0 sl, zero_mul, zero_smul, map_zero] at h1
  refine D.pos (μ := μ) (c l y0 sl) (co_lc g.1 l y0) ?_ hw lw (Eq.trans ?_ h1.symm)
  · rw [map_one]; exact D.pos (μ := μ) (c l0 y0 s) (co_lc g.1 l0 y0) (by simp [e0]) hw lw
  · congr 1; ext x; congr 1
    show w x * conj (ip y0 (ρ.π x y0)) = ip y0 (ρ.π x⁻¹ y0)
    rw [i2, ← i1 x y0 (ρ.π x⁻¹ y0), LocalHarmonicAnalysis.Jac.pi_inv']
end SimpleTraceFormula.SupercuspidalOrbitalVanishing
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
open DefiniteUnitaryGroup (HasChar)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SupercuspidalOrbitalVanishing
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
open SymplecticTransfer.LB (pi_mul)
open SmoothConvolutionOperator
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {z : G} {W E : Set G} {φ : G → ℂ} {ρ : Rp G} {l : ρ.Y →ₗ[ℂ] ℂ} {e : ℂ}
def ConjugationProperOn (z : G) (W E : Set G) : Prop := IsOpen E ∧ ∀ Q Q' : Set G, IsCompact Q → IsCompact Q' → Q ⊆ E →
  ∃ C, IsCompact C ∧ ∀ x ∈ W, ∀ g ∈ Q, ∀ k : ℤ, ∀ y ∈ Q', x⁻¹ * g * x = z ^ k * y → x ∈ C
theorem ConjugationProperOn.cs (P : ConjugationProperOn z W E) (h : HasCompactSupportModZpowers z φ) {Q} (hQ : IsCompact Q) (s : Q ⊆ E) :
    ∃ C, IsCompact C ∧ ∀ x ∈ W, ∀ g ∈ Q, φ (x⁻¹ * g * x) ≠ 0 → x ∈ C := by
  obtain ⟨Q', a, b⟩ := h
  obtain ⟨C, c, d⟩ := P.2 Q Q' hQ a s
  exact ⟨C, c, fun x hx g hg h => let ⟨k, y, hy, e⟩ := b _ h; d x hx g hg k y hy e⟩
def Orb (μ : Measure G) (W : Set G) (φ : G → ℂ) (g : G) : ℂ := ∫ x in W, φ (x⁻¹ * g * x) ∂μ
theorem orb_ev (D : IsCentralZpowersDomain z W) (P : ConjugationProperOn z W E) (h : HasCompactSupportModZpowers z φ) (lc : IsLocallyConstant φ) {g} (hg : g ∈ E) :
    ∀ᶠ g' in 𝓝 g, Orb μ W φ g' = Orb μ W φ g := by
  obtain ⟨Q, hQ, s, cQ⟩ := local_compact_nhds (P.1.mem_nhds hg)
  obtain ⟨C, c, d⟩ := P.cs h cQ s
  have := c.eventually_forall_of_forall_eventually (x₀ := g)
    (P := fun g' x => φ (x⁻¹ * g' * x) = φ (x⁻¹ * g * x)) fun x _ => by
    filter_upwards [(lc.comp_continuous (f := fun p : G × G => p.2⁻¹ * p.1 * p.2) (by fun_prop)).eventually_eq (g, x),
      (lc.comp_continuous (f := fun p : G × G => p.2⁻¹ * g * p.2) (by fun_prop)).eventually_eq (g, x)] with p h1 h2
    exact h1.trans h2.symm
  filter_upwards [this, hQ] with g' h1 h2
  refine setIntegral_congr_fun D.cl.isOpen.measurableSet fun x hx => ?_
  by_cases e : x ∈ C
  · exact h1 x e
  · exact (not_not.1 fun h => e (d x hx g' h2 h)).trans (not_not.1 fun h => e (d x hx g (mem_of_mem_nhds hQ) h)).symm
theorem int_fin (D : IsCentralZpowersDomain z W) (hs : SymplecticTransfer.Smooth ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l)
    (he : ∀ y y', opR μ ρ (fw W ρ l y) y' = (e * l y') • y) (A : Module.End ℂ ρ.Y)
    [FiniteDimensional ℂ (LinearMap.range A)] (y) :
    ∫ x in W, l (ρ.π x⁻¹ (A (ρ.π x y))) ∂μ = e * l y * finiteRankTrace₃ A := by
  let b := Module.finBasis ℂ (LinearMap.range A)
  let m := fun i => b.coord i ∘ₗ A.rangeRestrict
  have h1 : ∀ u, A u = ∑ i, m i u • (b i).1 := fun u => by
    have := congrArg Subtype.val (b.sum_repr (A.rangeRestrict u))
    rw [Submodule.coe_sum] at this; exact this.symm
  simp only [h1 (ρ.π _ y), map_sum, map_smul, smul_eq_mul, mul_comm (m _ _)]
  rw [integral_finsetSum _ fun i _ => D.int (((c l _ hl).inv D).mono fun _ => left_ne_zero_of_mul)
    ((co_lc' hs l _).mul (co_lc hs (m i) y))]
  simp only [← D.opW hs c hl hs, he, map_smul, smul_eq_mul, ← Finset.mul_sum]
  rw [finiteRankTrace₃, LinearMap.trace_eq_matrix_trace ℂ b]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]; rfl
theorem tr_orb (D : IsCentralZpowersDomain z W) (P : ConjugationProperOn z W E) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ha : SymplecticTransfer.Admis ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l)
    (he : ∀ y y', opR μ ρ (fw W ρ l y) y' = (e * l y') • y) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (s : tsupport f ⊆ E) (y) :
    ∫ g, f g * Orb μ W (fun g => l (ρ.π g y)) g ∂μ = e * l y * trR μ ρ f := by
  have := op_fd (μ := μ) lg ha hf
  obtain ⟨C, hC, d⟩ := P.cs (c l y hl) hf.2 s
  have mW := D.cl.isOpen.measurableSet
  have i : Integrable (Function.uncurry fun g x => f g * l (ρ.π (x⁻¹ * g * x) y)) (μ.prod (μ.restrict W)) := by
    rw [← Measure.restrict_univ (μ := μ), Measure.restrict_restrict mW, Set.inter_univ, Measure.prod_restrict]
    have ct : Continuous (Function.uncurry fun g x => f g * l (ρ.π (x⁻¹ * g * x) y)) :=
      (hf.1.continuous.comp continuous_fst).mul ((co_lc ha.1 l y).continuous.comp
        (f := fun p : G × G => p.2⁻¹ * p.1 * p.2) (by fun_prop))
    refine (ct.continuousOn.integrableOn_compact (hf.2.isCompact.prod hC)).of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod mW) fun p hp => by_contra fun h => hp.2 ?_
    have := subset_tsupport _ (left_ne_zero_of_mul h)
    exact ⟨this, d _ hp.1.2 _ this (right_ne_zero_of_mul h)⟩
  simp only [Orb, ← integral_const_mul]
  rw [integral_integral_swap i, trR, ← int_fin D ha.1 c hl he]
  congr 1; ext x
  simp only [pi_mul]
  exact (isOp ha.1 hf (l ∘ₗ ρ.π x⁻¹) _).symm
abbrev SubgroupInvariants₂ (ρ : Rp G) (J : Subgroup G) := Representation.invariants (ρ.π.comp J.subtype)
theorem mem_VJ_iff_mem_fx {J : Subgroup G} {x} : x ∈ SubgroupInvariants₂ ρ J ↔ x ∈ SymplecticTransfer.LB.fx ρ.π J := ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩
theorem ex_T (ha : SymplecticTransfer.Admis ρ.π) {J : Subgroup G} (o : IsOpen (J : Set G)) (c : IsCompact (J : Set G)) (g) :
    FiniteDimensional ℂ (SubgroupInvariants₂ ρ J) ∧ ∃ T : Module.End ℂ (SubgroupInvariants₂ ρ J),
      trR μ ρ (fun x => doubleCosetIndicator₄ J 1 (g⁻¹ * x)) = μ.real J * LinearMap.trace ℂ _ T ∧
      ∀ x, (T x : ρ.Y) - ρ.π g x ∈ SymplecticTransfer.LB.cv ρ.π J := by
  have fd : FiniteDimensional ℂ (SubgroupInvariants₂ ρ J) :=
    (Submodule.ext fun _ => mem_VJ_iff_mem_fx : SubgroupInvariants₂ ρ J = SymplecticTransfer.LB.fx ρ.π J) ▸ SymplecticTransfer.LB.fd_adm ha o
  let p : ρ.Y →ₗ[ℂ] SubgroupInvariants₂ ρ J := (LocalHarmonicAnalysis.Jac.ej ha.1 c).codRestrict _ fun x => mem_VJ_iff_mem_fx.2 (LocalHarmonicAnalysis.Jac.ej_mem_fx ha.1 c x)
  refine ⟨fd, p ∘ₗ ρ.π g ∘ₗ (SubgroupInvariants₂ ρ J).subtype, ?_, fun x => LocalHarmonicAnalysis.Jac.ej_sub_mem_cv ha.1 c _⟩
  have e : opR μ ρ (fun x => doubleCosetIndicator₄ J 1 (g⁻¹ * x)) = (ρ.π g ∘ₗ (SubgroupInvariants₂ ρ J).subtype) ∘ₗ ((μ.real J : ℂ) • p) := by
    rw [op_left ha.1 (doubleCoset_locConstCompact o c)]
    refine LinearMap.ext fun y => congrArg (ρ.π g) ?_
    have k : SymplecticTransfer.LB.cv ρ.π J ≤ LinearMap.ker (opR μ ρ (doubleCosetIndicator₄ J 1)) := SymplecticTransfer.LB.coinvariantsKer_le₂ fun a h x => by
      rw [LinearMap.mem_ker, map_sub, (op_fix ha.1 (doubleCoset_locConstCompact o c) subgroupIndicator_biInvariant h x).2, sub_self]
    have := k (LocalHarmonicAnalysis.Jac.ej_sub_mem_cv ha.1 c y)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, opR_dcf_eq_smul_of_fixed ha.1 o c (LocalHarmonicAnalysis.Jac.ej_mem_fx ha.1 c y)] at this
    exact this.symm
  rw [trR, e, finiteRankTrace_comp, LinearMap.smul_comp, map_smul, smul_eq_mul]
theorem invariantsOperator_unique (hs : SymplecticTransfer.Smooth ρ.π) {J : Subgroup G} (c : IsCompact (J : Set G)) {g} {T T' : Module.End ℂ (SubgroupInvariants₂ ρ J)}
    (h : ∀ x, (T x : ρ.Y) - ρ.π g x ∈ SymplecticTransfer.LB.cv ρ.π J) (h' : ∀ x, (T' x : ρ.Y) - ρ.π g x ∈ SymplecticTransfer.LB.cv ρ.π J) : T = T' :=
  LinearMap.ext fun x => Subtype.ext ((LocalHarmonicAnalysis.Jac.ej_eq_of_mem_fx_of_sub_mem_cv hs c (mem_VJ_iff_mem_fx.1 (T x).2) (h x)).symm.trans
    (LocalHarmonicAnalysis.Jac.ej_eq_of_mem_fx_of_sub_mem_cv hs c (mem_VJ_iff_mem_fx.1 (T' x).2) (h' x)))
theorem hasChar_unique (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hs : SymplecticTransfer.Smooth ρ.π) {g a b} (h : HasChar ρ g a) (h' : HasChar ρ g b) : a = b := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', hN', h'⟩ := h'
  obtain ⟨J, o, c, s⟩ := lg _ (inter_mem hN hN')
  obtain ⟨-, T, rfl, e⟩ := h J o c fun _ x => (s x).1
  obtain ⟨-, T', rfl, e'⟩ := h' J o c fun _ x => (s x).2
  rw [invariantsOperator_unique hs c e e']
theorem chr_eq (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hs : SymplecticTransfer.Smooth ρ.π) {g a} (h : HasChar ρ g a) : chr ρ g = a :=
  hasChar_unique lg hs (Classical.epsilon_spec ⟨a, h⟩) h
theorem orb_T (D : IsCentralZpowersDomain z W) (P : ConjugationProperOn z W E) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ha : SymplecticTransfer.Admis ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (hl : IsSmoothFunctional₂ ρ l)
    (he : ∀ y y', opR μ ρ (fw W ρ l y) y' = (e * l y') • y) (y) {g} (hg : g ∈ E) : ∃ N ∈ 𝓝 (1 : G),
    ∀ J : Subgroup G, IsOpen (J : Set G) → IsCompact (J : Set G) → (J : Set G) ⊆ N →
    FiniteDimensional ℂ (SubgroupInvariants₂ ρ J) ∧ ∃ T : Module.End ℂ (SubgroupInvariants₂ ρ J),
      e * l y * LinearMap.trace ℂ _ T = Orb μ W (fun g => l (ρ.π g y)) g ∧
      ∀ x, (T x : ρ.Y) - ρ.π g x ∈ SymplecticTransfer.LB.cv ρ.π J := by
  have ev := (orb_ev (μ := μ) D P (c l y hl) (co_lc ha.1 l y) hg).and (P.1.mem_nhds hg)
  have ct : ContinuousAt (g * ·) 1 := by fun_prop
  refine ⟨_, ct.preimage_mem_nhds (by rw [mul_one]; exact ev), fun J o k s => ?_⟩
  obtain ⟨fd, T, e1, e2⟩ := ex_T (μ := μ) ha o k g
  refine ⟨fd, T, mul_left_cancel₀ (vol_ne (μ := μ) o k) ?_, e2⟩
  have h1 := tr_orb D P lg ha c hl he (IsLocallyConstantCompactSupport.left (doubleCoset_locConstCompact o k) g) (by
    refine (closure_minimal (t := (g * ·) '' J) (fun x (hx : doubleCosetIndicator₄ J 1 (g⁻¹ * x) ≠ 0) =>
      ⟨g⁻¹ * x, by_contra fun h => hx (by rw [doubleCosetFun_one_eq_indicator, Set.indicator_of_notMem h]), by simp⟩)
      (k.image (by fun_prop)).isClosed).trans ?_
    · rintro _ ⟨x, hx, rfl⟩; exact (s hx).2) y
  rw [e1, ← integral_mul_left_eq_self _ g] at h1
  rw [mul_left_comm, ← h1, ← Complex.real_smul, ← integral_indicator_const _ o.measurableSet]
  congr 1; ext x
  by_cases h : x ∈ J
  · simpa [doubleCosetFun_one_eq_indicator, h] using (s h).1
  · simp [doubleCosetFun_one_eq_indicator, h]
theorem char_all (D : IsCentralZpowersDomain z W) (P : ConjugationProperOn z W E) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (gd : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π) (c : HasCompactCoefficientsModZpowers z ρ) (e0 : e ≠ 0)
    (he : ∀ l y, IsSmoothFunctional₂ ρ l → ∀ y', opR μ ρ (fw W ρ l y) y' = (e * l y') • y) :
    (∀ g ∈ E, HasChar ρ g (chr ρ g) ∧ (∀ c, HasChar ρ g c → c = chr ρ g) ∧ ∀ᶠ g' in 𝓝 g, chr ρ g' = chr ρ g) ∧
    (∀ f, IsLocallyConstantCompactSupport₂ f → (∀ g ∈ tsupport f, g ∈ E) → trR μ ρ f = ∫ g, f g * chr ρ g ∂μ) ∧
    ∀ l y, IsSmoothFunctional₂ ρ l → ∀ g ∈ E, Orb μ W (fun g => l (ρ.π g y)) g = e * l y * chr ρ g := by
  obtain ⟨l0, y0, s, h0⟩ := exists_smL_apply_eq_one lg gd
  have h1 : ∀ g ∈ E, HasChar ρ g (chr ρ g) := fun g hg => by
    obtain ⟨N, hN, h⟩ := orb_T D P lg ha c s (fun y => he l0 y s) y0 hg
    refine Classical.epsilon_spec ⟨e⁻¹ * Orb μ W (fun g => l0 (ρ.π g y0)) g, N, hN, fun J a b d => ?_⟩
    obtain ⟨fd, T, e1, e2⟩ := h J a b d
    exact ⟨fd, T, by rw [← e1, h0, mul_one, inv_mul_cancel_left₀ e0], e2⟩
  have h2 : ∀ l y, IsSmoothFunctional₂ ρ l → ∀ g ∈ E, Orb μ W (fun g => l (ρ.π g y)) g = e * l y * chr ρ g := fun l y hl g hg => by
    obtain ⟨N, hN, h⟩ := orb_T D P lg ha c hl (fun y => he l y hl) y hg
    obtain ⟨N', hN', h'⟩ := h1 g hg
    obtain ⟨J, o, k, s⟩ := lg _ (inter_mem hN hN')
    obtain ⟨-, T, e1, e2⟩ := h J o k fun _ x => (s x).1
    obtain ⟨-, T', e3, e4⟩ := h' J o k fun _ x => (s x).2
    rw [← e1, ← e3, invariantsOperator_unique ha.1 k e2 e4]
  have h3 := h2 l0 y0 s
  rw [h0, mul_one] at h3
  refine ⟨fun g hg => ⟨h1 g hg, fun c h => (chr_eq lg ha.1 h).symm, ?_⟩, fun f hf sf => mul_left_cancel₀ e0 ?_, h2⟩
  · filter_upwards [orb_ev (μ := μ) D P (c l0 y0 s) (co_lc ha.1 l0 y0) hg, P.1.mem_nhds hg] with g' a b
    rw [h3 _ hg, h3 _ b] at a
    exact mul_left_cancel₀ e0 a
  · have := tr_orb D P lg ha c s (fun y => he l0 y s) hf sf y0
    rw [h0, mul_one] at this
    rw [← this, ← integral_const_mul]
    congr 1; ext g
    by_cases h : f g = 0
    · simp [h]
    · rw [h3 g (sf g (subset_tsupport _ h)), mul_left_comm]
end SimpleTraceFormula.SupercuspidalOrbitalVanishing
end
end
