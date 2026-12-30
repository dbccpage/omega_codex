import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.MinusculeOperators
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
section
open MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FreeActionSection
structure Act (G Y : Type) [Group G] [TopologicalSpace G] [TopologicalSpace Y] where
  a : G → Y → Y
  a1 : ∀ p, a 1 p = p
  am : ∀ x y p, a y (a x p) = a (x * y) p
  ct : Continuous fun z : G × Y => a z.1 z.2
  R : Set Y
  IsOpenRegion : IsOpen R
  RegionInvariant : ∀ x p, p ∈ R → a x p ∈ R
  τ : Y → G
  τc : ContinuousOn τ R
  τa : ∀ x p, p ∈ R → τ (a x p) = τ p * x
variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] (S : Act G Y)
theorem supp_cpt {g : Y → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : IsCompact (Function.support g) := by
  have c : IsClosed (Function.support g) := by
    have := hg.1.isOpen_fiber 0
    rw [← isOpen_compl_iff]
    convert this using 1
    ext x; simp [Function.mem_support]
  exact hg.2.isCompact.of_isClosed_subset c (subset_tsupport _)
def Act.H (x : G) : Y ≃ₜ Y where
  toFun := S.a x
  invFun := S.a x⁻¹
  left_inv p := by simp [S.am, S.a1]
  right_inv p := by simp [S.am, S.a1]
  continuous_toFun := S.ct.comp (continuous_const.prodMk continuous_id : Continuous fun p : Y => (x, p))
  continuous_invFun := S.ct.comp (continuous_const.prodMk continuous_id : Continuous fun p : Y => (x⁻¹, p))
theorem locConstCompactSupport_comp_action (x : G) {g : Y → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p => g (S.a x p) :=
  ⟨hg.1.comp_continuous (S.H x).continuous, hg.2.comp_homeomorph (S.H x)⟩
theorem inv_right (lg : ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ U)
    {K0 : Subgroup G} (h0 : IsOpen (K0 : Set G)) {g : Y → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ IsCompact (V : Set G) ∧ V ≤ K0 ∧ ∀ v ∈ V, ∀ p, g (S.a v p) = g p := by
  have e : ∀ᶠ u in 𝓝 (1 : G), ∀ p ∈ Function.support g, g (S.a u p) = g p :=
    (supp_cpt hg).eventually_forall_of_forall_eventually fun p _ => by
      have a1 := (hg.1.comp_continuous S.ct).eventually_eq ((1 : G), p)
      have a2 := (hg.1.comp_continuous (f := fun z : G × Y => z.2) continuous_snd).eventually_eq ((1 : G), p)
      filter_upwards [a1, a2] with z h1 h2
      simp only [Function.comp, S.a1] at h1 h2
      exact h1.trans h2.symm
  obtain ⟨V, o, c, s⟩ := lg _ (Filter.inter_mem e (h0.mem_nhds K0.one_mem))
  have key : ∀ v ∈ V, ∀ p ∈ Function.support g, g (S.a v p) = g p := fun v hv => (s hv).1
  refine ⟨V, o, c, fun v hv => (s hv).2, fun v hv p => ?_⟩
  by_cases hp : g p = 0
  · by_contra n
    have m : S.a v p ∈ Function.support g := fun z => n (by rw [z, hp])
    have := key v⁻¹ (V.inv_mem hv) _ m
    rw [S.am, mul_inv_cancel, S.a1, hp] at this
    exact m this.symm
  · exact key v hv p hp
theorem conj_small (lg : ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ U)
    {V : Subgroup G} (hV : IsOpen (V : Set G)) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ U ≤ V ∧ ∀ y ∈ Ω, ∀ u ∈ U, y⁻¹ * u * y ∈ V := by
  have e : ∀ᶠ u in 𝓝 (1 : G), ∀ y ∈ Ω, y⁻¹ * u * y ∈ V :=
    hΩ.eventually_forall_of_forall_eventually fun y _ => by
      have c : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 := by fun_prop
      exact (c.tendsto ((1 : G), y)).eventually (hV.mem_nhds (by simp [V.one_mem]))
  obtain ⟨U, o, c, s⟩ := lg _ (Filter.inter_mem e (hV.mem_nhds V.one_mem))
  exact ⟨U, o, c, fun u hu => (s hu).2, fun y hy u hu => (s hu).1 y hy⟩
theorem reps {U : Subgroup G} (hU : IsOpen (U : Set G)) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∃ T : Finset G, (∀ y ∈ Ω, ∃ t ∈ T, y * t⁻¹ ∈ U) ∧ ∀ t ∈ T, ∀ t' ∈ T, t * t'⁻¹ ∈ U → t = t' := by
  obtain ⟨t0, -, h⟩ := hΩ.elim_nhds_subcover (fun y => {x | x * y⁻¹ ∈ U}) fun y _ => by
    have c : Continuous fun x : G => x * y⁻¹ := by fun_prop
    exact (c.tendsto y).eventually (hU.mem_nhds (by simp [U.one_mem]))
  let rep : G → G := fun y => Quotient.out (Quotient.mk (QuotientGroup.rightRel U) y)
  have r1 : ∀ y, y * (rep y)⁻¹ ∈ U := fun y => by
    have : (QuotientGroup.rightRel U) (rep y) y := Quotient.mk_out (s := QuotientGroup.rightRel U) y
    exact QuotientGroup.rightRel_apply.1 this
  refine ⟨t0.image rep, fun y hy => ?_, ?_⟩
  · obtain ⟨t, ht, hy'⟩ := Set.mem_iUnion₂.1 (h hy)
    refine ⟨rep t, Finset.mem_image_of_mem _ ht, ?_⟩
    have : y * (rep t)⁻¹ = (y * t⁻¹) * (t * (rep t)⁻¹) := by group
    rw [this]
    exact U.mul_mem hy' (r1 t)
  · intro t ht t' ht' e
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 ht'
    have : Quotient.mk (QuotientGroup.rightRel U) (rep y') = Quotient.mk (QuotientGroup.rightRel U) (rep y) :=
      Quotient.sound (s := QuotientGroup.rightRel U) (QuotientGroup.rightRel_apply.2 e)
    have e1 : ∀ y, Quotient.mk (QuotientGroup.rightRel U) (rep y) = Quotient.mk (QuotientGroup.rightRel U) y :=
      fun y => Quotient.out_eq _
    rw [e1, e1] at this
    exact (congrArg Quotient.out this).symm
def qq (U : Subgroup G) (g : Y → ℂ) (t : G) (p : Y) : ℂ := (if p ∈ S.R ∧ S.τ p ∈ U then 1 else 0) * g (S.a t p)
theorem lcc_qq_of_isOpen {U : Subgroup G} (hU : IsOpen (U : Set G)) {g : Y → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (hs : ∀ p, g p ≠ 0 → p ∈ S.R) (t : G) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (qq S U g t) := by
  have l := locConstCompactSupport_comp_action S t hg
  have hc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen _ hU
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, l.2.mul_left⟩
  have e2 := l.1.eventually_eq p
  by_cases h : g (S.a t p) = 0
  · filter_upwards [e2] with y hy
    simp [qq, hy, h]
  have hR : p ∈ S.R := by
    have := S.RegionInvariant t⁻¹ _ (hs _ h)
    rwa [S.am, mul_inv_cancel, S.a1] at this
  have hm := S.IsOpenRegion.mem_nhds hR
  have hτ := (S.τc.continuousAt hm).tendsto
  by_cases hu : S.τ p ∈ U
  · filter_upwards [e2, hm, hτ.eventually (hU.mem_nhds hu)] with y h1 h2 h3
    have h3' : S.τ y ∈ U := h3
    simp [qq, h1, h2, h3', hR, hu]
  · filter_upwards [e2, hm, hτ.eventually (hc.isOpen_compl.mem_nhds hu)] with y h1 h2 h3
    have h3' : S.τ y ∉ U := h3
    simp [qq, h1, h2, h3', hR, hu]
theorem left_g {g : Y → ℂ} {V U : Subgroup G} (hV : ∀ v ∈ V, ∀ p, g (S.a v p) = g p)
    (hc : ∀ y ∈ S.τ '' Function.support g, ∀ u ∈ U, y⁻¹ * u * y ∈ V) {s : Y} (hR : s ∈ S.R) (h1 : S.τ s = 1)
    {u : G} (hu : u ∈ U) (x : G) : g (S.a (u * x) s) = g (S.a x s) := by
  have τ' : ∀ y, S.τ (S.a y s) = y := fun y => by rw [S.τa _ _ hR, h1, one_mul]
  by_cases h : g (S.a x s) = 0
  · by_contra n
    have m : u * x ∈ S.τ '' Function.support g := ⟨_, fun z => n (by rw [z, h]), τ' _⟩
    have w := hV _ (hc _ m u⁻¹ (U.inv_mem hu)) (S.a (u * x) s)
    rw [S.am, show u * x * ((u * x)⁻¹ * u⁻¹ * (u * x)) = x by group, h] at w
    exact n (w.symm.trans h.symm)
  · have m : x ∈ S.τ '' Function.support g := ⟨_, h, τ' _⟩
    have w := hV _ (hc _ m u hu) (S.a x s)
    rwa [S.am, show x * (x⁻¹ * u * x) = u * x by group] at w
theorem coset_sum {U : Subgroup G} {T : Finset G} (hT : ∀ t ∈ T, ∀ t' ∈ T, t * t'⁻¹ ∈ U → t = t') {f : G → ℂ}
    (hl : ∀ u ∈ U, ∀ x, f (u * x) = f x) (hc : ∀ x, f x ≠ 0 → ∃ t ∈ T, x * t⁻¹ ∈ U) (x : G) :
    f x = ∑ t ∈ T, (if x * t⁻¹ ∈ U then 1 else 0) * f t := by
  by_cases h : ∃ t ∈ T, x * t⁻¹ ∈ U
  · obtain ⟨t0, m, h0⟩ := h
    rw [Finset.sum_eq_single t0]
    · rw [if_pos h0, one_mul, ← hl _ h0 t0, inv_mul_cancel_right]
    · intro t ht n
      rw [if_neg, zero_mul]
      intro h'
      exact n (hT t ht t0 m (by
        have : t * t0⁻¹ = (x * t⁻¹)⁻¹ * (x * t0⁻¹) := by group
        rw [this]; exact U.mul_mem (U.inv_mem h') h0))
    · exact fun n => absurd m n
  · have : f x = 0 := by
      by_contra n
      exact h (hc x n)
    rw [this]
    refine (Finset.sum_eq_zero fun t ht => ?_).symm
    rw [if_neg fun h' => h ⟨t, ht, h'⟩, zero_mul]
section main
variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
theorem int_cosets (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {U : Subgroup G} (hU : IsOpen (U : Set G))
    (hc : IsCompact (U : Set G)) (T : Finset G) (f : G → ℂ) :
    ∫ x, ∑ t ∈ T, (if x * t⁻¹ ∈ U then 1 else 0) * f t ∂μ = (μ.real U : ℂ) * ∑ t ∈ T, f t := by
  let F : G → ℂ := (U : Set G).indicator fun _ => 1
  have eF : ∀ x, F x = if x ∈ U then 1 else 0 := fun x => by
    simp only [F, Set.indicator_apply, SetLike.mem_coe]
  have iF : Integrable F μ := (integrable_indicator_iff hU.measurableSet).2 (continuousOn_const.integrableOn_compact hc)
  have vF : ∫ x, F x ∂μ = (μ.real U : ℂ) := by
    rw [integral_indicator hU.measurableSet]
    simp
  have e : ∀ t, ∫ x, (if x * t⁻¹ ∈ U then 1 else 0) * f t ∂μ = (μ.real U : ℂ) * f t := fun t => by
    simp only [← eF]
    rw [integral_mul_const, integral_mul_right_eq_self F t⁻¹, vF]
  rw [integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun t _ => e t
  · intro t _
    simp only [← eF]
    exact (iF.comp_mul_right t⁻¹).mul_const _
theorem reg_span (lg : ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ U)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (m : G →* ℂ) {K0 : Subgroup G} (h0 : IsOpen (K0 : Set G))
    (hm : ∀ k ∈ K0, m k = 1) {g : Y → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (hs : ∀ p, g p ≠ 0 → p ∈ S.R)
    (hz : ∀ p ∈ S.R, ∫ x, g (S.a x p) * m x ∂μ = 0) :
    g ∈ Submodule.span ℂ {f | ∃ x q, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q ∧ f = fun p => m x * q (S.a x p) - q p} := by
  obtain ⟨V, Vo, -, VK, Vi⟩ := inv_right S lg h0 hg
  have hΩ : IsCompact (S.τ '' Function.support g) :=
    (supp_cpt hg).image_of_continuousOn (S.τc.mono fun p hp => hs p hp)
  obtain ⟨U, Uo, Uc, UV, Uj⟩ := conj_small lg Vo hΩ
  obtain ⟨T, T1, T2⟩ := reps Uo hΩ
  have Upos : (μ.real U : ℂ) ≠ 0 := by
    have a1 : μ U ≠ 0 := (Uo.measure_pos μ ⟨1, U.one_mem⟩).ne'
    have a2 : μ U ≠ ⊤ := Uc.measure_lt_top.ne
    exact_mod_cast (ENNReal.toReal_pos a1 a2).ne'
  have key : ∀ s ∈ S.R, S.τ s = 1 → ∑ t ∈ T, g (S.a t s) * m t = 0 := fun s hR h1 => by
    have τ' : ∀ y, S.τ (S.a y s) = y := fun y => by rw [S.τa _ _ hR, h1, one_mul]
    let f : G → ℂ := fun x => g (S.a x s) * m x
    have hl : ∀ u ∈ U, ∀ x, f (u * x) = f x := fun u hu x => by
      simp only [f, left_g S Vi Uj hR h1 hu x, map_mul, hm u (VK (UV hu)), one_mul]
    have hc : ∀ x, f x ≠ 0 → ∃ t ∈ T, x * t⁻¹ ∈ U := fun x hx =>
      T1 x ⟨S.a x s, left_ne_zero_of_mul hx, τ' x⟩
    have e := hz s hR
    rw [show (fun x => g (S.a x s) * m x) = fun x => ∑ t ∈ T, (if x * t⁻¹ ∈ U then 1 else 0) * f t from
      funext (coset_sum T2 hl hc), int_cosets μ Uo Uc] at e
    exact (mul_eq_zero.1 e).resolve_left Upos
  have hA : ∀ p, ∑ t ∈ T, qq S U g t (S.a t⁻¹ p) = g p := fun p => by
    have e : ∀ t, qq S U g t (S.a t⁻¹ p) = (if S.a t⁻¹ p ∈ S.R ∧ S.τ (S.a t⁻¹ p) ∈ U then 1 else 0) * g p := fun t => by
      rw [qq, S.am, inv_mul_cancel, S.a1]
    simp only [e]
    by_cases hp : g p = 0
    · simp [hp]
    have hR := hs p hp
    obtain ⟨t0, m0, h0'⟩ := T1 _ ⟨p, hp, rfl⟩
    rw [Finset.sum_eq_single t0]
    · rw [if_pos ⟨S.RegionInvariant _ _ hR, by rwa [S.τa _ _ hR]⟩, one_mul]
    · intro t ht n
      rw [if_neg, zero_mul]
      rintro ⟨-, h'⟩
      rw [S.τa _ _ hR] at h'
      exact n (T2 t ht t0 m0 (by
        have : t * t0⁻¹ = (S.τ p * t⁻¹)⁻¹ * (S.τ p * t0⁻¹) := by group
        rw [this]; exact U.mul_mem (U.inv_mem h') h0'))
    · exact fun n => absurd m0 n
  have hB : ∀ p, ∑ t ∈ T, m t * qq S U g t p = 0 := fun p => by
    by_cases hp : p ∈ S.R ∧ S.τ p ∈ U
    · obtain ⟨hR, hu⟩ := hp
      have hR' := S.RegionInvariant (S.τ p)⁻¹ _ hR
      have h1 : S.τ (S.a (S.τ p)⁻¹ p) = 1 := by rw [S.τa _ _ hR, mul_inv_cancel]
      have e := key _ hR' h1
      rw [← e]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e2 : S.a (S.τ p * t) (S.a (S.τ p)⁻¹ p) = S.a t p := by
        rw [S.am, inv_mul_cancel_left]
      rw [qq, if_pos ⟨hR, hu⟩, one_mul, ← e2, left_g S Vi Uj hR' h1 hu t, mul_comm]
    · refine Finset.sum_eq_zero fun t _ => ?_
      rw [qq, if_neg hp, zero_mul, mul_zero]
  have hg' : g = ∑ t ∈ T, m t • fun p => m t⁻¹ * qq S U g t (S.a t⁻¹ p) - qq S U g t p := by
    funext p
    rw [Finset.sum_apply, ← hA p, ← sub_zero (∑ t ∈ T, qq S U g t (S.a t⁻¹ p)), ← hB p, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e : m t * m t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (-qq S U g t (S.a t⁻¹ p)) * e
  rw [hg']
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨t⁻¹, _, lcc_qq_of_isOpen S Uo hg hs t, rfl⟩)
end main
end CyclicBaseChange.E.FreeActionSection
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace FreeActionSection
open RowColumnOrbits (CyclicRowMatrix₂ RowMatrixUnit rowMatrix_act matrixPart_mk_eq rw_mk cl_mk mk_eta)
section gen
variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
theorem hom_cont (m : G →* ℂ) {K0 : Subgroup G} (h0 : IsOpen (K0 : Set G)) (hm : ∀ k ∈ K0, m k = 1) : Continuous m := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have c : Continuous fun y : G => x⁻¹ * y := by fun_prop
  filter_upwards [(c.tendsto x).eventually (h0.mem_nhds (by simp [K0.one_mem]))] with y hy
  have : m y = m x * m (x⁻¹ * y) := by rw [← map_mul, mul_inv_cancel_left]
  rw [this, hm _ hy, mul_one]
variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
theorem orb_int (S : Act G Y) (μ : Measure G) [μ.IsHaarMeasure] (m : G →* ℂ) (hmc : Continuous m) {g : Y → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g)
    (hs : ∀ p, g p ≠ 0 → p ∈ S.R) {p : Y} (hp : p ∈ S.R) : Integrable (fun x => g (S.a x p) * m x) μ := by
  have c1 : Continuous fun x => g (S.a x p) :=
    hg.1.continuous.comp (S.ct.comp (continuous_id.prodMk continuous_const : Continuous fun x : G => (x, p)))
  refine (c1.mul hmc).integrable_of_hasCompactSupport ?_
  have cΩ : IsCompact (S.τ '' Function.support g) :=
    (supp_cpt hg).image_of_continuousOn (S.τc.mono fun q hq => hs q hq)
  have c2 : Continuous fun y : G => (S.τ p)⁻¹ * y := by fun_prop
  refine HasCompactSupport.intro (cΩ.image c2) fun x hx => ?_
  by_contra n
  have n' : g (S.a x p) ≠ 0 := left_ne_zero_of_mul n
  exact hx ⟨S.τ p * x, ⟨_, n', S.τa _ _ hp⟩, by simp⟩
theorem orb_act (S : Act G Y) (μ : Measure G) [μ.IsHaarMeasure] (m : G →* ℂ) (g : Y → ℂ) (x : G) (p : Y) :
    ∫ y, g (S.a y (S.a x p)) * m y ∂μ = (m x)⁻¹ * ∫ y, g (S.a y p) * m y ∂μ := by
  have hx : m x * m x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h0 : m x ≠ 0 := left_ne_zero_of_mul_eq_one hx
  rw [← integral_mul_left_eq_self (fun y => g (S.a y p) * m y) x, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [S.am, map_mul]
  field_simp
end gen
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem cmt : Continuous (mt : X (Fv K v) j → _) := continuous_matrix fun a b => continuous_apply _
theorem continuous_rowPart : Continuous (rw : X (Fv K v) j → _) := continuous_pi fun a => continuous_apply _
theorem ccl : Continuous (cl : X (Fv K v) j → _) := continuous_pi fun a => continuous_apply _
theorem continuous_mk_triple {T : Type} [TopologicalSpace T] {a : T → Matrix (Fin j) (Fin j) (Fv K v)} {b c : T → Fin j → Fv K v}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) : Continuous fun t => (mk (a t) (b t) (c t) : X (Fv K v) j) :=
  continuous_pi fun i => by
    rcases i with ⟨x, y⟩ | x | x
    · exact (continuous_id.matrix_elem x y).comp ha
    · exact (continuous_apply x).comp hb
    · exact (continuous_apply x).comp hc
theorem cRm : Continuous (CyclicRowMatrix₂ : X (Fv K v) j → _) :=
  continuous_matrix fun a b => (continuous_apply b).comp (continuous_rowPart.matrix_vecMul (cmt.pow a.val))
theorem cD1 : Continuous (D1 : X (Fv K v) j → _) := cRm.matrix_det
theorem cD2 : Continuous (D2 : X (Fv K v) j → _) := by
  refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
  exact (continuous_apply b).comp ((cmt.pow a.val).matrix_mulVec ccl)
def tau (p : X (Fv K v) j) : GLv (Fin j) v := if h : IsUnit (D1 p) then RowMatrixUnit p h else 1
theorem tau_val {p : X (Fv K v) j} (h : IsUnit (D1 p)) : (tau p).val = CyclicRowMatrix₂ p := by rw [tau, dif_pos h]; rfl
theorem tau_c : ContinuousOn (tau (v := v) (j := j)) {p | Reg p} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ Set.domRestrict {p | Reg p} (tau (v := v) (j := j))) = fun p => CyclicRowMatrix₂ p.1 := funext fun p => tau_val p.2.1
    rw [this]
    exact cRm.comp continuous_subtype_val
  · have : (fun p => ((Set.domRestrict {p | Reg p} (tau (v := v) (j := j)) p)⁻¹).val) =
        fun p : {p : X (Fv K v) j | Reg p} => (D1 p.1)⁻¹ • (CyclicRowMatrix₂ p.1).adjugate := funext fun p => by
      rw [Set.domRestrict_apply, Matrix.coe_units_inv, tau_val p.2.1, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [this]
    exact ((cD1.comp continuous_subtype_val).inv₀ fun p => p.2.1.ne_zero).smul
      (cRm.comp continuous_subtype_val).matrix_adjugate
def LocalGLActionOnTriples : Act (GLv (Fin j) v) (X (Fv K v) j) where
  a := act
  a1 := RegularOrbitalIntegrals.act_one
  am := RegularOrbitalIntegrals.act_act
  ct := continuous_mk_triple (((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mul (cmt.comp continuous_snd)).matrix_mul
      (Units.continuous_val.comp continuous_fst)) ((continuous_rowPart.comp continuous_snd).matrix_vecMul (Units.continuous_val.comp continuous_fst))
    ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mulVec (ccl.comp continuous_snd))
  R := {p | Reg p}
  IsOpenRegion := by
    have : {p : X (Fv K v) j | Reg p} = {p | D1 p ≠ 0} ∩ {p | D2 p ≠ 0} := by
      ext p; exact RegularOrbitalIntegrals.reg_iff
    rw [this]
    exact (isOpen_ne_fun cD1 continuous_const).inter (isOpen_ne_fun cD2 continuous_const)
  RegionInvariant x p h := (RegularOrbitalIntegrals.reg_act x p).2 h
  τ := tau
  τc := tau_c
  τa x p h := Units.ext (by
    have h' : Reg (act x p) := (RegularOrbitalIntegrals.reg_act x p).2 h
    rw [tau_val h'.1, Units.val_mul, tau_val h.1, rowMatrix_act])
def muH (C : UnitaryIdeleCharacterPair K) : GLv (Fin j) v →* ℂ where
  toFun := localDetCharacterRatio C
  map_one' := by
    have : localIdeleEmbedding₂ v 1 = 1 := (jIH v).map_one
    simp [localDetCharacterRatio, this]
  map_mul' x y := by
    simp only [localDetCharacterRatio, map_mul, localIdeleInclusion_mul, Units.val_mul, mul_div_mul_comm]
theorem muHom_eq_one_of_mem_integralGL (C : UnitaryIdeleCharacterPair K) {k : GLv (Fin j) v} (h : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) : muH C k = 1 := by
  obtain ⟨a, b⟩ := C.unr v (GeneralLinearGroup.det k) (SymplecticTransfer.norm_det_integralGLSubgroup h)
  show localDetCharacterRatio C k = 1
  simp [localDetCharacterRatio, a, b]
theorem continuous_muHom (C : UnitaryIdeleCharacterPair K) : Continuous (muH (j := j) (v := v) C) :=
  hom_cont _ SymplecticTransfer.integralGLSubgroup_open fun _ h => muHom_eq_one_of_mem_integralGL C h
instance isHaarMeasure_normalisedHaar : (hK v j).IsHaarMeasure :=
  (SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩).1
instance isMulRightInvariant_normalisedHaar : (hK v j).IsMulRightInvariant := SymplecticTransfer.haar_right_GL _
theorem locallyConstantCompact_sub {Z : Type} [TopologicalSpace Z] [T2Space Z] {f f' : Z → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (h' : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f') : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f - f') :=
  ⟨h.1.sub h'.1, HasCompactSupport.intro (h.2.isCompact.union h'.2.isCompact) fun x hx => by
    have a := image_eq_zero_of_notMem_tsupport fun m => hx (Or.inl m)
    have b := image_eq_zero_of_notMem_tsupport fun m => hx (Or.inr m)
    simp [a, b]⟩
theorem lcc_zero_fun {Z : Type} [TopologicalSpace Z] : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (0 : Z → ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
theorem reg_nrm {l : Fin j → Fv K v} (a : Fin j → (Fv K v)ˣ) (hl : Function.Injective l) : Reg (nrm l a) := by
  have hv : (vandermonde l).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hl
  refine RegularOrbitalIntegrals.reg_iff.2 ⟨?_, ?_⟩
  · have e : (of fun i : Fin j => rw (nrm l a) ᵥ* mt (nrm l a) ^ i.val) = (vandermonde l)ᵀ * diagonal fun i => (a i).val := by
      ext i k
      simp [nrm, rw_mk, matrixPart_mk_eq, diagonal_pow, vecMul_diagonal, mul_diagonal, vandermonde_apply, mul_comm]
    rw [D1, e, det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero hv (Finset.prod_ne_zero_iff.2 fun i _ => (a i).ne_zero)
  · have e : (of fun i : Fin j => mt (nrm l a) ^ i.val *ᵥ cl (nrm l a)) = (vandermonde l)ᵀ := by
      ext i k
      simp [nrm, cl_mk, matrixPart_mk_eq, diagonal_pow, mulVec_diagonal, vandermonde_apply, mulVec, dotProduct, diagonal_apply]
    rw [D2, e, det_transpose]
    exact hv
end FreeActionSection
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
namespace FreeActionSection
open RowColumnOrbits (CyclicRowMatrix₂ RowMatrixUnit rowMatrix_act matrixPart_mk_eq rw_mk cl_mk mk_eta inv_val val_inv)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
section slice
variable {H Z : Type} [TopologicalSpace H] [TopologicalSpace Z]
theorem slice {w : H × Z → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) (h₀ : H) : ∀ᶠ a in 𝓝 h₀, ∀ z, w (a, z) = w (h₀, z) := by
  have c : IsCompact (Prod.snd '' tsupport w) := h.2.isCompact.image continuous_snd
  have e : ∀ᶠ a in 𝓝 h₀, ∀ z ∈ Prod.snd '' tsupport w, w (a, z) = w (h₀, z) :=
    c.eventually_forall_of_forall_eventually fun z _ => by
      have a1 := h.1.eventually_eq (h₀, z)
      have a2 := (h.1.comp_continuous (f := fun p : H × Z => (h₀, p.2)) (by fun_prop)).eventually_eq (h₀, z)
      filter_upwards [a1, a2] with p h1 h2
      exact h1.trans h2.symm
  filter_upwards [e] with a ha z
  by_cases hz : z ∈ Prod.snd '' tsupport w
  · exact ha z hz
  · have n : ∀ b, w (b, z) = 0 := fun b => image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩
    rw [n, n]
theorem hat_par [T2Space H] {w : H × (Fin n → Fv K v) → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p : H × (Fin n → Fv K v) => hat (psi v) (fun z => w (p.1, z)) p.2 := by
  have sb : ∀ a, hat (psi v) (fun z => w (a, z)) ∈ SymplecticTransfer.SchwartzBruhatSpace n v := fun a =>
    _root_.RankinSelbergTheory.fourier_mem_schwartzBruhat (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) ⟨h.1.comp_continuous (by fun_prop),
      HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun z hz => image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩⟩
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, ?_⟩
  · have e1 := (slice h p.1)
    have e2 := (sb p.1).1.eventually_eq p.2
    have e1' := (continuous_fst.tendsto p).eventually e1
    have e2' := (continuous_snd.tendsto p).eventually e2
    filter_upwards [e1', e2'] with q h1 h2
    have : (fun z => w (q.1, z)) = fun z => w (p.1, z) := funext h1
    simp only [this, h2]
  · have c₁ : IsCompact (Prod.fst '' tsupport w) := h.2.isCompact.image continuous_fst
    obtain ⟨t, ht⟩ := c₁.elim_nhds_subcover (fun a => interior {b | ∀ z, w (b, z) = w (a, z)})
      (fun a _ => interior_mem_nhds.2 (slice h a))
    refine HasCompactSupport.intro (c₁.prod (t.finite_toSet.isCompact_biUnion fun a _ => (sb a).2)) fun p hp => ?_
    by_contra c
    have : ∃ z, w (p.1, z) ≠ 0 := by
      by_contra c'; push Not at c'
      exact c (by simp [c', hat])
    obtain ⟨z, hz⟩ := this
    have m : p.1 ∈ Prod.fst '' tsupport w := ⟨_, subset_tsupport _ hz, rfl⟩
    obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.1 (ht.2 m)
    have e : (fun z => w (p.1, z)) = fun z => w (a, z) := funext (interior_subset hb)
    exact hp ⟨m, Set.mem_iUnion₂.2 ⟨a, ha, subset_tsupport _ (by rw [Function.mem_support, ← e]; exact c)⟩⟩
end slice
theorem locallyConstantCompact_comp_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) {f : B → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f ∘ e) :=
  ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩
theorem hat_c (c : ℂ) (Φ : (Fin n → Fv K v) → ℂ) (y) : hat (psi v) (fun z => c * Φ z) y = c * hat (psi v) Φ y := by
  simp only [hat, mul_assoc, integral_const_mul]
  ring
abbrev LocalSquareMatrix (v : Pl K) (j : ℕ) := Matrix (Fin j) (Fin j) (Fv K v)
abbrev LocalCoordinateSpace (v : Pl K) (j : ℕ) := Fin j → Fv K v
def x0 : ((LocalSquareMatrix v j × LocalCoordinateSpace v j) × LocalCoordinateSpace v j) ≃ₜ X (Fv K v) j where
  toFun z := mk z.1.1 z.1.2 z.2
  invFun p := ((mt p, rw p), cl p)
  left_inv z := rfl
  right_inv := mk_eta
  continuous_toFun := continuous_mk_triple (by fun_prop) (by fun_prop) (by fun_prop)
  continuous_invFun := (cmt.prodMk continuous_rowPart).prodMk ccl
def x1 : ((LocalSquareMatrix v j × LocalCoordinateSpace v j) × LocalCoordinateSpace v j) ≃ₜ ((LocalSquareMatrix v j × LocalCoordinateSpace v j) × LocalCoordinateSpace v j) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def x2 (c : (Fv K v)ˣ) : X (Fv K v) j ≃ₜ ((LocalSquareMatrix v j × LocalCoordinateSpace v j) × LocalCoordinateSpace v j) where
  toFun p := ((mt p, c.val • rw p), c.val • cl p)
  invFun z := mk z.1.1 ((c⁻¹).val • z.1.2) ((c⁻¹).val • z.2)
  left_inv p := by simp [smul_smul, mk_eta]
  right_inv z := by simp [smul_smul, matrixPart_mk_eq, rw_mk, cl_mk]
  continuous_toFun := by
    have a : Continuous fun p : X (Fv K v) j => c.val • rw p := continuous_rowPart.const_smul c.val
    have b : Continuous fun p : X (Fv K v) j => c.val • cl p := ccl.const_smul c.val
    exact (cmt.prodMk a).prodMk b
  continuous_invFun := continuous_mk_triple (by fun_prop) (by fun_prop) (by fun_prop)
theorem locallyConstantCompactSupport_Fl (c : (Fv K v)ˣ) {g : X (Fv K v) j → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalPartialFourier c.val g) := by
  exact locallyConstantCompact_comp_homeomorph (x2 c) (hat_par (locallyConstantCompact_comp_homeomorph x1 (hat_par (locallyConstantCompact_comp_homeomorph x0 h))))
theorem sl {H Z : Type} [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z] {w : H × Z → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) (a : H) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun z => w (a, z) :=
  ⟨h.1.comp_continuous (by fun_prop), HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun z hz =>
    image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩⟩
theorem hat_i {Φ : LocalCoordinateSpace v n → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ Φ) (y : LocalCoordinateSpace v n) :
    Integrable (fun x => Φ x * (psi v (x ⬝ᵥ y) : ℂ)) (SymplecticTransfer.integralVectorHaar n v) := by
  have c0 : Continuous fun x : LocalCoordinateSpace v n => x ⬝ᵥ y := continuous_id.dotProduct continuous_const
  have c1 : Continuous fun x : LocalCoordinateSpace v n => ((psi v (x ⬝ᵥ y) : Circle) : ℂ) :=
    (show Continuous fun z : Circle => (z : ℂ) by first | fun_prop | exact continuous_subtype_val | exact continuous_induced_dom).comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp c0)
  exact (h.1.continuous.mul c1).integrable_of_hasCompactSupport h.2.mul_right
theorem hat_add {Φ Φ' : LocalCoordinateSpace v n → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ Φ) (h' : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ Φ') (y : LocalCoordinateSpace v n) :
    hat (psi v) (fun z => Φ z + Φ' z) y = hat (psi v) Φ y + hat (psi v) Φ' y := by
  simp only [hat, add_mul]
  rw [integral_add (hat_i h y) (hat_i h' y), mul_add]
theorem Fl_map_add (c : (Fv K v)ˣ) {g g' : X (Fv K v) j → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (h' : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g') :
    LocalPartialFourier c.val (g + g') = LocalPartialFourier c.val g + LocalPartialFourier c.val g' := by
  funext p
  simp only [LocalPartialFourier, Pi.add_apply]
  have e : (fun y => hat (psi v) (fun y' => g (mk (mt p) y y') + g' (mk (mt p) y y')) (c.val • rw p)) =
      fun y => hat (psi v) (fun y' => g (mk (mt p) y y')) (c.val • rw p) +
        hat (psi v) (fun y' => g' (mk (mt p) y y')) (c.val • rw p) :=
    funext fun y => hat_add (sl (locallyConstantCompact_comp_homeomorph x0 h) (mt p, y)) (sl (locallyConstantCompact_comp_homeomorph x0 h') (mt p, y)) _
  rw [e]
  exact hat_add (sl (locallyConstantCompact_comp_homeomorph x1 (hat_par (locallyConstantCompact_comp_homeomorph x0 h))) (mt p, c.val • rw p))
    (sl (locallyConstantCompact_comp_homeomorph x1 (hat_par (locallyConstantCompact_comp_homeomorph x0 h'))) (mt p, c.val • rw p)) _
theorem Fl_map_smul (c : Fv K v) (κ : ℂ) (g : X (Fv K v) j → ℂ) : LocalPartialFourier c (κ • g) = κ • LocalPartialFourier c g := by
  funext p
  simp only [LocalPartialFourier, Pi.smul_apply, smul_eq_mul, hat_c]
theorem Fl_map_sub (c : (Fv K v)ˣ) {g g' : X (Fv K v) j → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (h' : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g') :
    LocalPartialFourier c.val (g - g') = LocalPartialFourier c.val g - LocalPartialFourier c.val g' := by
  rw [eq_sub_iff_add_eq, ← Fl_map_add c (locallyConstantCompact_sub h h') h', sub_add_cancel]
theorem invertibleSupport_localPartialFourier (c : Fv K v) {g : X (Fv K v) j → ℂ} (h : Inv g) : Inv (LocalPartialFourier c g) := fun p hp => by
  by_contra n
  have z : ∀ y y', g (mk (mt p) y y') = 0 := fun y y' => by
    by_contra m
    exact h _ m n
  exact hp (by simp [LocalPartialFourier, z, hat])
theorem hat_vec (a : GLv (Fin n) v) (Φ : LocalCoordinateSpace v n → ℂ) (y : LocalCoordinateSpace v n) :
    hat (psi v) (fun x => Φ (x ᵥ* a.val)) y = ((‖a.val.det‖⁻¹ : ℝ) : ℂ) * hat (psi v) Φ ((a⁻¹).val *ᵥ y) := by
  have := SymplecticTransfer.vec_integral_vecMul (SymplecticTransfer.integralVectorHaar n v) a (fun z => Φ z * (psi v (z ⬝ᵥ ((a⁻¹).val *ᵥ y)) : ℂ))
  have e : ∀ x : LocalCoordinateSpace v n, (x ᵥ* a.val) ⬝ᵥ ((a⁻¹).val *ᵥ y) = x ⬝ᵥ y := fun x => by
    rw [dotProduct_mulVec, vecMul_vecMul, val_inv, vecMul_one]
  simp only [e] at this
  simp only [hat]
  rw [this]
  ring
theorem hat_mv (a : GLv (Fin n) v) (Φ : LocalCoordinateSpace v n → ℂ) (y : LocalCoordinateSpace v n) :
    hat (psi v) (fun x => Φ (a.val *ᵥ x)) y = ((‖a.val.det‖⁻¹ : ℝ) : ℂ) * hat (psi v) Φ (y ᵥ* (a⁻¹).val) := by
  have h := hat_vec (inverseTransposeLocal a⁻¹) Φ y
  have e1 : (inverseTransposeLocal a⁻¹).val = a.valᵀ := by simp [inverseTransposeLocal]
  have e2 : ((inverseTransposeLocal a⁻¹)⁻¹).val = (a⁻¹).valᵀ := rfl
  rw [e2, e1, det_transpose, mulVec_transpose] at h
  simpa only [vecMul_transpose] using h
theorem norm_det_inv (x : GLv (Fin j) v) : ‖(x⁻¹).val.det‖ = ‖x.val.det‖⁻¹ := by
  have : (x⁻¹).val.det * x.val.det = 1 := by rw [← det_mul, inv_val, det_one]
  have h : ‖(x⁻¹).val.det‖ * ‖x.val.det‖ = 1 := by rw [← norm_mul, this, norm_one]
  exact eq_inv_of_mul_eq_one_left h
theorem Fl_comp_act (c : Fv K v) (x : GLv (Fin j) v) (q : X (Fv K v) j → ℂ) (p : X (Fv K v) j) :
    LocalPartialFourier c (fun p => q (act x p)) p = LocalPartialFourier c q (act x p) := by
  have n0 : ‖x.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (RegularOrbitalIntegrals.det_ne x)
  let γ' := mt (act x p)
  let I : LocalCoordinateSpace v j → ℂ := fun y => hat (psi v) (fun z => q (mk γ' y z)) (c • (rw p ᵥ* x.val))
  have e1 : ∀ y, hat (psi v) (fun y' => q (act x (mk (mt p) y y'))) (c • rw p) =
      ((‖(x⁻¹).val.det‖⁻¹ : ℝ) : ℂ) * I (y ᵥ* x.val) := fun y => by
    have h := hat_mv x⁻¹ (fun z => q (mk γ' (y ᵥ* x.val) z)) (c • rw p)
    rw [inv_inv, smul_vecMul] at h
    exact h
  have e2 : LocalPartialFourier c (fun p => q (act x p)) p = hat (psi v) (fun y => ((‖(x⁻¹).val.det‖⁻¹ : ℝ) : ℂ) * I (y ᵥ* x.val)) (c • cl p) := by
    simp only [LocalPartialFourier]
    exact congrArg (fun f => hat (psi v) f (c • cl p)) (funext e1)
  rw [e2, hat_c, hat_vec, mulVec_smul, ← mul_assoc, norm_det_inv, inv_inv]
  have e3 : ((‖x.val.det‖ : ℝ) : ℂ) * ((‖x.val.det‖⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ n0, Complex.ofReal_one]
  rw [e3, one_mul]
  rfl
end FreeActionSection
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace FreeActionSection
open RowColumnOrbits (CyclicRowMatrix₂ RowMatrixUnit rowMatrix_act matrixPart_mk_eq rw_mk cl_mk mk_eta inv_val val_inv)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem lcc_add_of_t2 {Z : Type} [TopologicalSpace Z] [T2Space Z] {f f' : Z → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (h' : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f') : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f + f') :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem lcc_smul_of_t2 {Z : Type} [TopologicalSpace Z] [T2Space Z] (κ : ℂ) {f : Z → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (κ • f) :=
  ⟨h.1.comp (κ • ·), h.2.comp_left (g := (κ • ·)) (smul_zero κ)⟩
abbrev Sp (C : UnitaryIdeleCharacterPair K) (v : Pl K) (j : ℕ) : Set (X (Fv K v) j → ℂ) := {f | ∃ x q, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q ∧ f = fun p => localDetCharacterRatio C x * q (act x p) - q p}
theorem localPartialFourier_mem_span (C : UnitaryIdeleCharacterPair K) (c : (Fv K v)ˣ) {f : X (Fv K v) j → ℂ} (hf : f ∈ Submodule.span ℂ (Sp C v j)) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f ∧ LocalPartialFourier c.val f ∈ Submodule.span ℂ (Sp C v j) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨x, q, hq, rfl⟩ := h
    have l1 : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (localDetCharacterRatio C x • fun p => q (act x p)) := lcc_smul_of_t2 _ (locConstCompactSupport_comp_action LocalGLActionOnTriples x hq)
    have e : (fun p => localDetCharacterRatio C x * q (act x p) - q p) = (localDetCharacterRatio C x • fun p => q (act x p)) - q := rfl
    rw [e]
    refine ⟨locallyConstantCompact_sub l1 hq, Submodule.subset_span ⟨x, LocalPartialFourier c.val q, locallyConstantCompactSupport_Fl c hq, ?_⟩⟩
    rw [Fl_map_sub c l1 hq, Fl_map_smul]
    funext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fl_comp_act]
  | zero =>
    have : LocalPartialFourier c.val (0 : X (Fv K v) j → ℂ) = 0 := by simpa using Fl_map_smul c.val 0 (0 : X (Fv K v) j → ℂ)
    rw [this]
    exact ⟨lcc_zero_fun, zero_mem _⟩
  | add f f' _ _ h h' =>
    rw [Fl_map_add c h.1 h'.1]
    exact ⟨lcc_add_of_t2 h.1 h'.1, add_mem h.2 h'.2⟩
  | smul a f _ h =>
    rw [Fl_map_smul]
    exact ⟨lcc_smul_of_t2 a h.1, Submodule.smul_mem _ _ h.2⟩
theorem muv_dual_eq (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : localDetCharacterRatio C.dual x = localDetCharacterRatio C x := by
  simp [localDetCharacterRatio, UnitaryIdeleCharacterPair.dual, div_eq_mul_inv, mul_comm]
def MatrixInversionInvolution (p : X (Fv K v) j) : X (Fv K v) j := mk (mt p)⁻¹ (rw p) (cl p)
theorem continuous_det_mt : Continuous fun p : X (Fv K v) j => (mt p).det := cmt.matrix_det
theorem det_act (x : GLv (Fin j) v) (p : X (Fv K v) j) : (mt (act x p)).det = (mt p).det := by
  show ((x⁻¹).val * mt p * x.val).det = _
  have : (x⁻¹).val.det * x.val.det = 1 := by rw [← det_mul, inv_val, det_one]
  rw [det_mul, det_mul]
  linear_combination (mt p).det * this
theorem J_act (x : GLv (Fin j) v) (p : X (Fv K v) j) : MatrixInversionInvolution (act x p) = act x (MatrixInversionInvolution p) := by
  show mk ((x⁻¹).val * mt p * x.val)⁻¹ _ _ = mk ((x⁻¹).val * (mt p)⁻¹ * x.val) _ _
  congr 1
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.coe_units_inv x, ← Matrix.coe_units_inv x⁻¹, inv_inv, Matrix.mul_assoc]
theorem J_J {p : X (Fv K v) j} (h : (mt p).det ≠ 0) : MatrixInversionInvolution (MatrixInversionInvolution p) = p := by
  show mk ((mt p)⁻¹)⁻¹ (rw p) (cl p) = p
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 h), mk_eta]
theorem J_det (p : X (Fv K v) j) : (mt (MatrixInversionInvolution p)).det = (mt p).det⁻¹ := by
  show ((mt p)⁻¹).det = _
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
theorem J_c : ContinuousOn (MatrixInversionInvolution (v := v) (j := j)) {p | (mt p).det ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {p | (mt p).det ≠ 0} (MatrixInversionInvolution (v := v) (j := j)) =
      fun p => mk (((mt p.1).det)⁻¹ • (mt p.1).adjugate) (rw p.1) (cl p.1) := funext fun p => by
    show mk (mt p.1)⁻¹ _ _ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  have cs := continuous_subtype_val (p := fun p : X (Fv K v) j => p ∈ {p | (mt p).det ≠ 0})
  exact continuous_mk_triple (((continuous_det_mt.comp cs).inv₀ fun p => p.2).smul (cmt.comp cs).matrix_adjugate) (continuous_rowPart.comp cs) (ccl.comp cs)
theorem fin_vals {g : X (Fv K v) j → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (hi : Inv g) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 < t) ∧ ∀ p, g p ≠ 0 → ‖(mt p).det‖ ∈ T := by
  obtain ⟨t, ht, hc⟩ := (supp_cpt h).elim_nhds_subcover (fun p => {p' | ‖(mt p').det‖ = ‖(mt p).det‖}) fun p hp => by
    have n : ‖(mt p).det‖ ≠ 0 := norm_ne_zero_iff.2 (hi p hp)
    have o := (IsUltrametricDist.isOpen_sphere (x := (0 : Fv K v)) n).preimage (continuous_det_mt (v := v) (j := j))
    filter_upwards [o.mem_nhds (x := p) (by simp)] with y hy
    simpa using hy
  refine ⟨t.image fun p => ‖(mt p).det‖, fun s hs => ?_, fun p hp => ?_⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 hs
    exact norm_pos_iff.2 (hi p (ht p m))
  · obtain ⟨q, m, e⟩ := Set.mem_iUnion₂.1 (hc hp)
    exact Finset.mem_image.2 ⟨q, m, e.symm⟩
def DetNormLevelSet (T : Finset ℝ) : Set (X (Fv K v) j) := {p | ‖(mt p).det‖ ∈ T}
theorem isClopen_detNormLevelSet {T : Finset ℝ} (hT : ∀ t ∈ T, 0 < t) : IsClopen (DetNormLevelSet T : Set (X (Fv K v) j)) := by
  have e : (DetNormLevelSet T : Set (X (Fv K v) j)) = ⋃ t ∈ T, (fun p : X (Fv K v) j => (mt p).det) ⁻¹' Metric.sphere 0 t := by
    ext p; simp [DetNormLevelSet]
  rw [e]
  exact ⟨isClosed_biUnion_finset fun t _ => Metric.isClosed_sphere.preimage continuous_det_mt,
    isOpen_biUnion fun t ht => (IsUltrametricDist.isOpen_sphere (x := (0 : Fv K v)) (hT t ht).ne').preimage continuous_det_mt⟩
def ct (T : Finset ℝ) (q : X (Fv K v) j → ℂ) (p : X (Fv K v) j) : ℂ := (if p ∈ DetNormLevelSet T then 1 else 0) * q p
theorem lcc_ct_of_pos {T : Finset ℝ} (hT : ∀ t ∈ T, 0 < t) {q : X (Fv K v) j → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (ct T q) := by
  have hE := isClopen_detNormLevelSet (v := v) (j := j) hT
  have l : IsLocallyConstant fun p : X (Fv K v) j => if p ∈ DetNormLevelSet T then (1 : ℂ) else 0 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    by_cases m : x ∈ (DetNormLevelSet T : Set (X (Fv K v) j))
    · filter_upwards [hE.isOpen.mem_nhds m] with y hy
      simp [m, hy]
    · filter_upwards [hE.compl.isOpen.mem_nhds m] with y hy
      simp [m, show y ∉ (DetNormLevelSet T : Set (X (Fv K v) j)) from hy]
  exact ⟨l.mul h.1, h.2.mul_left⟩
theorem ct_inv {T : Finset ℝ} (hT : ∀ t ∈ T, 0 < t) (q : X (Fv K v) j → ℂ) : Inv (ct T q) := fun p hp => by
  have m : p ∈ (DetNormLevelSet T : Set (X (Fv K v) j)) := by
    by_contra n
    exact hp (by simp [ct, n])
  exact norm_pos_iff.1 (hT _ m)
theorem locallyConstantCompactSupport_io {f : X (Fv K v) j → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (hi : Inv f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (io f) := by
  obtain ⟨T, T0, T1⟩ := fin_vals h hi
  have T0' : ∀ t ∈ T.image (·⁻¹), 0 < t := fun t ht => by
    obtain ⟨s, m, rfl⟩ := Finset.mem_image.1 ht
    exact inv_pos.2 (T0 s m)
  have hB := isClopen_detNormLevelSet (v := v) (j := j) T0'
  have hD : IsOpen {p : X (Fv K v) j | (mt p).det ≠ 0} := isOpen_ne_fun continuous_det_mt continuous_const
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, ?_⟩
  · by_cases d : (mt p).det = 0
    · have m : p ∉ (DetNormLevelSet (T.image (·⁻¹)) : Set (X (Fv K v) j)) := fun m => by
        have := T0' _ m
        simp [d] at this
      filter_upwards [hB.compl.isOpen.mem_nhds m] with y hy
      have z : ∀ y, y ∉ (DetNormLevelSet (T.image (·⁻¹)) : Set (X (Fv K v) j)) → io f y = 0 := fun y hy => by
        by_contra n
        by_cases dy : (mt y).det = 0
        · exact n (by simp [io, dy])
        · have n' : f (MatrixInversionInvolution y) ≠ 0 := fun z => n (by simp only [io]; rw [if_pos dy]; exact z)
          have a := T1 _ n'
          rw [J_det, norm_inv] at a
          exact hy (Finset.mem_image.2 ⟨_, a, inv_inv _⟩)
      rw [z y hy, z p m]
    · have e1 := (J_c.continuousAt (hD.mem_nhds d)).tendsto.eventually (h.1.eventually_eq (MatrixInversionInvolution p))
      filter_upwards [hD.mem_nhds d, e1] with y h1 h2
      have h1' : (mt y).det ≠ 0 := h1
      simp only [io]
      rw [if_pos h1', if_pos d]
      exact h2
  · refine HasCompactSupport.intro ((supp_cpt h).image_of_continuousOn (J_c.mono fun p hp => hi p hp)) fun x hx => ?_
    by_contra n
    by_cases dy : (mt x).det = 0
    · exact n (by simp [io, dy])
    · have n' : f (MatrixInversionInvolution x) ≠ 0 := fun z => n (by simp only [io]; rw [if_pos dy]; exact z)
      exact hx ⟨MatrixInversionInvolution x, n', J_J dy⟩
theorem io_ct_mem_span_dual (C : UnitaryIdeleCharacterPair K) {T : Finset ℝ} (hT : ∀ t ∈ T, 0 < t) {f : X (Fv K v) j → ℂ} (hf : f ∈ Submodule.span ℂ (Sp C v j)) :
    io (ct T f) ∈ Submodule.span ℂ (Sp C.dual v j) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨x, q, hq, rfl⟩ := h
    refine Submodule.subset_span ⟨x, io (ct T q), locallyConstantCompactSupport_io (lcc_ct_of_pos hT hq) (ct_inv hT q), ?_⟩
    funext p
    rw [muv_dual_eq]
    by_cases d : (mt p).det = 0
    · simp [io, det_act, d]
    · have m : act x (MatrixInversionInvolution p) ∈ (DetNormLevelSet T : Set (X (Fv K v) j)) ↔ MatrixInversionInvolution p ∈ (DetNormLevelSet T : Set (X (Fv K v) j)) := by
        simp only [DetNormLevelSet, Set.mem_ofPred_eq, det_act]
      have e1 : ∀ g : X (Fv K v) j → ℂ, io g p = g (MatrixInversionInvolution p) := fun g => by simp only [io]; rw [if_pos d]; rfl
      have e2 : ∀ g : X (Fv K v) j → ℂ, io g (act x p) = g (act x (MatrixInversionInvolution p)) := fun g => by
        simp only [io]
        rw [if_pos (by rw [det_act]; exact d), ← J_act]; rfl
      rw [e1, e2, e1]
      by_cases c : MatrixInversionInvolution p ∈ (DetNormLevelSet T : Set (X (Fv K v) j))
      · simp [ct, c, m.2 c, J_act]
      · have c' : act x (MatrixInversionInvolution p) ∉ (DetNormLevelSet T : Set (X (Fv K v) j)) := fun z => c (m.1 z)
        simp [ct, c, c', J_act]
  | zero =>
    have : io (ct T (0 : X (Fv K v) j → ℂ)) = 0 := by
      funext p; simp [io, ct]
    rw [this]; exact zero_mem _
  | add f f' _ _ h h' =>
    have : io (ct T (f + f')) = io (ct T f) + io (ct T f') := by
      funext p
      simp only [io, ct, Pi.add_apply]
      split_ifs <;> simp
    rw [this]; exact add_mem h h'
  | smul a f _ h =>
    have : io (ct T (a • f)) = a • io (ct T f) := by
      funext p
      simp only [io, ct, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [this]; exact Submodule.smul_mem _ _ h
theorem io_sub_io_eq_io_ct {g g' : X (Fv K v) j → ℂ} {T : Finset ℝ} (h : ∀ p, g p ≠ 0 → ‖(mt p).det‖ ∈ T)
    (h' : ∀ p, g' p ≠ 0 → ‖(mt p).det‖ ∈ T) : io g - io g' = io (ct T (g - g')) := by
  funext p
  simp only [Pi.sub_apply, io, ct]
  by_cases d : (mt p).det = 0
  · simp [d]
  rw [if_pos d, if_pos d, if_pos d]
  by_cases c : mk (mt p)⁻¹ (rw p) (cl p) ∈ (DetNormLevelSet T : Set (X (Fv K v) j))
  · simp [c]
  · have z : ∀ f : X (Fv K v) j → ℂ, (∀ p, f p ≠ 0 → ‖(mt p).det‖ ∈ T) → f (mk (mt p)⁻¹ (rw p) (cl p)) = 0 := fun f hf => by
      by_contra n
      exact c (hf _ n)
    simp [c, z g h, z g' h']
end FreeActionSection
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection
theorem regularSupportOrbitalEquivalence₂ : RegularSupportOrbitalEquivalence := by
  intro K _ _ v j C g hg hs hz
  refine ⟨hg, lcc_zero_fun, ?_⟩
  rw [sub_zero]
  exact reg_span LocalGLActionOnTriples SimpleTraceFormula.Iw.localGL_locallyProfinite (hK v j) (muH C) SymplecticTransfer.integralGLSubgroup_open (fun _ h => muHom_eq_one_of_mem_integralGL C h) hg hs hz
theorem eqM (hR : RegularSupportOrbitalEquivalence) : MonomialEquality := by
  intro K _ _ v j C ρ L A κ g g' hL hg hg'
  have hsup : ∀ {f : X (Fv K v) j → ℂ}, IsMonomialOnShell C ρ L A κ f → ∀ p, f p ≠ 0 → Reg p := fun hf p hp => by
    obtain ⟨l, a, x, h, rfl⟩ := hf.2.1 p hp
    exact (RegularOrbitalIntegrals.reg_act x _).2 (reg_nrm a fun i i' e => hL.1 (by rw [← (h i).1, ← (h i').1, e]))
  have lc : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g - g') := locallyConstantCompact_sub hg.1 hg'.1
  have hr := hR K v j C (g - g') lc (fun p hp => by
    by_cases h : g p = 0
    · exact hsup hg' p fun h' => hp (by simp [h, h'])
    · exact hsup hg p h) (fun p hp => by
    have i1 := orb_int LocalGLActionOnTriples (hK v j) (muH C) (continuous_muHom C) hg.1 (hsup hg) hp
    have i2 := orb_int LocalGLActionOnTriples (hK v j) (muH C) (continuous_muHom C) hg'.1 (hsup hg') hp
    have e : localOrbitalIntegral C (hK v j) (g - g') p = localOrbitalIntegral C (hK v j) g p - localOrbitalIntegral C (hK v j) g' p := by
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_sub i1 i2)
      simp only [Pi.sub_apply, sub_mul]
    rw [e]
    by_cases hex : ∃ l a x, IsInNormShell L A l a ∧ p = act x (nrm l a)
    · obtain ⟨l, a, x, h, rfl⟩ := hex
      have e2 : ∀ f, localOrbitalIntegral C (hK v j) f (act x (nrm l a)) = (muH C x)⁻¹ * localOrbitalIntegral C (hK v j) f (nrm l a) :=
        fun f => orb_act LocalGLActionOnTriples (hK v j) (muH C) f x _
      rw [e2, e2, hg.2.2 l a h, hg'.2.2 l a h, sub_self]
    · have z : ∀ f : X (Fv K v) j → ℂ, IsMonomialOnShell C ρ L A κ f → localOrbitalIntegral C (hK v j) f p = 0 := fun f hf => by
        have : ∀ x, f (act x p) = 0 := fun x => by
          by_contra n
          obtain ⟨l, a, y, h, e⟩ := hf.2.1 _ n
          refine hex ⟨l, a, y * x⁻¹, h, ?_⟩
          rw [← RegularOrbitalIntegrals.act_act, ← e, RegularOrbitalIntegrals.act_act, mul_inv_cancel, RegularOrbitalIntegrals.act_one]
        simp [localOrbitalIntegral, this]
      rw [z g hg, z g' hg', sub_zero])
  exact ⟨hg.1, hg'.1, by simpa using hr.2.2⟩
theorem flE : FlE := by
  intro K _ _ v j C g g'
  refine ⟨fun h => ⟨⟨h, h, by simp⟩, fun c => ⟨locallyConstantCompactSupport_Fl c h, invertibleSupport_localPartialFourier _, fun κ => Fl_map_smul _ κ g⟩⟩, fun h => ?_⟩
  obtain ⟨lg, lg', hs⟩ := h
  refine ⟨⟨lg', lg, by rw [← neg_sub]; exact neg_mem hs⟩, fun g'' h' => ⟨lg, h'.2.1, ?_⟩,
    fun κ => ⟨lcc_smul_of_t2 κ lg, lcc_smul_of_t2 κ lg', by rw [← smul_sub]; exact Submodule.smul_mem _ _ hs⟩,
    fun c => ⟨locallyConstantCompactSupport_Fl c lg, locallyConstantCompactSupport_Fl c lg', by rw [← Fl_map_sub c lg lg']; exact (localPartialFourier_mem_span C c hs).2⟩, fun i i' => ?_⟩
  · have := add_mem hs h'.2.2
    rwa [sub_add_sub_cancel] at this
  · obtain ⟨T1, a1, b1⟩ := fin_vals lg i
    obtain ⟨T2, a2, b2⟩ := fin_vals lg' i'
    have hT : ∀ t ∈ T1 ∪ T2, 0 < t := fun t ht => (Finset.mem_union.1 ht).elim (a1 t) (a2 t)
    refine ⟨locallyConstantCompactSupport_io lg i, locallyConstantCompactSupport_io lg' i', ?_⟩
    rw [io_sub_io_eq_io_ct (T := T1 ∪ T2) (fun p hp => Finset.mem_union_left _ (b1 p hp)) fun p hp => Finset.mem_union_right _ (b2 p hp)]
    exact io_ct_mem_span_dual C hT hs
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescentPointSupport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext d1_act d2_act d1_borderedPoint d2_borderedPoint)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
section gen
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]
theorem spt {f : A → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsCompact (Function.support f) := by
  have e : Function.support f = (f ⁻¹' {0})ᶜ := by ext x; simp
  have : tsupport f = Function.support f := by
    have c : IsClosed (Function.support f) := e ▸ (h.1.isClopen_fiber (0 : ℂ)).compl.1
    exact c.closure_eq
  exact this ▸ h.2.isCompact
theorem locConstCompactSupport_of_isCompact {f : A → ℂ} (h : IsLocallyConstant f) {W : Set A} (hW : IsCompact W) (e : ∀ x, f x ≠ 0 → x ∈ W) : IsLocallyConstantCompactSupport₂ f :=
  ⟨h, HasCompactSupport.intro hW fun x hx => by_contra fun c => hx (e x c)⟩
theorem locallyConstantCompact_comp_of_retraction {f : B → ℂ} (h : IsLocallyConstantCompactSupport₂ f) {e : A → B} (he : Continuous e) (r : B → A)
    (hr : ContinuousOn r (Function.support f)) (hi : ∀ x, f (e x) ≠ 0 → r (e x) = x) : IsLocallyConstantCompactSupport₂ fun x => f (e x) :=
  locConstCompactSupport_of_isCompact (h.1.comp_continuous he) ((spt h).image_of_continuousOn hr) fun x hx => ⟨e x, hx, hi x hx⟩
theorem locallyConstantCompact_locallyConstant_mul {f g : A → ℂ} (hg : IsLocallyConstant g) (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ fun x => g x * f x :=
  ⟨hg.mul h.1, h.2.mul_left⟩
theorem lc_ind {N : Set A} (h : IsClopen N) : IsLocallyConstant fun c => if c ∈ N then (1 : ℂ) else 0 :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases c : x ∈ N
    · filter_upwards [h.2.mem_nhds c] with y hy
      simp [hy, c]
    · filter_upwards [h.1.isOpen_compl.mem_nhds c] with y hy
      have : y ∉ N := hy
      simp [c, this]
theorem ex_co [LocallyCompactSpace A] [TotallyDisconnectedSpace A] {x : A} {U : Set A} (hU : U ∈ 𝓝 x) :
    ∃ N, IsCompact N ∧ IsOpen N ∧ x ∈ N ∧ N ⊆ U := by
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
  obtain ⟨N, hN, hxN, hNC⟩ := (loc_compact_Haus_tot_disc_of_zero_dim (H := A)).mem_nhds_iff.1 hC
  exact ⟨N, hCc.of_isClosed_subset hN.1 hNC, hN.2, hxN, hNC.trans hCU⟩
theorem disj {α : Type} (t : Finset α) (U : α → Set A) (hc : ∀ a, IsCompact (U a)) (ho : ∀ a, IsOpen (U a)) :
    ∃ B : α → Set A, (∀ a, IsCompact (B a) ∧ IsOpen (B a) ∧ B a ⊆ U a) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ b → Disjoint (B a) (B b)) ∧ ∀ x, (∃ a ∈ t, x ∈ U a) → ∃ a ∈ t, x ∈ B a := by
  induction t using Finset.induction_on with
  | empty => exact ⟨U, fun a => ⟨hc a, ho a, subset_rfl⟩, by simp, by simp⟩
  | insert a t ha ih =>
    obtain ⟨B, h1, h2, h3⟩ := ih
    refine ⟨fun d => if d = a then U a else B d \ U a, fun d => ?_, fun d hd e he n => ?_, fun x ⟨d, hd, hx⟩ => ?_⟩
    · by_cases c : d = a
      · simp only [c, if_true]; exact ⟨hc a, ho a, subset_rfl⟩
      · simp only [c, if_false]
        exact ⟨(h1 d).1.diff (ho a), (h1 d).2.1.sdiff (hc a).isClosed, Set.sdiff_subset.trans (h1 d).2.2⟩
    · by_cases c : d = a
      · have c' : e ≠ a := fun q => n (c.trans q.symm)
        simp only [c, c', if_true, if_false]
        exact Set.disjoint_sdiff_right
      · by_cases c' : e = a
        · simp only [c, c', if_true, if_false]
          exact Set.disjoint_sdiff_left
        · simp only [c, c', if_false]
          exact (h2 d (Finset.mem_of_mem_insert_of_ne hd c) e (Finset.mem_of_mem_insert_of_ne he c') n).mono
            Set.sdiff_subset Set.sdiff_subset
    · by_cases m : x ∈ U a
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa using m⟩
      · obtain ⟨e, he, hx'⟩ := h3 x ⟨d, (Finset.mem_insert.1 hd).resolve_left (fun q => m (q ▸ hx)), hx⟩
        refine ⟨e, Finset.mem_insert_of_mem he, ?_⟩
        have : e ≠ a := fun q => ha (q ▸ he)
        simp only [this, if_false]; exact ⟨hx', m⟩
end gen
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem oe : IsOpenEmbedding (Units.val : (Fv K v)ˣ → Fv K v) := by
  refine ⟨Units.isEmbedding_val₀, ?_⟩
  have : Set.range (Units.val : (Fv K v)ˣ → Fv K v) = {0}ᶜ := by
    ext x; exact ⟨by rintro ⟨u, rfl⟩; exact u.ne_zero, fun h => ⟨Units.mk0 x h, rfl⟩⟩
  rw [this]; exact isOpen_compl_singleton
instance : LocallyCompactSpace (Fv K v)ˣ := oe.locallyCompactSpace
instance : TotallyDisconnectedSpace (Fv K v)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
  (isTotallyDisconnected_of_totallyDisconnectedSpace (Units.val '' s) (Units.val '' s) subset_rfl
    (hs.image _ Units.continuous_val.continuousOn) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
def UnitOrOne (x : Fv K v) : (Fv K v)ˣ := if h : x ≠ 0 then Units.mk0 x h else 1
theorem unitOrOne_val (a : (Fv K v)ˣ) : UnitOrOne a.val = a := by simp [UnitOrOne]
theorem val_unitOrOne {x : Fv K v} (h : x ≠ 0) : (UnitOrOne x).val = x := by simp [UnitOrOne, h]
theorem cUu {T : Type} [TopologicalSpace T] {f : T → Fv K v} {S : Set T} (hf : Continuous f) (h : ∀ t ∈ S, f t ≠ 0) :
    ContinuousOn (fun t => UnitOrOne (f t)) S :=
  (Units.isEmbedding_val₀.continuousOn_iff).2 (hf.continuousOn.congr fun t ht => val_unitOrOne (h t ht))
theorem norm_ev (a : (Fv K v)ˣ) : ∀ᶠ x : (Fv K v)ˣ in 𝓝 a, ‖x.val‖ = ‖a.val‖ := by
  have c : Continuous fun x : (Fv K v)ˣ => ‖x.val - a.val‖ := by
    have := Units.continuous_val (M := Fv K v); fun_prop
  have n : 0 < ‖a.val‖ := norm_pos_iff.2 a.ne_zero
  filter_upwards [(c.tendsto a).eventually (gt_mem_nhds (show ‖a.val - a.val‖ < ‖a.val‖ by rw [sub_self, norm_zero]; exact n))] with x hx
  have hx' : ‖x.val - a.val‖ < ‖a.val‖ := hx
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a.val) (y := x.val - a.val) hx'.ne'
  rw [add_sub_cancel] at this
  rw [this, max_eq_left hx'.le]
def VectorScaling (c : (Fv K v)ˣ) (p : X (Fv K v) j) : X (Fv K v) j := mk (mt p) (c.val • rw p) (c.val • cl p)
theorem localPartialFourier_unit (c : (Fv K v)ˣ) (G : X (Fv K v) j → ℂ) (p) : LocalPartialFourier c.val G p = LocalPartialFourier 1 G (VectorScaling c p) := by
  simp only [LocalPartialFourier, VectorScaling, matrixPart_mk, rw_mk, cl_mk, one_smul]
theorem Tc_inv_Tc (c : (Fv K v)ˣ) (p : X (Fv K v) j) : VectorScaling c⁻¹ (VectorScaling c p) = p := by
  simp [VectorScaling, matrixPart_mk, rw_mk, cl_mk, smul_smul, mk_eta]
theorem cTc : Continuous fun z : (Fv K v)ˣ × X (Fv K v) j => VectorScaling z.1 z.2 := by
  have u := Units.continuous_val (M := Fv K v)
  have a := continuous_rowPart (K := K) (v := v) (j := j)
  have b := ccl (K := K) (v := v) (j := j)
  exact continuous_mk_triple (cmt.comp continuous_snd) (((u.comp continuous_fst)).smul (a.comp continuous_snd))
    (((u.comp continuous_fst)).smul (b.comp continuous_snd))
theorem eventually_Fl_eq {G : X (Fv K v) j → ℂ} (hG : IsLocallyConstantCompactSupport₂ G) (c₀ : (Fv K v)ˣ) : ∀ᶠ c : (Fv K v)ˣ in 𝓝 c₀, LocalPartialFourier c.val G = LocalPartialFourier c₀.val G := by
  have hG' : IsLocallyConstantCompactSupport₂ (LocalPartialFourier 1 G) := by simpa using locallyConstantCompactSupport_Fl (1 : (Fv K v)ˣ) hG
  obtain ⟨N, Nc, No, hN, -⟩ := ex_co (x := c₀) (U := Set.univ) Filter.univ_mem
  have lcN := lc_ind (⟨Nc.isClosed, No⟩ : IsClopen N)
  have f1 : IsLocallyConstantCompactSupport₂ fun z : (Fv K v)ˣ × X (Fv K v) j => (if z.1 ∈ N then (1 : ℂ) else 0) * LocalPartialFourier 1 G z.2 :=
    locConstCompactSupport_of_isCompact ((lcN.comp_continuous continuous_fst).mul (hG'.1.comp_continuous continuous_snd))
      (Nc.prod (spt hG')) fun z hz => by
        refine ⟨by_contra fun c => hz (by simp [c]), right_ne_zero_of_mul hz⟩
  have f2 := locallyConstantCompact_comp_of_retraction f1 (e := fun z : (Fv K v)ˣ × X (Fv K v) j => (z.1, VectorScaling z.1 z.2)) (continuous_fst.prodMk cTc)
    (fun z => (z.1, VectorScaling z.1⁻¹ z.2))
    (continuous_fst.prodMk (cTc.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))).continuousOn
    fun z _ => by simp [Tc_inv_Tc]
  filter_upwards [slice f2 c₀, No.mem_nhds hN] with c h1 h2
  funext p
  have := h1 p
  simpa [localPartialFourier_unit, h2, hN] using this
end CyclicBaseChange.E.DescentPointSupport
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescentPointSupport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext d1_act d2_act d1_borderedPoint d2_borderedPoint)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem continuous_descentPoint_joint : Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) j => yd z.1.1 z.1.2 z.2 := by
  have u := Units.continuous_val (M := Fv K v)
  have f1 : Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) j => z.1.1 := continuous_fst.comp continuous_fst
  have f2 : Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) j => z.1.2 := continuous_snd.comp continuous_fst
  have c1 := u.comp f1
  have c2 := u.comp f2
  have i1 := u.comp (continuous_inv.comp f1)
  have i2 := u.comp (continuous_inv.comp f2)
  have cr : ∀ s, Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) j => rw z.2 s :=
    fun s => (continuous_apply s).comp (continuous_rowPart.comp continuous_snd)
  have cc : ∀ s, Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) j => cl z.2 s :=
    fun s => (continuous_apply s).comp (ccl.comp continuous_snd)
  have cm : ∀ r s, Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) j => mt z.2 r s :=
    fun r s => (cmt.comp continuous_snd).matrix_elem r s
  simp only [yd]
  refine continuous_mk_triple (continuous_matrix fun r s => ?_) continuous_const (continuous_pi fun r => c2.mul continuous_const)
  induction r using Fin.lastCases with
  | last =>
    induction s using Fin.lastCases with
    | last => simp only [of_apply, Fin.lastCases_last]; exact c1.mul i2
    | cast s => simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]; exact cr s
  | cast r =>
    induction s using Fin.lastCases with
    | last => simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]; exact (cc r).mul i2
    | cast s => simp only [of_apply, Fin.lastCases_castSucc]; exact (cm r s).add (((cc r).mul (cr s)).mul i1)
def qq (t u : Fv K v) (P : X (Fv K v) (j + 1)) : X (Fv K v) j :=
  mk (of fun r s => mt P r.castSucc s.castSucc - mt P r.castSucc (Fin.last j) * u * mt P (Fin.last j) s.castSucc * t)
    (fun s => mt P (Fin.last j) s.castSucc) (fun r => mt P r.castSucc (Fin.last j) * u)
theorem qq_yd_eq_self (a b : (Fv K v)ˣ) (p : X (Fv K v) j) : qq (a⁻¹).val b.val (yd a b p) = p := by
  have e1 : ∀ r s, mt (yd a b p) r.castSucc s.castSucc = mt p r s + cl p r * rw p s * (a⁻¹).val := fun r s => by
    simp [yd, mt, mk]
  have e2 : ∀ r, mt (yd a b p) r.castSucc (Fin.last j) = cl p r * (b⁻¹).val := fun r => by simp [yd, mt, mk]
  have e3 : ∀ s, mt (yd a b p) (Fin.last j) s.castSucc = rw p s := fun s => by simp [yd, mt, mk]
  have hb : ∀ r, cl p r * (b⁻¹).val * b.val = cl p r := fun r => by rw [mul_assoc, Units.inv_mul, mul_one]
  refine x_ext ?_ ?_ ?_
  · refine Matrix.ext fun r s => ?_
    simp only [qq, matrixPart_mk, of_apply, e1, e2, e3, hb]
    exact add_sub_cancel_right _ _
  · funext s; simp only [qq, rw_mk, e3]
  · funext r; simp only [qq, cl_mk, e2, hb]
theorem continuous_descentProjection_joint : Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) (j + 1) => qq (z.1.1⁻¹).val z.1.2.val z.2 := by
  have u := Units.continuous_val (M := Fv K v)
  have f1 : Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) (j + 1) => z.1.1 := continuous_fst.comp continuous_fst
  have f2 : Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) (j + 1) => z.1.2 := continuous_snd.comp continuous_fst
  have c2 := u.comp f2
  have i1 := u.comp (continuous_inv.comp f1)
  have cm : ∀ r s, Continuous fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) (j + 1) => mt z.2 r s :=
    fun r s => (cmt.comp continuous_snd).matrix_elem r s
  simp only [qq]
  exact continuous_mk_triple (continuous_matrix fun r s => (cm _ _).sub ((((cm _ _).mul c2).mul (cm _ _)).mul i1))
    (continuous_pi fun s => cm _ _) (continuous_pi fun r => (cm _ _).mul c2)
theorem cd1 : Continuous (d1 : X (Fv K v) j → Fv K v) := continuous_rowPart.dotProduct (cmt.matrix_mulVec ccl)
theorem cd2 : Continuous (d2 : X (Fv K v) j → Fv K v) := continuous_rowPart.dotProduct ccl
theorem nz {h : X (Fv K v) (j + 1) → ℂ} (hN : IsInvariantOnDescentOrbits Set.univ h) {p} (hp : h p ≠ 0) : d1 p ≠ 0 ∧ d2 p ≠ 0 := by
  obtain ⟨k, -, d, -, q, rfl⟩ := hN.2.2.2 p hp
  rw [d1_act, d2_act, d1_borderedPoint, d2_borderedPoint]
  exact ⟨d.1.ne_zero, d.2.ne_zero⟩
def InvariantUnitPair (p : X (Fv K v) j) : (Fv K v)ˣ × (Fv K v)ˣ := (UnitOrOne (d1 p), UnitOrOne (d2 p))
theorem cPr {h : X (Fv K v) (j + 1) → ℂ} (hN : IsInvariantOnDescentOrbits Set.univ h) : ContinuousOn InvariantUnitPair (Function.support h) :=
  (cUu cd1 fun _ hp => (nz hN hp).1).prodMk (cUu cd2 fun _ hp => (nz hN hp).2)
theorem locConstCompactSupport_comp_descentPoint {h : X (Fv K v) (j + 1) → ℂ} (hN : IsInvariantOnDescentOrbits Set.univ h) :
    IsLocallyConstantCompactSupport₂ fun z : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) j => h (yd z.1.1 z.1.2 z.2) := by
  have c : Continuous fun y : ((Fv K v)ˣ × (Fv K v)ˣ) × X (Fv K v) (j + 1) => (y.1, qq (y.1.1⁻¹).val y.1.2.val y.2) :=
    continuous_fst.prodMk continuous_descentProjection_joint
  refine locallyConstantCompact_comp_of_retraction hN.1 continuous_descentPoint_joint (fun P => ((InvariantUnitPair P, qq ((InvariantUnitPair P).1⁻¹).val (InvariantUnitPair P).2.val P))) ?_ fun z _ => ?_
  · exact c.comp_continuousOn ((cPr hN).prodMk continuousOn_id)
  · have : InvariantUnitPair (yd z.1.1 z.1.2 z.2) = z.1 := by simp [InvariantUnitPair, d1_borderedPoint, d2_borderedPoint, unitOrOne_val]
    simp only [this, qq_yd_eq_self]
def cB (B : Set ((Fv K v)ˣ × (Fv K v)ˣ)) (p : X (Fv K v) j) : ℂ :=
  if ∃ x ∈ B, x.1.val = d1 p ∧ x.2.val = d2 p then 1 else 0
theorem isLocallyConstant_cB {B : Set ((Fv K v)ˣ × (Fv K v)ˣ)} (hc : IsCompact B) (ho : IsOpen B) :
    IsLocallyConstant (cB B : X (Fv K v) j → ℂ) := by
  have m := (oe (K := K) (v := v)).prodMap (oe (K := K) (v := v))
  have cl' : IsClopen (Prod.map Units.val Units.val '' B) := ⟨(hc.image m.continuous).isClosed, m.isOpenMap _ ho⟩
  have cg : Continuous fun p : X (Fv K v) j => (d1 p, d2 p) := cd1.prodMk cd2
  have := (lc_ind cl').comp_continuous cg
  convert this using 1
  funext p
  have e : (∃ x ∈ B, x.1.val = d1 p ∧ x.2.val = d2 p) ↔ (d1 p, d2 p) ∈ Prod.map Units.val Units.val '' B :=
    ⟨fun ⟨x, hx, a, b⟩ => ⟨x, hx, Prod.ext a b⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  simp only [cB, e, Function.comp]
theorem invariantIndicator_eq_ite (B : Set ((Fv K v)ˣ × (Fv K v)ˣ)) {p : X (Fv K v) j} (h1 : d1 p ≠ 0) (h2 : d2 p ≠ 0) :
    cB B p = if InvariantUnitPair p ∈ B then 1 else 0 := by
  have e : (∃ x ∈ B, x.1.val = d1 p ∧ x.2.val = d2 p) ↔ InvariantUnitPair p ∈ B := by
    constructor
    · rintro ⟨x, hx, a, b⟩
      have : InvariantUnitPair p = x := by simp [InvariantUnitPair, ← a, ← b, unitOrOne_val]
      exact this ▸ hx
    · exact fun h => ⟨_, h, val_unitOrOne h1, val_unitOrOne h2⟩
  simp only [cB, e]
theorem cB_act_eq (B : Set ((Fv K v)ˣ × (Fv K v)ˣ)) (k : GLv (Fin j) v) (p : X (Fv K v) j) : cB B (act k p) = cB B p := by
  simp only [cB, d1_act, d2_act]
theorem cB_yd_eq_one {B : Set ((Fv K v)ˣ × (Fv K v)ˣ)} {x} (hx : x ∈ B) (q : X (Fv K v) j) : cB B (yd x.1 x.2 q) = 1 :=
  if_pos ⟨x, hx, (d1_borderedPoint _ _ _).symm, (d2_borderedPoint _ _ _).symm⟩
theorem mem_of_invariantIndicator_ne_zero {B : Set ((Fv K v)ˣ × (Fv K v)ˣ)} {e} {q : X (Fv K v) j} (h : cB B (yd e.1 e.2 q) ≠ 0) : e ∈ B := by
  by_contra c
  refine h (if_neg ?_)
  rintro ⟨x, hx, a, b⟩
  rw [d1_borderedPoint] at a; rw [d2_borderedPoint] at b
  exact c ((Prod.ext (Units.ext a) (Units.ext b) : x = e) ▸ hx)
end CyclicBaseChange.E.DescentPointSupport
end
end
