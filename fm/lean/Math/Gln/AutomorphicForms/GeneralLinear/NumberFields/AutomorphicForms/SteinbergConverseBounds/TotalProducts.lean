import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.SupremumToL2Bound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses

noncomputable section
namespace GeneralLinearForms.Steinberg.Total
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (power)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
open GeneralLinearForms.Arcs Spectral EigenvectorTotality
variable {E : Type} [Field E] [NumberField E] {r m : ℕ}

section
variable {U : Set (GA r E)} {M : Submodule ℂ (L2 r E)}

theorem stable_rest' (hM : Stable U M) : Stable U (rest M) := by
  refine hM.inf ⟨fun g hg w hw => ?_, fun χ w hw => ?_⟩
  · rw [mem_orthogonal_span] at hw ⊢
    intro y hy
    rw [← inner_star, unitary_right g]
    exact hw _ ⟨prods_right hy.1 _, hM.1 _ (by simpa using hg.symm) _ hy.2⟩
  · rw [mem_orthogonal_span] at hw ⊢
    intro y hy
    rw [← inner_star, star_weight]
    exact hw _ ⟨prods_weight hy.1 _, hM.2 _ _ hy.2⟩

theorem exists_eigen' [NeZero r] (hc : IsClosed (M : Set (L2 r E))) (hM : Stable U M) (hle : M ≤ cusp r E) (hm : m ≠ 0)
    (h1 : near r m E ⊆ U) (h2 : ∀ v : Place E, ‖(m : Loc v)‖ = 1 → ∀ z, flatAt v z ∈ U) {y : L2 r E} (hy : y ∈ M ⊓ level r m E) (h0 : y ≠ 0) :
    ∃ w ∈ M ⊓ level r m E, w ≠ 0 ∧ (∃ φ : BoundedContinuousFunction (GA r E) ℂ, Rep w φ) ∧
    ∀ v : Place E, ‖(m : Loc v)‖ = 1 → ∀ h : Hecke r, ∃ c : ℂ, flatOp v h 0 w = c • w := by
  have hU : near r m E ∈ 𝓝 (1 : GA r E) := Spectrum.eventually_principal hm
  have hUv : ∀ v : Place E, ∀ g ∈ near r m E, comp v g ∈ maximalCompact r v := fun v g hg => by
    simpa [Spectrum.comp_archGL] using Spectrum.comp_mem hg v
  obtain ⟨V, hV, ⟨w, hw, hyw⟩, hrep, hA⟩ := exists_finite (y := y) (M := M ⊓ level r m E) hU
    (hc.inter (isClosed_level m)) (Stable.inf ⟨fun g hg => hM.1 g (hg.imp (h1 ·) (h1 ·)), hM.2⟩ (stable_level m)) (inf_le_left.trans hle)
    fun hc => h0 (inner_self_eq_zero.1 (hc y hy))
  have : CompleteSpace M := hc.completeSpace_coe
  have hP := hM.central
  obtain ⟨x, hx, hx0, he⟩ := Spectrum.exists_common (fun A : Op r E => ∃ v h, ‖(m : Loc v)‖ = 1 ∧ A = flatOp v h 0) (V ⊓ (M ⊓ level r m E))
    (fun hb => by rw [hb, Submodule.mem_bot] at hw; simp [hw] at hyw)
    (by
      rintro A ⟨v, h, hv, rfl⟩ x hx
      exact ⟨hA _ (central_flatOp (hUv v)) flatOp_cusp x hx.1,
        mem_of_commute (flatOp_commute fun z => (hP.1 _ (h2 v hv z)).1) hx.2.1,
        level_map (fun k hk => commute_flatOp (Spectrum.comp_mem hk v)) hx.2.2⟩)
    (by
      rintro x - A T ⟨v, h, -, rfl⟩ ⟨v', h', -, rfl⟩
      have : Commute (flatOp v h 0) (flatOp v' h' 0 : Op r E) := by
        by_cases hv : v' = v
        · subst hv; exact op_comm
        · refine flatOp_commute fun z => commute_flatOp ?_
          rw [flatAt_apply, map_mul, comp_matrixAt_ne hv, comp_ray, one_mul]
          exact one_mem _
      exact congrArg (fun B : Op r E => B x) this.eq)
  exact ⟨x, hx.2, hx0, hrep x hx.1, fun v hv h => he _ ⟨v, h, hv, rfl⟩⟩

theorem slice_mem' (hc : IsClosed (M : Set (L2 r E))) (hM : Stable U M) (h3 : ∀ s, ray s ∈ U) {w y : L2 r E} (hw : w ∈ M)
    {φ : BoundedContinuousFunction (GA r E) ℂ} (hφ : Rep w φ) {t : ℝ} (hy : Rep y fun g => tentFunction₈ 1 (detPos g) * slice φ t g) : y ∈ M := by
  have : CompleteSpace M := hc.completeSpace_coe
  have := sFinite_vol (n := r) (E := E)
  rw [← Submodule.orthogonal_orthogonal M, Submodule.mem_orthogonal]
  intro z hz
  have h2 : MemLp (fun g : GA r E => (tentFunction₈ 1 (detPos g) : ℂ)) 2 (vol r E) :=
    memLp_two_of_support_subset_slab (C := ‖tentFunction₈ 1‖) (T := 1) (Complex.continuous_ofReal.comp ((tentFunction₈ 1).continuous.comp continuous_detPos)).aestronglyMeasurable
      (fun g => by rw [Complex.norm_real]; exact (tentFunction₈ 1).norm_coe_le_norm _)
      fun g hg => mem_boundedDeterminantSet_iff.2 (tent_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 hg)).le
  have h4 : MemLp (fn z) 2 (vol r E) := (Lp.memLp (toLp z)).ae_eq (rep z).ae
  have key := integral_eq_zero_of_sheared (μ := vol r E) continuous_detPos (Φ := fun g u => slice φ u g) (C := ‖φ‖)
    (φ.continuous.comp ((continuous_flat.comp continuous_fst).mul (continuous_ray.comp continuous_snd)))
    (fun g u => φ.norm_coe_le_norm _) (c := fun g => (tentFunction₈ 1 (detPos g) : ℂ) * conj (fn z g)) (h2.integrable_mul h4.star)
    (fun ϖ hϖ hs s => by
      obtain ⟨D, hD⟩ := hϖ.bounded_above_of_compact_support hs
      let χ := BoundedContinuousFunction.ofNormedAddCommGroup (fun u => ϖ (u + s)) (by fun_prop) D fun u => hD _
      have h1 := Submodule.inner_left_of_mem_orthogonal (hM.2 (χ * tentFunction₈ 1) _ (hM.1 (ray s) (.inl (h3 s)) w hw)) hz
      rw [((hφ.right (ray s)).weight _).inner (rep z)] at h1
      rw [← h1]
      congr 1; ext g
      simp only [slice, flat_ray, χ, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        Complex.ofReal_mul]
      ring) t
  rw [hy.inner (rep z), ← key]
  congr 1; ext g; ring

theorem totalU [NeZero r] (hc : IsClosed (M : Set (L2 r E))) (hM : Stable U M) (hle : M ≤ cusp r E) (hm : m ≠ 0)
    (h1 : near r m E ⊆ U) (h2 : ∀ v : Place E, ‖(m : Loc v)‖ = 1 → ∀ z, flatAt v z ∈ U) (h3 : ∀ s, ray s ∈ U) :
    M ⊓ level r m E ≤ (Submodule.span ℂ (prods r E ∩ M)).topologicalClosure := by
  have hc' := isClosed_rest hc
  have hM' := stable_rest' hM
  have key : ∀ y ∈ rest M ⊓ level r m E, y = 0 := by
    intro y hy
    by_contra h0
    obtain ⟨w, hw, h0, ⟨φ, hφ⟩, he⟩ := exists_eigen' hc' hM' (inf_le_left.trans hle) hm h1 h2 hy h0
    refine h0 (hφ.ext (EigenvectorTotality.rep_zero.congr fun g₀ => ?_))
    set t := detPos g₀
    obtain ⟨α, hα⟩ := inClass_slice hm (hle hw.1.1) hw.2 hφ he t
    have ht : Continuous fun t => (tentFunction₈ 1 t : ℂ) := by fun_prop
    obtain ⟨y, hy⟩ := exists_prod ht hasCompactSupport_tent hα
    have h6 := slice_mem' hc' hM' h3 hw.1 hφ hy
    have h7 : y = 0 := inner_self_eq_zero.1 (mem_orthogonal_span.1 h6.2 y ⟨⟨_, α, _, ht, hasCompactSupport_tent, hα, hy⟩, h6.1⟩)
    subst h7
    have h8 := congrFun (hy.unique EigenvectorTotality.rep_zero ((ht.comp continuous_detPos).mul (InClass.cusp hα).continuous) continuous_const) (flat g₀)
    have h4 : tentFunction₈ 1 (detPos (flat g₀)) ≠ 0 := tent_ne_zero_iff.2 (by simp [detPos_flat])
    have h5 := (mul_eq_zero.1 h8).resolve_left (Complex.ofReal_ne_zero.2 h4)
    rw [slice, flat_eq (detPos_flat g₀), ← add_zero t, flat_ray, ray_zero, mul_one] at h5
    exact h5.symm
  have : CompleteSpace M := hc.completeSpace_coe
  have : CompleteSpace (rest M) := hc'.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  have h0 : (rest M).starProjection w = 0 := key _ ⟨Submodule.starProjection_apply_mem _ _, level_map (fun k hk => (hM'.central.1 k (h1 (by
    change _ ∈ Spectrum.principal r m E
    rwa [(Spectrum.mem_principal.1 hk).1, map_one, inv_one, one_mul]))).1) hw.2⟩
  rw [Submodule.mem_orthogonal]
  intro y hy
  have h4 : M.starProjection y ∈ rest M := by
    refine ⟨Submodule.starProjection_apply_mem _ _, ?_⟩
    rw [SetLike.mem_coe, mem_orthogonal_span]
    intro z hz
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hz.2]
    exact mem_orthogonal_span.1 hy z hz
  rw [← Submodule.starProjection_eq_self_iff.2 hw.1, ← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.starProjection_eq_self_iff.2 h4, Submodule.inner_starProjection_left_eq_right, h0, inner_zero_right]
end

section
variable {X : Type} [MeasurableSpace X] {ν : Measure X} {k : X → ℂ} {j : X → GA r E} {f : GA r E → ℂ}

def cvF (ν : Measure X) (k : X → ℂ) (j : X → GA r E) (f : GA r E → ℂ) (g : GA r E) : ℂ := ∫ x, k x * f (g * j x) ∂ν

theorem int_right (hk : Integrable k ν) (hj : Measurable j) (w : L2 r E) : Integrable (fun x => k x • right (j x) w) ν := by
  refine Integrable.mono' (hk.norm.mul_const ‖w‖)
    (hk.aestronglyMeasurable.smul ((continuous_right w).stronglyMeasurable.comp_measurable hj).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul, norm_right]

def cvL (hk : Integrable k ν) (hj : Measurable j) : Op r E := LinearMap.mkContinuous
  { toFun := fun w => ∫ x, k x • right (j x) w ∂ν
    map_add' := fun w y => by
      rw [← integral_add (int_right hk hj w) (int_right hk hj y)]
      simp only [map_add, smul_add]
    map_smul' := fun c w => by
      simp only [map_smul, RingHom.id_apply, ← integral_smul]
      congr 1; ext x; rw [smul_comm] } (∫ x, ‖k x‖ ∂ν) fun w => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp_rw [norm_smul, norm_right]
    rw [integral_mul_const]

variable (hk : Integrable k ν) (hj : Measurable j)
include hk hj
theorem convolutionL2_apply (w : L2 r E) : cvL hk hj w = ∫ x, k x • right (j x) w ∂ν := rfl

theorem inner_convolutionL2 (y w : L2 r E) : ⟪y, cvL hk hj w⟫_ℂ = ∫ x, k x * ⟪y, right (j x) w⟫_ℂ ∂ν := by
  rw [convolutionL2_apply, ← integral_inner (int_right hk hj w)]
  simp only [inner_smul_right]

theorem int_mul (hf : Bc f) (g : GA r E) : Integrable (fun x => k x * f (g * j x)) ν := by
  obtain ⟨hc, C, hC⟩ := hf
  exact hk.mul_bdd (c := C) (hc.measurable.comp (hj.const_mul g)).aestronglyMeasurable (.of_forall fun x => hC _)

theorem boundedContinuous_convolution₂ (hf : Bc f) : Bc (cvF ν k j f) := by
  obtain ⟨hc, C, hC⟩ := hf
  have b : ∀ g x, ‖k x * f (g * j x)‖ ≤ ‖k x‖ * C := fun g x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  exact ⟨continuous_of_dominated (bound := fun x => ‖k x‖ * C) (fun g => (int_mul hk hj ⟨hc, C, hC⟩ g).1)
    (fun g => .of_forall (b g)) (hk.norm.mul_const C) (.of_forall fun x => continuous_const.mul (hc.comp (continuous_id.mul continuous_const))),
    _, fun g => norm_integral_le_of_norm_le (hk.norm.mul_const C) (.of_forall (b g))⟩

theorem represents_convolutionL2_convolution [SFinite ν] (hf : Bc f) {w : L2 r E} (hw : Rep w f) : Rep (cvL hk hj w) (cvF ν k j f) := by
  refine rep_of_theta (boundedContinuous_convolution₂ hk hj hf).1.locallyIntegrable fun κ hκ => ?_
  have hκi : Integrable (fun g => (κ g : ℂ)) .haar :=
    (Complex.continuous_ofReal.comp hκ.1).integrable_of_hasCompactSupport (hκ.2.comp_left Complex.ofReal_zero)
  rw [inner_convolutionL2]
  simp_rw [fun x => (nice hκ).inner (hw.right x), Complex.conj_ofReal, ← integral_const_mul, cvF,
    Complex.real_smul, ← integral_const_mul]
  obtain ⟨hc, C, hC⟩ := hf
  have := integral_integral_swap (f := fun g x => (κ g : ℂ) * k x * f (g * j x)) ((hκi.mul_prod hk).mul_bdd (c := C)
    (hc.measurable.comp (measurable_fst.mul (hj.comp measurable_snd))).aestronglyMeasurable (.of_forall fun x => hC _))
  simp only [mul_assoc] at this
  rw [this]
  congr 1; ext x; congr 1; ext g; ring

theorem star_convolutionL2 (hk' : Integrable (fun x => conj (k x)) ν) (hj' : Measurable fun x => (j x)⁻¹) : star (cvL hk hj') = cvL hk' hj := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro y w
  rw [← inner_conj_symm, inner_convolutionL2, inner_convolutionL2, ← integral_conj]
  congr 1; ext x
  rw [map_mul, Complex.conj_conj, inner_conj_symm, ← unitary_right (j x), ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
end

end GeneralLinearForms.Steinberg.Total
