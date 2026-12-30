import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ExistenceOfLevel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

namespace EigenvectorTotality
open Spectral

theorem exists_eigen [NeZero r] {M : Submodule ℂ (L2 r E)} (hc : IsClosed (M : Set (L2 r E))) (hM : Stable .univ M) (hle : M ≤ cusp r E)
    (h : M ≠ ⊥) : ∃ m ≠ 0, ∃ w ∈ M ⊓ level r m E, w ≠ 0 ∧
    (∃ φ : BoundedContinuousFunction (GA r E) ℂ, Rep w φ) ∧
    ∀ v : Place E, ‖(m : Loc v)‖ = 1 → ∀ h : Hecke r, ∃ c : ℂ, flatOp v h 0 w = c • w := by
  obtain ⟨m, hm, y, hy, h0⟩ := exists_level hc (fun g => hM.1 g (.inl trivial)) h
  refine ⟨m, hm, ?_⟩
  have hU : near r m E ∈ 𝓝 (1 : GA r E) := Spectrum.eventually_principal hm
  have hUv : ∀ v : Place E, ∀ g ∈ near r m E, comp v g ∈ maximalCompact r v := fun v g hg => by
    simpa [Spectrum.comp_archGL] using Spectrum.comp_mem hg v
  obtain ⟨V, hV, ⟨w, hw, hyw⟩, hrep, hA⟩ := exists_finite (y := y) (M := M ⊓ level r m E) hU
    (hc.inter (isClosed_level m)) (Stable.inf ⟨fun g _ => hM.1 g (.inl trivial), hM.2⟩ (stable_level m)) (inf_le_left.trans hle)
    fun hc => h0 (inner_self_eq_zero.1 (hc y hy))
  have : CompleteSpace M := hc.completeSpace_coe
  have hP := hM.central
  obtain ⟨x, hx, hx0, he⟩ := Spectrum.exists_common (fun A : Op r E => ∃ v h, A = flatOp v h 0) (V ⊓ (M ⊓ level r m E))
    (fun hb => by rw [hb, Submodule.mem_bot] at hw; simp [hw] at hyw)
    (by
      rintro A ⟨v, h, rfl⟩ x hx
      exact ⟨hA _ (central_flatOp (hUv v)) flatOp_cusp x hx.1,
        mem_of_commute (flatOp_commute fun z => (hP.1 _ trivial).1) hx.2.1,
        level_map (fun k hk => commute_flatOp (Spectrum.comp_mem hk v)) hx.2.2⟩)
    (by
      rintro x - A T ⟨v, h, rfl⟩ ⟨v', h', rfl⟩
      have : Commute (flatOp v h 0) (flatOp v' h' 0 : Op r E) := by
        by_cases hv : v' = v
        · subst hv; exact op_comm
        · refine flatOp_commute fun z => commute_flatOp ?_
          rw [flatAt_apply, map_mul, comp_matrixAt_ne hv, comp_ray, one_mul]
          exact one_mem _
      exact congrArg (fun B : Op r E => B x) this.eq)
  exact ⟨x, hx.2, hx0, hrep x hx.1, fun v _ h => he _ ⟨v, h, rfl⟩⟩

def slice (φ : GA r E → ℂ) (t : ℝ) (g : GA r E) : ℂ := φ (flat g * ray t)

theorem slice_mul (φ : GA r E → ℂ) (t : ℝ) (g x : GA r E) : slice φ t (g * x) = φ (flat g * ray t * flat x) := by
  rw [slice, map_mul, mul_assoc, mul_assoc, (commute_ray t _).eq]

theorem slice_left (φ : GA r E → ℂ) (t : ℝ) {x : GA r E} (hx : detPos x = 0) (g : GA r E) :
    slice φ t (x * g) = φ (x * (flat g * ray t)) := by
  rw [slice, map_mul, flat_eq hx, mul_assoc]

theorem inClass_slice {m : ℕ} (hm : m ≠ 0) {w : L2 r E} (hc : w ∈ cusp r E) (hl : w ∈ level r m E)
    {φ : BoundedContinuousFunction (GA r E) ℂ} (hw : Rep w φ)
    (he : ∀ v : Place E, ‖(m : Loc v)‖ = 1 → ∀ h : Hecke r, ∃ c : ℂ, flatOp v h 0 w = c • w) (t : ℝ) :
    ∃ α, InClass α (slice φ t) := by
  have hleft := hw.left φ.continuous
  have hlev : ∀ k ∈ Spectrum.principal r m E, ∀ g, φ (g * k) = φ g := fun k hk g => by
    have h1 := hw.right k
    rw [hl k hk] at h1
    exact congrFun (h1.unique hw (φ.continuous.comp (continuous_id.mul continuous_const)) φ.continuous) g
  have hlev' : ∀ k ∈ Spectrum.principal r m E, ∀ g, slice φ t (g * k) = slice φ t g := fun k hk g => by
    rw [slice_mul, flat_eq (detPos_principal hk), hlev k hk, slice]
  have hcusp : IsCusp (slice φ t) := by
    refine ⟨φ.continuous.comp (continuous_flat.mul continuous_const), ⟨‖φ‖, fun g => φ.norm_coe_le_norm _⟩, fun γ g => ?_, fun k h0 hk g => ?_⟩
    · rw [slice_left _ _ (detPos_global γ), hleft, slice]
    · simp_rw [slice_left _ _ (Spectral.detPos_unipotent _)]
      exact (isCuspidal_iff φ.continuous hleft).1 (hw.isCuspidal hc φ.continuous hleft) k h0 hk _
  by_cases h0 : slice φ t = 0
  · exact ⟨0, ⟨∅, h0 ▸ IsForm.zero⟩, m, hm, hlev'⟩
  obtain ⟨F, hF⟩ := hcusp.exists_bounded
  have key : ∀ v : Place E, ∃ b, ‖(m : Loc v)‖ = 1 → HasSatake v (slice φ t) b := by
    intro v
    by_cases hv : ‖(m : Loc v)‖ = 1
    swap
    · exact ⟨0, fun h => absurd h hv⟩
    have hu : IsUnramified v φ := fun k hk g => hlev _ (Spectrum.matrixAt_mem_of_norm hv hk) g
    have hu' : IsUnramified v (slice φ t) := fun k hk g => hlev' _ (Spectrum.matrixAt_mem_of_norm hv hk) g
    rw [← hF] at hu' h0 ⊢
    obtain ⟨b, hb⟩ := Spectrum.exists_satake (v := v) (φ := F) (fun h => h0 (by rw [h]; rfl)) hu' fun j => by
      obtain ⟨c, hc⟩ := he v hv (gen r j)
      have h1 := hw.flatOp (h := gen r j) (m := 0) hu
      rw [hc] at h1
      have h2 := h1.unique (hw.smul c) (continuous_atOne φ.continuous _) (continuous_const.mul φ.continuous)
      refine ⟨(↑√↑(Ideal.absNorm v.asIdeal) ^ (j * (r - j))) * c, ?_⟩
      refine BoundedContinuousFunction.ext fun g => ?_
      have h3 := hecke_gen (j := j) (v := v) (φ := F) g
      have h4 : hecke v (gen r j) 0 F g = c * F g := by
        rw [hF, hecke, slice, ← congrFun h2]
        simp only [slice_mul]
        rfl
      have hq : ((√↑(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) ^ (j * (r - j)) ≠ 0 := by
        refine pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_))))
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
      rw [congrFun (Spectrum.coe_hecke (v := v) (φ := F) j) g]
      rw [h4, eq_inv_mul_iff_mul_eq₀ hq] at h3
      rw [← h3, ← mul_assoc]; rfl
    exact ⟨b, fun _ => hb⟩
  choose α hα using key
  have hf := eventually_norm_nat E hm
  rw [eventually_cofinite] at hf
  refine ⟨α, ⟨hf.toFinset, hcusp, fun p hp => hα p ?_⟩, m, hm, hlev'⟩
  by_contra hc
  exact hp (hf.mem_toFinset.2 hc)

theorem integral_eq_zero_of_sheared {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {l : X → ℝ} (hl : Continuous l) {Φ : X → ℝ → ℂ} (hΦ : Continuous (Function.uncurry Φ)) {C : ℝ} (hC : ∀ x u, ‖Φ x u‖ ≤ C)
    {c : X → ℂ} (hc : Integrable c μ)
    (h : ∀ ϖ : ℝ → ℝ, Continuous ϖ → HasCompactSupport ϖ → ∀ s, ∫ x, c x * ϖ (l x + s) * Φ x (l x + s) ∂μ = 0) (u : ℝ) :
    ∫ x, c x * Φ x u ∂μ = 0 := by
  have hB : Continuous fun u => ∫ x, c x * Φ x u ∂μ := by
    refine continuous_of_dominated (bound := fun x => ‖c x‖ * C)
      (fun u => hc.1.mul (hΦ.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun u => .of_forall fun x => ?_) (hc.norm.mul_const C)
      (.of_forall fun x => continuous_const.mul (hΦ.comp (continuous_const.prodMk continuous_id)))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)
  have := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hB.locallyIntegrable fun ϖ hϖ hs => by
    have hi : Integrable (fun t => (ϖ t : ℂ)) :=
      (Complex.continuous_ofReal.comp hϖ.continuous).integrable_of_hasCompactSupport (hs.comp_left Complex.ofReal_zero)
    have hF : Integrable (fun p : X × ℝ => c p.1 * ϖ p.2 * Φ p.1 p.2) (μ.prod volume) :=
      (hc.mul_prod hi).mul_bdd (c := C) hΦ.aestronglyMeasurable (.of_forall fun p => hC _ _)
    have hm : MeasurePreserving (fun p : X × ℝ => (p.1, l p.1 + p.2)) (μ.prod volume) (μ.prod volume) :=
      (MeasurePreserving.id μ).skew_product (g := fun x s => l x + s) (by fun_prop) (.of_forall fun x => map_add_left_eq_self _ _)
    have hF' : Integrable (fun p : X × ℝ => c p.1 * ϖ (l p.1 + p.2) * Φ p.1 (l p.1 + p.2)) (μ.prod volume) :=
      (hm.integrable_comp hF.1).2 hF
    have e1 := integral_integral_swap (f := fun x s => c x * ϖ (l x + s) * Φ x (l x + s)) hF'
    have e2 := integral_integral_swap (f := fun x s => c x * ϖ s * Φ x s) hF
    simp only [h ϖ hϖ.continuous hs, integral_zero] at e1
    simp only [fun x => integral_add_left_eq_self (μ := volume) (fun s => c x * ϖ s * Φ x s) (l x)] at e1
    rw [← e1, e2]
    congr 1; ext s
    rw [Complex.real_smul, ← integral_const_mul]
    congr 1; ext x; ring
  exact congrFun ((hB.ae_eq_iff_eq volume continuous_const).1 this) u

theorem hasCompactSupport_tent : HasCompactSupport fun t => (tentFunction₈ 1 t : ℂ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun t ht => ?_
  by_contra h
  have := tent_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 h)
  exact ht ⟨(abs_lt.1 this).1.le, (abs_lt.1 this).2.le⟩

theorem rep_zero : Rep (0 : L2 r E) fun _ => 0 := by
  have := (rep (0 : L2 r E)).smul 0
  simpa using this

theorem slice_mem {M : Submodule ℂ (L2 r E)} (hc : IsClosed (M : Set (L2 r E))) (hM : Stable .univ M) {w y : L2 r E} (hw : w ∈ M)
    {φ : BoundedContinuousFunction (GA r E) ℂ} (hφ : Rep w φ) {t : ℝ} (hy : Rep y fun g => tentFunction₈ 1 (detPos g) * slice φ t g) : y ∈ M := by
  have : CompleteSpace M := hc.completeSpace_coe
  have := sFinite_vol (n := r) (E := E)
  rw [← Submodule.orthogonal_orthogonal M, Submodule.mem_orthogonal]
  intro z hz
  have h2 : MemLp (fun g : GA r E => (tentFunction₈ 1 (detPos g) : ℂ)) 2 (vol r E) :=
    memLp_two_of_support_subset_slab (C := ‖tentFunction₈ 1‖) (T := 1) (Complex.continuous_ofReal.comp ((tentFunction₈ 1).continuous.comp continuous_detPos)).aestronglyMeasurable
      (fun g => by rw [Complex.norm_real]; exact (tentFunction₈ 1).norm_coe_le_norm _)
      fun g hg => mem_boundedDeterminantSet_iff.2 (tent_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 hg)).le
  have h3 : MemLp (fn z) 2 (vol r E) := (Lp.memLp (toLp z)).ae_eq (rep z).ae
  have key := integral_eq_zero_of_sheared (μ := vol r E) continuous_detPos (Φ := fun g u => slice φ u g) (C := ‖φ‖)
    (φ.continuous.comp ((continuous_flat.comp continuous_fst).mul (continuous_ray.comp continuous_snd)))
    (fun g u => φ.norm_coe_le_norm _) (c := fun g => (tentFunction₈ 1 (detPos g) : ℂ) * conj (fn z g)) (h2.integrable_mul h3.star)
    (fun ϖ hϖ hs s => by
      obtain ⟨D, hD⟩ := hϖ.bounded_above_of_compact_support hs
      let χ := BoundedContinuousFunction.ofNormedAddCommGroup (fun u => ϖ (u + s)) (by fun_prop) D fun u => hD _
      have h1 := Submodule.inner_left_of_mem_orthogonal (hM.2 (χ * tentFunction₈ 1) _ (hM.1 (ray s) (.inl trivial) w hw)) hz
      rw [((hφ.right (ray s)).weight _).inner (rep z)] at h1
      rw [← h1]
      congr 1; ext g
      simp only [slice, flat_ray, χ, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        Complex.ofReal_mul]
      ring) t
  rw [hy.inner (rep z), ← key]
  congr 1; ext g; ring

theorem exists_prod_mem [NeZero r] {M : Submodule ℂ (L2 r E)} (hc : IsClosed (M : Set (L2 r E))) (hM : Stable .univ M)
    (hle : M ≤ cusp r E) (h : M ≠ ⊥) : ∃ y ∈ prods r E ∩ M, y ≠ 0 := by
  obtain ⟨m, hm, w, hw, h0, ⟨φ, hφ⟩, he⟩ := exists_eigen hc hM hle h
  by_contra! hn
  refine h0 (hφ.ext (rep_zero.congr fun g₀ => ?_))
  set t := detPos g₀
  obtain ⟨α, hα⟩ := inClass_slice hm (hle hw.1) hw.2 hφ he t
  have ht : Continuous fun t => (tentFunction₈ 1 t : ℂ) := by fun_prop
  obtain ⟨y, hy⟩ := exists_prod ht hasCompactSupport_tent hα
  have h2 : y = 0 := hn y ⟨⟨_, α, _, ht, hasCompactSupport_tent, hα, hy⟩, slice_mem hc hM hw.1 hφ hy⟩
  subst h2
  have h3 := congrFun (hy.unique rep_zero ((ht.comp continuous_detPos).mul (InClass.cusp hα).continuous) continuous_const) (flat g₀)
  have h4 : tentFunction₈ 1 (detPos (flat g₀)) ≠ 0 := tent_ne_zero_iff.2 (by simp [detPos_flat])
  have h5 := (mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 h4)
  rw [slice, flat_eq (detPos_flat g₀), ← add_zero t, flat_ray, ray_zero, mul_one] at h5
  exact h5.symm

theorem total [NeZero r] {M : Submodule ℂ (L2 r E)} (hc : IsClosed (M : Set (L2 r E))) (hM : Stable .univ M)
    (hle : M ≤ cusp r E) : M ≤ (Submodule.span ℂ (prods r E ∩ M)).topologicalClosure := by
  refine total_of_rest hc ?_
  by_contra h
  obtain ⟨y, hy, h0⟩ := exists_prod_mem (isClosed_rest hc) (stable_rest hM) (inf_le_left.trans hle) h
  exact h0 (inner_self_eq_zero.1 (mem_orthogonal_span.1 hy.2.2 y ⟨hy.1, hy.2.1⟩))

end EigenvectorTotality

theorem s_total : St_total E := fun r hr => by
  have : NeZero r := ⟨by omega⟩
  exact (EigenvectorTotality.total Spectral.isClosed_cusp Spectral.stable_cusp le_rfl).trans
    (Submodule.topologicalClosure_mono (Submodule.span_mono Set.inter_subset_left))

end GeneralLinearForms.Arcs
