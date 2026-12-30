import Mathlib

noncomputable section
namespace Grand.Laplace
open Set Filter Topology MeasureTheory Pointwise

theorem integral_smul_mem {I E : Type*} [MeasurableSpace I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure I} {κ : I → ℝ}
    {f : I → E} {K : Set E} (c : IsClosed K) (v : Convex ℝ K) (n : ∀ y, 0 ≤ κ y) (o : ∫ y, κ y ∂μ = 1) (i : Integrable (fun y => κ y • f y) μ)
    (m : ∀ y, κ y ≠ 0 → f y ∈ K) : ∫ y, κ y • f y ∂μ ∈ K := by
  by_contra h
  obtain ⟨L, r, a, b⟩ := geometric_hahn_banach_closed_point v c h
  have := integral_mono (L.integrable_comp i) ((integrable_of_integral_eq_one o).mul_const r) fun y => by
    by_cases e : κ y = 0
    · simp [e]
    simpa using mul_le_mul_of_nonneg_left (a _ (m y e)).le (n y)
  rw [L.integral_comp_comm i, integral_mul_const, o] at this
  linarith

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G) {U : Set G}

structure IsBump (U : Set G) (ρ : G → ℝ) : Prop where
  continuous : Continuous ρ
  compact : HasCompactSupport ρ
  nonneg (y) : 0 ≤ ρ y
  total : ∫ y, ρ y ∂μ = 1
  mem (y) : ρ y ≠ 0 → y ∈ U

variable [BorelSpace G] [μ.IsAddHaarMeasure]

variable {μ} in
theorem IsBump.integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ} (b : IsBump μ U ρ) {f : G → E} (c : Continuous f) :
    Integrable (fun y => ρ y • f y) μ := (b.continuous.smul c).integrable_of_hasCompactSupport b.compact.smul_right

variable [IsTopologicalAddGroup G] [LocallyCompactSpace G]

theorem exists_bump_pos {K : Set G} (c : IsCompact K) (n : K.Nonempty) (o : IsOpen U) (l : K ⊆ U) (s : -U = U) :
    ∃ ρ, IsBump μ U ρ ∧ (∀ y, ρ (-y) = ρ y) ∧ tsupport ρ ⊆ U ∧ ∃ δ > 0, ∀ y ∈ K, δ ≤ ρ y := by
  obtain ⟨f, a, k, b, i⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c o l
  have k' : HasCompactSupport fun y => f y + f (-y) := .add k (HasCompactSupport.comp_homeomorph k (.neg G))
  have p (y) : 0 ≤ f y + f (-y) := add_nonneg (i _).1 (i _).1
  have q (y) (m : y ∈ K) : 1 ≤ f y + f (-y) := by simpa [a m] using (i _).1
  have t := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (by fun_prop) k' p (one_pos.trans_le (q _ n.some_mem)).ne'
  have u : tsupport (fun y => (f y + f (-y)) * (∫ y, f y + f (-y) ∂μ)⁻¹) ⊆ U := tsupport_mul_subset_left.trans <| (tsupport_add ..).trans <|
    union_subset b fun y h => s ▸ b (tsupport_comp_subset_preimage f continuous_neg h)
  exact ⟨_, ⟨by fun_prop, k'.mul_right, fun y => mul_nonneg (p y) (by positivity), (integral_mul_const ..).trans (mul_inv_cancel₀ t.ne'),
    fun y h => u (subset_tsupport _ h)⟩, by simp [add_comm], u, _, inv_pos.2 t, fun y m => le_mul_of_one_le_left (by positivity) (q y m)⟩

theorem exists_bumps (n : U ∈ 𝓝 0) : ∃ ρ ρ', IsBump μ U ρ ∧ IsBump μ U ρ' ∧ (∀ y, ρ (-y) = ρ y) ∧
    ∀ ε > 0, ∀ᶠ u in 𝓝 0, ∀ y, |ρ (y - u) - ρ y| ≤ ε * ρ' y := by
  let O := interior U ∩ -interior U
  have o : IsOpen O := isOpen_interior.inter isOpen_interior.neg
  have s : -O = O := by simp [O, inter_comm]
  have up {ρ} (b : IsBump μ O ρ) : IsBump μ U ρ := { b with mem y h := interior_subset (b.mem y h).1 }
  obtain ⟨ρ, b, e, l, -⟩ := exists_bump_pos μ isCompact_singleton (singleton_nonempty 0) o (by simpa [O, mem_interior_iff_mem_nhds]) s
  obtain ⟨K, c, i, j⟩ := exists_compact_between b.compact o l
  obtain ⟨ρ', b', -, -, δ, p, q⟩ := exists_bump_pos μ (c.insert 0) (insert_nonempty ..) o (insert_subset (by simpa [O, mem_interior_iff_mem_nhds]) j) s
  obtain ⟨V, v, w⟩ := compact_open_separated_add_right b.compact isOpen_interior i
  refine ⟨ρ, ρ', up b, up b', e, fun ε h => ?_⟩
  have := b.continuous
  have k : Continuous fun p : G × G => |ρ (p.2 - p.1) - ρ p.2| := by fun_prop
  filter_upwards [v, c.eventually_forall_of_forall_eventually (x₀ := (0 : G)) (P := fun u y => |ρ (y - u) - ρ y| ≤ ε * δ)
    fun y _ => (k.tendsto (0, y)).eventually_le_const (by simpa using mul_pos h p)] with u m a y
  by_cases z : y ∈ K
  · exact (a y z).trans (by gcongr; exact q y (.inr z))
  rw [image_eq_zero_of_notMem_tsupport fun h => z (interior_subset (i h)),
    image_eq_zero_of_notMem_tsupport (f := ρ) (x := y - u) fun h => z (by simpa using interior_subset (w (add_mem_add h m)))]
  simpa using mul_nonneg h.le (b'.nonneg y)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_cut {S : H →L[ℂ] H} (sa : IsSelfAdjoint S) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ R F, S * R * F = F ∧ ‖F - S‖ ≤ δ ∧ ∀ T, Commute S T → Commute R T := by
  let R (t : ℝ) := t / max (t ^ 2) (δ ^ 2)
  let F (t : ℝ) := t - max (-δ) (min t δ)
  have cR : Continuous R := continuous_id.div (by fun_prop) fun t => by positivity
  have cF : Continuous F := by fun_prop
  refine ⟨cfc R S, cfc F S, ?_, ?_, fun T c => c.cfc_real R⟩
  · nth_rw 1 [← cfc_id' ℝ S]
    rw [← cfc_mul (fun t => t) R S, ← cfc_mul (fun t => t * R t) F S]
    refine cfc_congr fun t _ => ?_
    obtain l | l := le_or_gt |t| δ
    · simp [F, (abs_le.1 l).1, (abs_le.1 l).2]
    have : t ≠ 0 := abs_pos.1 (δ0.trans l)
    simp only [R, max_eq_left (sq_le_sq.2 ((abs_of_pos δ0).trans_le l.le))]; field_simp
  nth_rw 2 [← cfc_id' ℝ S]
  rw [← cfc_sub F (fun t => t) S]
  exact norm_cfc_le δ0.le fun t _ => by simp [F, abs_le, δ0.le]

theorem exists_bandLimited_submodule (T : G → H →ₗᵢ[ℂ] H) (z : ∀ f, T 0 f = f) (a : ∀ u y f, T u (T y f) = T (y + u) f) (c : ∀ f, Continuous (T · f)) (f₀ : H)
    {N : Set H} (n : N ∈ 𝓝 f₀) : ∃ B : Submodule ℂ H, (∃ f ∈ B, f ∈ N) ∧ (∀ y, ∀ f ∈ B, T y f ∈ B) ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 0, ∀ f ∈ B, ‖T y f - f‖ ≤ ε * ‖f‖ := by
  obtain ⟨r, r0, rN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 n
  obtain ⟨ρ, ρ', b, b', e, d⟩ := exists_bumps (.addHaar) ((c f₀).tendsto' 0 f₀ (z _) (Metric.closedBall_mem_nhds f₀ (half_pos r0)))
  have bound {κ ρ : G → ℝ} {U ε} (b : IsBump .addHaar U ρ) (l : ∀ y, |κ y| ≤ ε * ρ y) (f) : ‖∫ y, κ y • T y f ∂.addHaar‖ ≤ ε * ‖f‖ := by
    refine (norm_integral_le_of_norm_le (b.integrable (continuous_const (y := ε * ‖f‖))) (.of_forall fun y => ?_)).trans (by simp [integral_mul_const, b.total])
    simpa [norm_smul, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_right (l y) (norm_nonneg f)
  let S : H →L[ℂ] H := LinearMap.mkContinuous ⟨⟨fun f => ∫ y, ρ y • T y f ∂.addHaar, fun f g => by simp [integral_add, b.integrable, c]⟩,
    fun t f => by simp [smul_comm _ t, integral_smul]⟩ 1 (bound b fun y => by simp [abs_of_nonneg (b.nonneg y)])
  have s (f) : S f = ∫ y, ρ y • T y f ∂.addHaar := rfl
  have ts (u f) : T u (S f) = ∫ y, ρ y • T (y + u) f ∂.addHaar := by simp [s, ← (T u).integral_comp_comm, ← Complex.coe_smul, a]
  have sa : IsSelfAdjoint S := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => by
    change inner ℂ (S f) g = inner ℂ f (S g)
    rw [← inner_conj_symm, s, s, ← integral_inner (b.integrable (c f)), ← integral_inner (b.integrable (c g)), ← integral_conj, ← integral_neg_eq_self]
    congr with y
    simp [e, ← Complex.coe_smul, inner_smul_left, inner_smul_right, ← (T y).inner_map_map (T (-y) f) g, a, z]
  obtain ⟨δ, δ0, δr⟩ := exists_pos_mul_lt (half_pos r0) ‖f₀‖
  clear_value S
  obtain ⟨R, F, q, v, k⟩ := exists_cut sa δ0
  have comm (u) : Commute (S * R) (T u).toContinuousLinearMap := by
    have : Commute S (T u).toContinuousLinearMap := by ext f; change S (T u f) = T u (S f); simp [ts, s (T u f), a, add_comm]
    exact this.mul_left (k _ this)
  refine ⟨LinearMap.eqLocus (S * R).toLinearMap .id, ⟨F f₀, DFunLike.congr_fun q f₀, rN ?_⟩,
    fun y f m => (DFunLike.congr_fun (comm y) f).trans (congrArg (T y) m), fun ε p => ?_⟩
  · have u : dist (S f₀) f₀ ≤ r / 2 :=
      s f₀ ▸ integral_smul_mem Metric.isClosed_closedBall (convex_closedBall ..) b.nonneg b.total (b.integrable (c f₀)) b.mem
    rw [Metric.mem_closedBall]
    linarith [(F - S).le_of_opNorm_le v f₀, dist_triangle (F f₀) (S f₀) f₀, show dist (F f₀) (S f₀) = ‖(F - S) f₀‖ from dist_eq_norm ..]
  obtain ⟨η, η0, ηε⟩ := exists_pos_mul_lt p ‖R‖
  filter_upwards [d η η0] with u l f (m : S (R f) = f)
  have i := (b.integrable ((c (R f)).comp (continuous_add_const u))).comp_sub_right u
  simp only [Function.comp, sub_add_cancel] at i
  have : T u f - f = ∫ y, (ρ (y - u) - ρ y) • T y (R f) ∂.addHaar := by
    conv_lhs => rw [← m, ts, s, ← integral_sub_right_eq_self _ u]
    simp [sub_smul, integral_sub i (b.integrable (c _))]
  rw [this]
  refine (bound b' l _).trans ?_
  nlinarith [R.le_opNorm f, norm_nonneg f]

end Grand.Laplace
