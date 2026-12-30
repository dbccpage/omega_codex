import Gln.GaussianModel.AbcAndZeta.Lift.Pencil.Reduction
later_mathlib

open ParabolicBundle LimitBundleFiltration CatZeroCone EuclideanCone NumberField Filter Finset ModP
open scoped NNReal RealInnerProductSpace Topology BigOperators

noncomputable section

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {C : Type} [Fintype C]
    {s : C → OnePoint (𝓞 F)} {c : C → ℝ}
  {t : ℝ≥0} {b δ : ℝ} {u : 𝓞 F}

abbrev markedPointEmbedding (apart : s.Injective) : C ↪ OnePoint F :=
  ⟨_, (Option.map_injective RingOfIntegers.coe_injective).comp apart⟩

omit [NumberField F] in
theorem coe_val_injective (T : Finset (𝓞 F)) :
    Function.Injective fun i : T => (i : OnePoint (𝓞 F)) :=
  OnePoint.coe_injective.comp Subtype.val_injective

section Curve

variable {M : RankModule F} {X : Type*} [CatZeroCone X] [WeightCone F M X]

section Mean

variable {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X)

variable (ne : t ≠ 0)
include ne

theorem degreeLE_meanHNFiltration (ν : C ⊕ ι ↪ OnePoint F) {z : C → X} {o : X}
    (least : ∀ i, ‖o‖ ≤ ‖x i‖)
    (long : b + ∑ i, t * ‖x i‖ ^ 2 ≤ ‖o‖ * ‖harderNarasimhanFiltration₂ ν (Sum.elim z fun i => t • x i)‖) :
    letI ζ := meanHNFiltration x (.trans .inr ν) t
    ζ.DegreeLE (∑ w, localParabolicDegree (ν (.inl w)) (z w) ζ -
      (b - (∑ w, ‖z w‖) ^ 2 / (Fintype.card ι * t))) := by
  have gradient := isGradientOn_harderNarasimhanFiltration₂ (.trans .inr ν) fun i => t • x i
  set K := harderNarasimhanFiltration₂ (.trans .inr ν) fun i => t • x i
  set K' := harderNarasimhanFiltration₂ ν (Sum.elim z fun i => t • x i)
  let M := Fintype.card ι * t
  let S := ∑ i, t * ‖x i‖
  let γ := ∑ w, localParabolicDegree (ν (.inl w)) (z w) K
  have added : ‖K'‖ ^ 2 ≤ ‖K‖ ^ 2 + 2 * γ + (∑ w, ‖z w‖) ^ 2 := by
    have dropped := harderNarasimhanFiltration₂_comp_of_eq_zero ν (Sum.elim 0 fun i => t • x i) .inr (by simp)
    simpa [← dropped, localParabolicDegree_zero_left, EuclideanCone.norm_def] using!
      norm_harderNarasimhanFiltration₂_sq_le ν (Sum.elim 0 fun i => t • x i) (Sum.elim z fun i => t • x i)
  have attained : ‖K‖ ^ 2 ≤ S * ‖K‖ - K.degree := by
    grw [gradient.norm_sq_le, parabolicDegree, localParabolicDegree_le_norm_mul_norm, ← sum_mul]
    simp [S, EuclideanCone.norm_smul]
  have lower : M * (b + ∑ i, t * ‖x i‖ ^ 2) ≤ S * ‖K'‖ := by
    have total := calc M * ‖o‖
      _ = ∑ _ : ι, t * ‖o‖ := by simp [M, mul_assoc]
      _ ≤ S := sum_le_sum fun i _ => by grw [least i]
    grw [long, ← mul_assoc, total]
    exact EuclideanCone.norm_nonneg _
  have squares : S ^ 2 ≤ M * ∑ i, t * ‖x i‖ ^ 2 := by
    grw [sq_sum_le_card_mul_sum_sq]
    simp [M, ← mul_sum, sq, mul_assoc, mul_left_comm]
  have degree : K.degree ≤ γ - (M * b - (∑ w, ‖z w‖) ^ 2) := by
    linarith [two_mul_le_add_sq S ‖K‖, two_mul_le_add_sq S ‖K'‖, sq_nonneg (∑ w, ‖z w‖)]
  refine ((gradient.mem.degreeLE.mono degree).smul M⁻¹).mono (le_of_eq ?_)
  simp [meanHNFiltration, localParabolicDegree_smul_right, ← mul_sum, γ, M, K, field]

end Mean

variable (X) in
structure InterpolationProblem where
  fibre : OnePoint (𝓞 F) → X
  norm : ℝ
  degree : ℝ
  IsCondition : OnePoint (𝓞 F) → X → ℝ → Prop
  isCondition_mono : ∀ {s y b b'}, IsCondition s y b → b' ≤ b → IsCondition s y b'
  norm_fibre_le : ∀ s, ‖fibre s‖ ≤ norm
  sum_sub_le_inner : ∀ {C : Type} [Fintype C] {s z c : C → _} {u : 𝓞 F},
    (∀ w, IsCondition (s w) (z w) (c w)) → ∀ apart : s.Injective, (∀ w, s w ≠ u) →
      ∑ w, c w - degree ≤ ⟪fibre u, harderNarasimhanFibre (markedPointEmbedding apart) z (u : F)⟫

namespace InterpolationProblem

variable {𝒞 : InterpolationProblem X} {o : X} {z : C → X} {ζ : LimitBundleFiltration X}

def _root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions (ζ : LimitBundleFiltration X)
    (Test : OnePoint (𝓞 F) → X → ℝ → Prop) (d : ℝ) : Prop :=
  ∀ ⦃C : Type⦄ [Fintype C] {s : C → OnePoint (𝓞 F)} {z : C → X} {c : C → ℝ},
    (∀ w, Test (s w) (z w) (c w)) → s.Injective →
      ζ.DegreeLE (∑ w, localParabolicDegree ((s w).map (algebraMap _ F)) (z w) ζ - (∑ w, c w - d))

theorem _root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions.mono {Test d d'}
    (meets : ζ.MeetsConditions Test d) (le : d ≤ d') : ζ.MeetsConditions Test d' :=
  fun _ _ _ _ _ tests apart => (meets tests apart).mono (by gcongr)

variable (𝒞) in
structure IsMean (ζ : LimitBundleFiltration X) : Prop where
  dist_le : ∀ {o d}, (∀ s : 𝓞 F, dist (𝒞.fibre s) o ≤ d) → dist ζ (const o) ≤ d
  le_inner : ∀ {o b}, (∀ s : 𝓞 F, b ≤ ⟪𝒞.fibre s, o⟫) → b ≤ ⟪ζ, const o⟫

theorem IsMean.norm_le (h : 𝒞.IsMean ζ) : ‖ζ‖ ≤ 𝒞.norm := by
  simpa only [const_zero, EuclideanCone.norm_def] using h.dist_le (o := 0) (𝒞.norm_fibre_le ·)

theorem exists_isMean_meetsConditions (ne : t ≠ 0) {m : ℕ} (hm : m ≠ 0) {Test h d}
    {𝒱 : Finset (OnePoint (𝓞 F))} {T₀ : Finset (𝓞 F)} (off : ∀ s ∈ T₀, ↑s ∉ 𝒱)
    (card_eq : #T₀ = m + 1)
    (multiples : ∀ s ∈ T₀, 𝒞.IsCondition s (t • 𝒞.fibre s) (t * ‖𝒞.fibre s‖ ^ 2 - δ))
    (bounded : ∀ {s y b}, Test s y b → 𝒞.IsCondition s y b ∧ s ∈ 𝒱 ∧ ‖y‖ ^ 2 ≤ h) (nonneg : 0 ≤ h)
    (le : 𝒞.degree + m * δ + #𝒱 ^ 2 * h / (m * t) ≤ d) :
    ∃ ζ, 𝒞.IsMean ζ ∧ ζ.MeetsConditions Test d ∧ ∃ s ∈ T₀, ‖ζ‖ ≤ ‖𝒞.fibre s‖ := by
  classical
  obtain ⟨u, mem, least⟩ := T₀.exists_min_image (‖𝒞.fibre ·‖) (card_pos.1 (by omega))
  let T := T₀.erase u
  obtain rfl : Fintype.card T = m := by simp [T, mem, card_eq]
  have : Nonempty T := Fintype.card_pos_iff.1 hm.bot_lt
  let x (i : T) := 𝒞.fibre i
  let ζ := meanHNFiltration x (markedPointEmbedding (coe_val_injective T)) t
  have near (o) : dist ζ (const o) ≤ 𝔼 i, dist (x i) o := dist_meanHNFiltration_const_le x ne _ o
  have mean : 𝒞.IsMean ζ :=
    { dist_le le := (near _).trans (expect_le univ_nonempty fun _ _ => le _)
      le_inner le :=
        (le_expect univ_nonempty fun _ _ => le _).trans
          (expect_inner_le_inner_meanHNFiltration x ne ..) }
  obtain ⟨i, -, norm_le⟩ := exists_le_of_le_expect univ_nonempty (near 0)
  refine ⟨ζ, mean, fun C _ s z c tests apart => ?_, i, mem_of_mem_erase i.2,
    by simpa only [const_zero, EuclideanCone.norm_def] using norm_le⟩
  choose given inside norm_sq_le using fun w => bounded (tests w)
  have apart' (w) {i} (hi : i ∈ T₀) : s w ≠ i := fun eq => off i hi (eq ▸ inside w)
  have all : (Sum.elim s fun i : T => (i : OnePoint (𝓞 F))).Injective :=
    .sumElim apart (coe_val_injective T) fun w i => apart' w (mem_of_mem_erase i.2)
  let K' := harderNarasimhanFiltration₂ (markedPointEmbedding all) (Sum.elim z fun i => t • x i)
  have long := calc ∑ w, c w - 𝒞.degree - Fintype.card T * δ + ∑ i, t * ‖x i‖ ^ 2
    _ = ∑ w, c w + ∑ i, (t * ‖x i‖ ^ 2 - δ) - 𝒞.degree := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ ⟪𝒞.fibre u, K'.fibre (u : F)⟫ := by
        simpa only [Fintype.sum_sum_type] using! 𝒞.sum_sub_le_inner
          (z := Sum.elim z fun i => t • x i)
          (c := Sum.elim c fun i => t * ‖x i‖ ^ 2 - δ)
          (Sum.rec given fun i => multiples i (mem_of_mem_erase i.2)) all
          (Sum.rec (apart' · mem) fun i => OnePoint.coe_injective.ne (ne_of_mem_erase i.2))
    _ ≤ ‖𝒞.fibre u‖ * ‖K'‖ := by
        grw [inner_le_norm_mul_norm, LimitBundleFiltration.norm_fibre_le]
        exact EuclideanCone.norm_nonneg _
  have total : (∑ w, ‖z w‖) ^ 2 ≤ #𝒱 ^ 2 * h := by
    have few : #univ ≤ #𝒱 := card_le_card_of_injOn s (fun w _ => inside w) apart.injOn
    grw [sq_sum_le_card_mul_sum_sq, norm_sq_le, ← few]
    simp [sq, mul_assoc]
  have error : ∑ w, c w - d ≤ ∑ w, c w - 𝒞.degree - Fintype.card T * δ -
      (∑ w, ‖z w‖) ^ 2 / (Fintype.card T * t) := by
    grw [total]
    linarith
  exact (degreeLE_meanHNFiltration x ne (markedPointEmbedding all)
    (fun i => least i (mem_of_mem_erase i.2)) long).mono (sub_le_sub_left error _)

variable (𝒞) in
def solution : LimitBundleFiltration X :=
  Classical.epsilon fun ζ => 𝒞.IsMean ζ ∧ ζ.MeetsConditions 𝒞.IsCondition 𝒞.degree

structure HasFullContact (𝒞 : InterpolationProblem X) (t : ℝ≥0) : Prop where
  pos : 0 < t
  isCondition : ∀ s, 𝒞.IsCondition s (t • 𝒞.fibre s) (t * 𝒞.norm ^ 2)

namespace HasFullContact

variable (exact : 𝒞.HasFullContact t)
include exact

theorem exists_isMean_meetsConditions_finset (B : Finset (OnePoint (𝓞 F) × X × ℝ))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ ζ, 𝒞.IsMean ζ ∧
      ζ.MeetsConditions (fun s y b => 𝒞.IsCondition s y b ∧ (s, y, b) ∈ B) (𝒞.degree + ε) := by
  classical
  let 𝒱 := B.image (·.1)
  let h := ∑ x ∈ B, ‖x.2.1‖ ^ 2
  obtain ⟨m, m_pos, large⟩ : ∃ m : ℕ, 0 < m ∧ #𝒱 ^ 2 * h / t / m < ε :=
    ((eventually_gt_atTop 0).and
      ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_lt_const pos)).exists
  obtain ⟨T, off, card_eq⟩ := (𝒱.finite_toSet.preimage OnePoint.coe_injective.injOn).infinite_compl
    |>.exists_subset_card_eq (m + 1)
  have multiples (s : 𝓞 F) : 𝒞.IsCondition s (t • 𝒞.fibre s) (t * ‖𝒞.fibre s‖ ^ 2 - 0) :=
    𝒞.isCondition_mono (exact.isCondition s) <| by
      grw [sub_zero, 𝒞.norm_fibre_le]
      exact EuclideanCone.norm_nonneg _
  have bounded {s y b} (mem : (s, y, b) ∈ B) : s ∈ 𝒱 ∧ ‖y‖ ^ 2 ≤ h :=
    ⟨mem_image_of_mem _ mem, single_le_sum (f := (‖·.2.1‖ ^ 2)) (fun _ _ => sq_nonneg _) mem⟩
  have error : 𝒞.degree + m * 0 + #𝒱 ^ 2 * h / (m * t) ≤ 𝒞.degree + ε := by
    simpa [div_mul_eq_div_div_swap] using large.le
  obtain ⟨ζ, mean, meets, -⟩ := 𝒞.exists_isMean_meetsConditions exact.pos.ne' m_pos.ne' off card_eq
    (fun s _ => multiples s) (And.imp_right bounded) (by positivity) error
  exact ⟨ζ, mean, meets⟩

theorem exists_forall_meetsConditions_dist_lt (u : 𝓞 F) {ε : ℝ} (pos : 0 < ε) :
    ∃ ξ : LimitBundleFiltration X, dist (𝒞.fibre u) (ξ.fibre (u : F)) < ε ∧ ∃ T : Finset (𝓞 F),
      ∀ {ζ Test}, 𝒞.IsMean ζ → ζ.MeetsConditions Test (𝒞.degree + 1) →
        (∀ s ∈ T, Test s (t • 𝒞.fibre s) (t * 𝒞.norm ^ 2)) → dist ζ ξ < ε := by
  obtain ⟨m, m_pos, large⟩ : ∃ m : ℕ, 0 < m ∧ 2 * (𝒞.degree + 1) / t / m < ε ^ 2 :=
    ((eventually_gt_atTop 0).and
      ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_lt_const (pow_pos pos 2))).exists
  obtain ⟨T, off, rfl⟩ := (Set.finite_singleton u).infinite_compl.exists_subset_card_eq m
  let M := #T * t
  have M_pos : 0 < M := by positivity [exact.pos]
  have close {d : ℝ} (le : d ^ 2 ≤ 2 * (𝒞.degree + 1) / M) : d < ε :=
    lt_of_pow_lt_pow_left₀ 2 pos.le
      (le.trans_lt (by simpa [M, div_mul_eq_div_div_swap] using large))
  let K := harderNarasimhanFiltration₂ (markedPointEmbedding (coe_val_injective T)) fun i => t • 𝒞.fibre i
  have value : ∑ _ : T, t * 𝒞.norm ^ 2 = M * 𝒞.norm ^ 2 := by simp [M, mul_assoc]
  have short : ‖K‖ ≤ M * 𝒞.norm := by
    grw [norm_harderNarasimhanFiltration₂_le]
    simp only [EuclideanCone.norm_smul]
    grw [𝒞.norm_fibre_le]
    simp [M, mul_assoc]
  refine ⟨M⁻¹ • K, close ?fibre, T, fun {ζ _} mean meets tests => ?_⟩
  case fibre =>
    have seen : M * 𝒞.norm ^ 2 - 𝒞.degree ≤ ⟪𝒞.fibre u, K.fibre (u : F)⟫ := value ▸
      𝒞.sum_sub_le_inner (fun i : T => exact.isCondition i) (coe_val_injective T)
        fun i eq => off i.2 (OnePoint.coe_injective eq)
    rw [fibre_smul]
    exact dist_inv_smul_sq_le M_pos (𝒞.norm_fibre_le _) ((K.norm_fibre_le _).trans short)
      (by linarith)
  have degree := meets (fun i : T => tests i i.2) (coe_val_injective T)
  have product : M * 𝒞.norm ^ 2 - (𝒞.degree + 1) ≤ ⟪ζ, K⟫ := by
    grw [← value, le_sub_comm.1 degree.degree_le]
    unfold K
    refine le_trans ?_ (parabolicDegree_le_inner_harderNarasimhanFiltration₂ _ _ ⟨_, degree⟩)
    exact le_rfl
  exact close (dist_inv_smul_sq_le M_pos mean.norm_le short product)

theorem exists_solution : ∃ Ω, 𝒞.IsMean Ω ∧ Ω.MeetsConditions 𝒞.IsCondition 𝒞.degree := by
  classical
  let δ (B : Finset (OnePoint (𝓞 F) × X × ℝ)) : ℝ := 1 / (#B + 1)
  have small : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_card_atTop_atTop
  choose ζ mean meets using fun B =>
    exact.exists_isMean_meetsConditions_finset B (ε := δ B) (by positivity)
  have cauchy : CauchySeq ζ := Metric.cauchySeq_iff'.2 fun ε pos => by
    obtain ⟨ξ, -, T, near⟩ := exact.exists_forall_meetsConditions_dist_lt 0 (half_pos pos)
    let B₀ := T.image fun s : 𝓞 F => (OnePoint.some s, t • 𝒞.fibre s, t * 𝒞.norm ^ 2)
    have late (B) (le : B₀ ⊆ B) : dist (ζ B) ξ < ε / 2 :=
      near (mean B) (MeetsConditions.mono (meets B) (by simp [δ, inv_le_one_of_one_le₀]))
        fun s mem => ⟨exact.isCondition s, le (mem_image_of_mem _ mem)⟩
    exact ⟨B₀, fun B
      le => by grw [dist_triangle_right _ _ ξ, late B le, late B₀ subset_rfl, add_halves]⟩
  obtain ⟨Ω, limit⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨Ω, { dist_le le := ?_, le_inner le := ?_ }, fun C _ s z c tests apart => ?_⟩
  · exact le_of_tendsto' (limit.dist tendsto_const_nhds) fun B => (mean B).dist_le le
  · exact ge_of_tendsto' (limit.coneInner tendsto_const_nhds) fun B => (mean B).le_inner le
  let γ (ξ : LimitBundleFiltration X) :=
    ∑ w, localParabolicDegree ((s w).map (algebraMap _ F)) (z w) ξ
  have bounds : Tendsto (fun B => γ (ζ B) - (∑ w, c w - (𝒞.degree + δ B))) atTop
      (𝓝 (γ Ω - (∑ w, c w - 𝒞.degree))) := by
    have continuous : Continuous γ := by fun_prop
    simpa using ((continuous.tendsto Ω).comp limit).sub ((small.const_add _).const_sub _)
  refine (isClosed_degreeLE X).mem_of_tendsto (limit.prodMk_nhds bounds) ?_
  filter_upwards [eventually_ge_atTop (univ.image fun w => (s w, z w, c w))] with B le
  exact meets B (fun w => ⟨tests w, le (mem_image_of_mem _ (mem_univ w))⟩) apart

theorem isMean_solution : 𝒞.IsMean 𝒞.solution := (Classical.epsilon_spec exact.exists_solution).1

theorem degreeLE_solution : 𝒞.solution.MeetsConditions 𝒞.IsCondition 𝒞.degree :=
  (Classical.epsilon_spec exact.exists_solution).2

theorem le_inner_solution (le : ∀ s : 𝓞 F, b ≤ ⟪𝒞.fibre s, o⟫) : b ≤ ⟪𝒞.solution, const o⟫ :=
  exact.isMean_solution.le_inner le

theorem fibre_solution (u : 𝓞 F) : 𝒞.solution.fibre (u : F) = 𝒞.fibre u := by
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨ξ, points, T, near⟩ := exact.exists_forall_meetsConditions_dist_lt u (half_pos pos)
  have curves : dist 𝒞.solution ξ < ε / 2 :=
    near exact.isMean_solution (MeetsConditions.mono exact.degreeLE_solution (by simp))
      fun s _ => exact.isCondition s
  grw [dist_triangle_right _ _ (ξ.fibre (u : F)), dist_fibre_le, curves, points, add_halves]

end HasFullContact

end InterpolationProblem

end Curve

namespace InterpolationProblem

variable {A : FiltrationCone F} {𝒞 : InterpolationProblem A} (P : ResiduePoint (𝓞 F)) {x y : A}
    {z : C → A}

local notation "ω" => P.redBundleFiltration 𝒞.solution

theorem HasFullContact.degreeLE_redBundleFiltration (exact : 𝒞.HasFullContact t) :
    (ω).DegreeLE 𝒞.degree := by
  simpa using P.degreeLE_redBundleFiltration_of_injective (z := Empty.elim)
    (exact.degreeLE_solution (s := Empty.elim) (c := nofun) nofun nofun) nofun

section

variable {Test : OnePoint (𝓞 F) → A → ℝ → Prop} {d ε : ℝ} {ξ : LimitBundleFiltration A}
  (meets : ξ.MeetsConditions Test (d + δ))
include meets

theorem _root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions.add_sum_le_of_condition_infty
    (hub : Test .infty (t • y) (b + d)) {s : C → 𝓞 F} (tests : ∀ w, Test (s w) (z w) (c w))
    (apart : Function.Injective fun w => P.toResidue (s w)) : letI ζ := P.redBundleFiltration ξ
    b + ∑ w, c w ≤
      t * ⟪ζ, const (P.red y)⟫ + ∑ w, localParabolicDegree (P.toResidue (s w))
        (P.red (z w)) ζ + δ := by
  set ζ := P.redBundleFiltration ξ
  let node : Option C → OnePoint (𝓞 F) := Option.map s
  have all : ∀ w, Test (node w) (w.elim (t • y) z) (w.elim (b + d) c) := Option.rec hub tests
  have all_apart : Function.Injective fun w => (node w).map P.toResidue := by
    simpa only [node, OnePoint.map, Option.map_map] using! Option.map_injective apart
  have degree : ζ.DegreeLE (localParabolicDegree .infty (P.red (t • y)) ζ +
      ∑ w, localParabolicDegree (P.toResidue (s w))
        (P.red (z w)) ζ - (b + d + ∑ w, c w - (d + δ))) := by
    simpa only [Fintype.sum_option] using!
      P.degreeLE_redBundleFiltration_of_injective (meets all (.of_comp all_apart)) all_apart
  have product : ⟪ζ, const (P.red (t • y))⟫ = t * ⟪ζ, const (P.red y)⟫ := by
    rw [P.red_smul, const_smul, EuclideanCone.inner_smul_right]
  linarith [degree.localParabolicDegree_le .infty (P.red (t • y))]

variable {P} in
theorem _root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions.le_localParabolicDegree
    (nonneg : 0 ≤ δ) {c c' : ℝ} {t' : ℝ≥0} (lt : t < t')
    (hub : Test .infty ((P.p * t) • y) (P.p * t * c - ε + d))
    {ν : Fin P.p → 𝓞 F} {z : Fin P.p → A} (linear : ∀ w, Test (ν w) (t' • z w) (t' * c' - ε))
    (residue : ∀ w, P.toResidue (ν w) = w)
    (cap : ∀ w, letI v := (P.redBundleFiltration ξ).fibre (P.toResidue (ν w))
      ⟪v, P.red (z w)⟫ + ⟪v, P.red y⟫ ≤ c' + c) (test : Test u x b) :
    b ≤ localParabolicDegree (P.toResidue u) (P.red x) (P.redBundleFiltration ξ) +
      (t' + P.p * t) * (ε + δ) / (t' - t) := by
  set ζ := P.redBundleFiltration ξ
  let g := ⟪ζ, const (P.red y)⟫
  have loses (w) : localParabolicDegree (P.toResidue (ν w)) (P.red (t' • z w)) ζ ≤
      t' * (c' + c - g) := by
    have seen : g ≤ ⟪ζ.fibre (P.toResidue (ν w)), P.red y⟫ := inner_const_le_inner_fibre ..
    grw [localParabolicDegree_le_inner_fibre, ResiduePoint.red_smul,
      EuclideanCone.inner_smul_left, inner_comm, ← cap w, seen, add_sub_cancel_right]
  have balance :
      P.p * t * c - ε + P.p • (t' * c' - ε) ≤ P.p * t * g + P.p • (t' * (c' + c - g)) + δ := by
    have apart : Function.Injective fun w => P.toResidue (ν w) := fun w w' eq =>
      Fin.ext (CharP.natCast_injOn_Iio _ P.p w.2 w'.2 (by simpa only [residue] using eq))
    grw [← Fin.sum_const, ← Fin.sum_const, ← sum_le_sum fun w _ => loses w]
    exact meets.add_sum_le_of_condition_infty P hub linear apart
  have excess : (t' - t) * (P.p * (g - c)) ≤ (1 + P.p) * (ε + δ) := by
    rw [nsmul_eq_mul, nsmul_eq_mul] at balance
    linarith [mul_nonneg P.p.cast_nonneg nonneg]
  have single : P.p * t * c - ε + b ≤
      P.p * t * g + localParabolicDegree (P.toResidue u) (P.red x) ζ + δ := by
    simpa using! meets.add_sum_le_of_condition_infty P hub (fun _ : Unit => test)
      (Function.injective_of_subsingleton _)
  have pos : (0 : ℝ) < t' - t := sub_pos.2 lt
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  linear_combination (t' - t : ℝ) * single + (t : ℝ) * excess

end

variable {P} (good : 𝒞.degree ≤ (P.redBundleFiltration 𝒞.solution).degree)
    (exact : 𝒞.HasFullContact 1)
include good exact

theorem add_inner_le_localParabolicDegree_redBundleFiltration {s : OnePoint (𝓞 F)}
    (test : 𝒞.IsCondition s x b) (y : A) :
    b + ⟪const y, 𝒞.solution⟫ ≤ localParabolicDegree (s.map P.toResidue) (P.red (x ∔ y)) ω := by
  set e := b + ⟪const y, 𝒞.solution⟫ - 𝒞.degree
  have before : 𝒞.solution.DegreeLE
      (∑ _ : Unit, localParabolicDegree (s.map (algebraMap _ F)) (x ∔ y) 𝒞.solution - e) := by
    refine (exact.degreeLE_solution (fun _ : Unit => test)
      (Function.injective_of_subsingleton _)).mono ?_
    simp only [Fintype.sum_unique]
    grw [← localParabolicDegree_add_inner_le]
    linarith
  have after : (ω).DegreeLE (localParabolicDegree (s.map P.toResidue) (P.red (x ∔ y)) ω - e) := by
    simpa using P.degreeLE_redBundleFiltration_of_injective before
      (Function.injective_of_subsingleton _)
  linarith [good.trans after.degree_le]

theorem le_localParabolicDegree_redBundleFiltration {s : OnePoint (𝓞 F)}
    (test : 𝒞.IsCondition s x b) :
    b ≤ localParabolicDegree (s.map P.toResidue) (P.red x) ω := by
  simpa [const_zero] using add_inner_le_localParabolicDegree_redBundleFiltration good exact test 0

theorem HasFullContact.norm_sq_add_le_localParabolicDegree (s : OnePoint (𝓞 F)) :
    ‖P.red (𝒞.fibre s)‖ ^ 2 + ‖ω‖ ^ 2 ≤ 2 * localParabolicDegree (s.map P.toResidue)
      (P.red (𝒞.fibre s)) ω := by
  have full : 𝒞.norm ^ 2 ≤ localParabolicDegree (s.map P.toResidue) (P.red (𝒞.fibre s)) ω := by
    simpa using le_localParabolicDegree_redBundleFiltration good exact (exact.isCondition s)
  grw [← full, P.norm_red, P.norm_redBundleFiltration,
    exact.isMean_solution.norm_le, 𝒞.norm_fibre_le,
    two_mul]
  all_goals exact EuclideanCone.norm_nonneg _

theorem HasFullContact.pair_fibre_eq_discPairing {s s' : 𝓞 F}
    (congr : P.toResidue s = P.toResidue s') (η : A) :
    (limitLatticePairing P.ideal).pair η (𝒞.fibre s') = (P.discPairing s).pair
    (const η) 𝒞.solution := by
  set x := 𝒞.fibre s'
  let B := P.discPairing (G := A) s'
  have tested : 𝒞.solution.DegreeLE
      (localParabolicDegree (s' : F) x 𝒞.solution - (𝒞.norm ^ 2 - 𝒞.degree)) := by
    simpa using! exact.degreeLE_solution (fun _ : Unit => exact.isCondition s')
      (Function.injective_of_subsingleton _)
  have reduced : (ω).degree ≤ B.pair 𝒞.solution (const x) - (𝒞.norm ^ 2 - 𝒞.degree) :=
    (P.degreeLE_redBundleFiltration_sub tested).degree_le.trans_eq
      (by rw [sub_right_comm, sub_sub_cancel])
  have same := calc B.defect 𝒞.solution (const x)
    _ ≤ 1 * ((𝒞.norm ^ 2 + 𝒞.norm ^ 2) / 2) - B.pair 𝒞.solution (const x) := by
        grw [BusemannPairing.defect, norm_const, exact.isMean_solution.norm_le, 𝒞.norm_fibre_le]
        all_goals exact EuclideanCone.norm_nonneg _
    _ ≤ 0 := by linarith
  rw [← P.discPairing_congr congr, ← P.discPairing_const, B.pair_eq_of_defect_nonpos _ same]

end InterpolationProblem

end FiltrationCone
