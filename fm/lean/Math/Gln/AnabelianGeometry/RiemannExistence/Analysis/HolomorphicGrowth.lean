import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.AnabelianGeometry.RiemannExistence.Analysis.SubMeanValue

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem growth_sec {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}
    (hp : IsCoveringMap p) (y : Y) (z : ℂ) (hz : ((p y : Base S) : ℂ) = z) (r : ℝ) (hr : 0 < r)
    (hS : ∀ w ∈ ball z r, w ∉ S) :
    ∃ s : ℂ → Y, IsLocSec p (ball z r) s ∧ s z = y := by
  haveI : ContractibleSpace (ball z r) :=
    (convex_ball z r).contractibleSpace ⟨z, mem_ball_self hr⟩
  haveI : SimplyConnectedSpace (ball z r) := SimplyConnectedSpace.ofContractible _
  haveI : LocallyPathConnectedSpace (ball z r) := isOpen_ball.locallyPathConnectedSpace
  let f : C(ball z r, Base S) :=
    ⟨fun w => ⟨(w : ℂ), hS w w.2⟩, continuous_subtype_val.subtype_mk _⟩
  have h0 : p y = f ⟨z, mem_ball_self hr⟩ := Subtype.ext hz
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := hp.existsUnique_continuousMap_lifts f ⟨z, mem_ball_self hr⟩ y h0
  refine ⟨fun w => if h : w ∈ ball z r then F ⟨w, h⟩ else y, ?_, ?_⟩
  · unfold IsLocSec
    refine ⟨isOpen_ball, ?_, ?_, ?_⟩
    · ext w
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact hS w
    · rw [continuousOn_iff_continuous_restrict]
      convert F.continuous using 1
      funext w
      show (if h : (w : ℂ) ∈ ball z r then F ⟨w, h⟩ else y) = F w
      rw [dif_pos w.2]
    · intro w hw
      show ((p (if h : w ∈ ball z r then F ⟨w, h⟩ else y) : Base S) : ℂ) = w
      rw [dif_pos hw]
      exact congrArg Subtype.val (congrFun hFp ⟨w, hw⟩)
  · show (if h : z ∈ ball z r then F ⟨z, h⟩ else y) = y
    rw [dif_pos (mem_ball_self hr)]
    exact hF0

theorem trY_nonneg_of_forall_nonneg {S : Set ℂ} {Y : Type} [TopologicalSpace Y] (p : Y → Base S) (b : Y → ℝ)
    (hb : ∀ y, 0 ≤ b y) (z : ℂ) : 0 ≤ trY p b z := by
  unfold trY
  split_ifs
  · exact le_rfl
  · exact finsum_nonneg fun y => finsum_nonneg fun _ => hb y

theorem growth_term {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}
    (exists_place_above₆ : ∀ x, (p ⁻¹' {x}).Finite) (b : Y → ℝ) (hb : ∀ y, 0 ≤ b y) (y : Y) :
    b y ≤ trY p b ((p y : Base S) : ℂ) := by
  have hS : ((p y : Base S) : ℂ) ∉ S := (p y).2
  unfold trY
  rw [dif_neg hS]
  have hx : (⟨((p y : Base S) : ℂ), hS⟩ : Base S) = p y := rfl
  rw [hx, finsum_mem_eq_finite_toFinset_sum _ (exists_place_above₆ (p y))]
  exact Finset.single_le_sum (fun j _ => hb j)
    ((exists_place_above₆ (p y)).mem_toFinset.2 (Set.mem_preimage.2 (Set.mem_singleton _)))

theorem growth {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (K : Set ℂ) (hK : IsCompact K) (hK0 : K.Nonempty) (u : Y → ℂ)
    (hu : IsHolomorphicOnCover p {y | ((p y : Base S) : ℂ) ∉ K} u)
    (hi : Integrable (fun z : ℂ => trY p (fun y => ‖u y‖ ^ 2) z / (1 + ‖(z : ℂ)‖ ^ 2))) :
    ∃ C : ℝ, ∀ y : Y, ((p y : Base S) : ℂ) ∉ K →
      ‖u y‖ * min 1 (infDist ((p y : Base S) : ℂ) (S ∪ K)) ≤ C * (1 + ‖((p y : Base S) : ℂ)‖) := by
  obtain ⟨_, hcov, exists_place_above₆⟩ := hc
  have hu' := hu
  unfold IsHolomorphicOnCover at hu'
  obtain ⟨-, -, hhol⟩ := hu'
  have hgnn : ∀ w : ℂ, 0 ≤ trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2) := fun w =>
    div_nonneg (trY_nonneg_of_forall_nonneg p _ (fun _ => by positivity) w) (by positivity)
  set M : ℝ := ∫ w : ℂ, trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2) with hM
  have hM0 : 0 ≤ M := integral_nonneg hgnn
  refine ⟨Real.sqrt (8 * M), fun y hy => ?_⟩
  set z : ℂ := ((p y : Base S) : ℂ) with hz
  set r : ℝ := min 1 (infDist z (S ∪ K)) with hr
  have hr0 : 0 ≤ r := le_min zero_le_one infDist_nonneg
  have hC0 : 0 ≤ Real.sqrt (8 * M) * (1 + ‖z‖) := by positivity
  rcases hr0.eq_or_lt with h | hrpos
  · rw [← h, mul_zero]
    exact hC0
  have hr1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have hrle : r ≤ infDist z (S ∪ K) := by rw [hr]; exact min_le_right _ _
  have hball : ∀ w ∈ ball z r, w ∉ S ∪ K := fun w hw =>
    notMem_of_dist_lt_infDist (x := z)
      (by rw [dist_comm]; exact lt_of_lt_of_le (mem_ball.1 hw) hrle)
  obtain ⟨s, hs, hsy⟩ := growth_sec hcov y z hz.symm r hrpos
    (fun w hw hwS => hball w hw (Or.inl hwS))
  have hs' := hs
  unfold IsLocSec at hs'
  obtain ⟨-, -, -, hsp⟩ := hs'
  have hsub : s '' ball z r ⊆ {y | ((p y : Base S) : ℂ) ∉ K} := by
    rintro _ ⟨w, hw, rfl⟩
    show ((p (s w) : Base S) : ℂ) ∉ K
    rw [hsp w hw]
    exact fun hK' => hball w hw (Or.inr hK')
  have hdiff : DifferentiableOn ℂ (u ∘ s) (ball z r) := hhol _ s hs hsub
  set ρ : ℝ := r / 2 with hρ
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ ≤ 1 / 2 := by rw [hρ]; linarith
  have hdiffρ : DifferentiableOn ℂ (u ∘ s) (closedBall z ρ) :=
    hdiff.mono (closedBall_subset_ball (by linarith))
  have hmean := sq_le_avg (u ∘ s) z ρ hρpos hdiffρ
  simp only [Function.comp_apply, hsy] at hmean
  set Q : ℝ := 1 + (‖z‖ + 1) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hint1 : IntegrableOn (fun w => ‖u (s w)‖ ^ 2) (ball z ρ) :=
    ((hdiffρ.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      ball_subset_closedBall
  have hint2 : IntegrableOn
      (fun w => Q * (trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2))) (ball z ρ) :=
    (hi.const_mul Q).integrableOn
  have hpt : ∀ w ∈ ball z ρ,
      ‖u (s w)‖ ^ 2 ≤ Q * (trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2)) := by
    intro w hw
    have hwr : w ∈ ball z r := ball_subset_ball (by linarith) hw
    have h1 : ‖u (s w)‖ ^ 2 ≤ trY p (fun y => ‖u y‖ ^ 2) w := by
      have := growth_term exists_place_above₆ (fun y => ‖u y‖ ^ 2) (fun _ => by positivity) (s w)
      rwa [hsp w hwr] at this
    have hw1 : ‖w - z‖ < ρ := mem_ball_iff_norm.1 hw
    have hwn : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_sub_norm_le w z
      linarith
    have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
    have hle : 1 + ‖w‖ ^ 2 ≤ Q := by
      rw [hQ]
      nlinarith [norm_nonneg w, norm_nonneg z, hwn]
    have htr := trY_nonneg_of_forall_nonneg p (fun y => ‖u y‖ ^ 2) (fun _ => by positivity) w
    have hden' : 1 + ‖w‖ ^ 2 ≠ 0 := hden.ne'
    calc ‖u (s w)‖ ^ 2 ≤ trY p (fun y => ‖u y‖ ^ 2) w := h1
      _ = (trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2)) * (1 + ‖w‖ ^ 2) := by
          field_simp
      _ ≤ (trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2)) * Q :=
          mul_le_mul_of_nonneg_left hle (div_nonneg htr hden.le)
      _ = Q * (trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2)) := by ring
  have hI : ∫ w in ball z ρ, ‖u (s w)‖ ^ 2 ≤ Q * M := by
    calc ∫ w in ball z ρ, ‖u (s w)‖ ^ 2
        ≤ ∫ w in ball z ρ, Q * (trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2)) :=
          setIntegral_mono_on hint1 hint2 measurableSet_ball hpt
      _ = Q * ∫ w in ball z ρ, trY p (fun y => ‖u y‖ ^ 2) w / (1 + ‖w‖ ^ 2) :=
          integral_const_mul _ _
      _ ≤ Q * M :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hi (Filter.Eventually.of_forall fun w => hgnn w)) hQ0
  have hpos : 0 < Real.pi * ρ ^ 2 := mul_pos Real.pi_pos (pow_pos hρpos 2)
  have hy2 : ‖u y‖ ^ 2 ≤ (Real.pi * ρ ^ 2)⁻¹ * (Q * M) :=
    le_trans hmean (mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hpos.le))
  have h3 : Real.pi * ρ ^ 2 * ‖u y‖ ^ 2 ≤ Q * M := (le_inv_mul_iff₀ hpos).1 hy2
  have hA : ρ ^ 2 * ‖u y‖ ^ 2 ≤ Real.pi * ρ ^ 2 * ‖u y‖ ^ 2 := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
  have hQle : Q ≤ 2 * (1 + ‖z‖) ^ 2 := by
    rw [hQ]
    nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  have hB : Q * M ≤ 2 * (1 + ‖z‖) ^ 2 * M := mul_le_mul_of_nonneg_right hQle hM0
  have hr2 : r = 2 * ρ := by rw [hρ]; ring
  have hkey : (‖u y‖ * r) ^ 2 ≤ (Real.sqrt (8 * M) * (1 + ‖z‖)) ^ 2 := by
    rw [mul_pow (Real.sqrt (8 * M)), Real.sq_sqrt (by linarith), hr2]
    nlinarith [hA, h3, hB]
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hkey hC0)

end NonPolarizableAndCovers

end
