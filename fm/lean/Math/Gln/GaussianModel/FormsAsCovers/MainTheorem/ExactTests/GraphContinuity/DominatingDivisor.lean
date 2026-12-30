import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic

namespace FormsAsCovers.Summit.Exact.Steady
open Finset Filter Topology Metric
open Grand.Limit (Divisors IsConvex IsOperation clip)
open FormsAsCovers.Graph (IsDivisor)
open FormsAsCovers.Near.Copy (whole isWhole)
variable {ι A P : Type} [Fintype ι] {η : ℝ} {ψ : (ι → ℝ) → ℝ}

variable (η ψ) in
def Gentle : Prop := ∀ t, ‖t‖ ≤ 1 → |ψ t| ≤ η ∧ ∃ ℓ : (ι → ℝ) →L[ℝ] ℝ, ‖ℓ‖ ≤ η ∧ ∀ s, ‖s‖ ≤ 1 → |ψ s - ψ t - ℓ (s - t)| ≤ η * ‖s - t‖ ^ 2

theorem Gentle.neg (h : Gentle η ψ) : Gentle η (-ψ) := fun t l => let ⟨a, ℓ, b, c⟩ := h t l
  ⟨by simpa, -ℓ, by simpa, fun s l => le_of_eq_of_le (by rw [← abs_neg]; congr 1; simp; ring) (c s l)⟩

theorem eventually_gentle [NormedAddCommGroup A] [NormedSpace ℝ A] {Ψ : A → (ι → ℝ) → ℝ} {o : A} (s : ∀ t, ContDiffAt ℝ 2 ↿Ψ (o, t)) (z : Ψ o = 0) (p : 0 < η) :
    ∀ᶠ a in 𝓝 o, Gentle η (Ψ a) := by
  have s₁ t : ContDiffAt ℝ 1 (fun q : A × _ => fderiv ℝ (Ψ q.1) q.2) (o, t) :=
    .fderiv (n := 2) (ContDiffAt.comp (g := ↿Ψ) (f := fun q : (A × _) × _ => (q.1.1, q.2)) _ (s t) (by fun_prop)) contDiffAt_snd le_rfl
  have s₂ t : ContDiffAt ℝ 0 (fun q : A × _ => fderiv ℝ (fderiv ℝ (Ψ q.1)) q.2) (o, t) :=
    .fderiv (n := 1) (ContDiffAt.comp (g := fun q : A × _ => fderiv ℝ (Ψ q.1) q.2) (f := fun q : (A × _) × _ => (q.1.1, q.2)) _ (s₁ t) (by fun_prop)) contDiffAt_snd le_rfl
  filter_upwards [(isCompact_closedBall (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := o) (P := fun a t =>
    DifferentiableAt ℝ (Ψ a) t ∧ DifferentiableAt ℝ (fderiv ℝ (Ψ a)) t ∧ ‖Ψ a t‖ ≤ η ∧ ‖fderiv ℝ (Ψ a) t‖ ≤ η ∧ ‖fderiv ℝ (fderiv ℝ (Ψ a)) t‖ ≤ η) fun t _ => by
      filter_upwards [(s t).eventually (by simp), (s₁ t).eventually (by simp), (s t).continuousAt.norm.eventually_le_const (u := η) (by simpa [Function.HasUncurry.uncurry, z]),
        (s₁ t).continuousAt.norm.eventually_le_const (u := η) (by simpa [z]), ((s₂ t).continuousAt.norm (E := (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)).eventually_le_const (u := η)
          (by simp only [z, fderiv_zero, Pi.zero_apply]; exact ContinuousLinearMap.opNorm_zero.trans_lt p)] with q a b c d e
      have line : DifferentiableAt ℝ (fun t => (q.1, t)) q.2 := by fun_prop
      exact ⟨((a.differentiableAt (by simp)).comp q.2 line :), ((b.differentiableAt (by simp)).comp q.2 line :), c, d, e⟩] with a h t l
  rw [← mem_closedBall_zero_iff] at l
  refine ⟨(h t l).2.2.1, _, (h t l).2.2.2.1, fun r k => ?_⟩
  rw [sq, ← mul_assoc]
  exact ((convex_closedBall 0 1).inter (convex_closedBall t ‖r - t‖)).norm_image_sub_le_of_norm_fderiv_le' (fun x m => (h x m.1).1)
    (fun x m => ((convex_closedBall 0 1).norm_image_sub_le_of_norm_fderiv_le (h · · |>.2.1) (h · · |>.2.2.2.2) l m.1).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 m.2) p.le)) ⟨l, by simp⟩ ⟨mem_closedBall_zero_iff.2 k, mem_closedBall_iff_norm.2 le_rfl⟩

theorem exists_gentle [Divisors P] {z : P → ℝ} {u : ι → P → ℝ} (dz : IsDivisor z) (pz : 0 ≤ z) (du : ∀ a, IsDivisor (u a)) :
    ∃ H, IsConvex H ∧ ∀ η > 0, ∀ ψ, Gentle η ψ → ∃ v, (whole P).Dominates (η • H) v ∧ ∀ p t, ‖t‖ ≤ 1 → (∀ a, u a p = z p * t a) → v p = z p * ψ t := by
  classical
  obtain ⟨t, le, div, eq⟩ : ∃ t : P → ι → ℝ, (∀ p, ‖t p‖ ≤ 1) ∧ (∀ a, IsDivisor fun p => z p * t p a) ∧ ∀ p s, ‖s‖ ≤ 1 → (∀ a, u a p = z p * s a) → z p ≠ 0 → t p = s := by
    refine ⟨fun p a => max (-1) (min (u a p / z p) 1), fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => abs_le.2 (by simp), fun a => ?_, fun p s l e ne => funext fun a => ?_⟩
    · convert dz.neg.max ((du a).min dz) using 2 with p
      obtain e | ne := eq_or_ne (z p) 0
      · simp [e]
      simp [mul_max_of_nonneg _ _ (pz p), mul_min_of_nonneg _ _ (pz p), mul_div_cancel₀ _ ne]
    simp [e, ne, abs_le.1 ((norm_le_pi_norm s a).trans l)]
  have entry p a : |t p a| ≤ 1 := (norm_le_pi_norm _ a).trans (le p)
  let w (a : Option ι) (p : P) := z p * a.elim 1 (t p)
  choose G dom using fun a => Tests.Space.exists_dominates (Y := whole P) (u := w a) (isWhole.div.2 (by cases a; exacts [by simpa [w], div _]))
  have main {η ψ} (pos : 0 < η) (h : Gentle η ψ) : IsConvex fun p => η * (3 + Fintype.card ι) * ∑ a, G a p + z p * (ψ (t p) + η * ∑ a, t p a ^ 2) := by
    refine IsOperation.convex (u := w) (fun p => ?_) fun a => ⟨(dom a).1, (dom a).2⟩
    obtain ⟨small, ℓ, norm, near⟩ := h _ (le p)
    have up {s} (l : ‖s‖ ≤ 1) : |ℓ s| ≤ η := (ℓ.unit_le_opNorm s l).trans norm
    have sum q : ∑ a : Option ι, a.elim (ψ (t p) - ℓ (t p) - η * ∑ a, t p a ^ 2) (fun a => ℓ (Pi.single a 1) + 2 * η * t p a) * w a q =
        z q * (ψ (t p) + ℓ (t q - t p) + η * ∑ a, t q a ^ 2 - η * ∑ a, (t q a - t p a) ^ 2) := by
      rw [map_sub, show ℓ (t q) = ∑ a, t q a * ℓ (Pi.single a 1) by simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← pi_eq_sum_univ']]
      simp only [Fintype.sum_option, w, Option.elim, mul_left_comm _ (z q), ← mul_sum, sub_sq, sum_add_distrib, sum_sub_distrib, add_mul, mul_assoc, mul_comm (t q _)]; ring
    have : (0 : ℝ) ≤ η * Fintype.card ι := by positivity
    refine ⟨_, fun a => ?_, by rw [sum]; simp, fun q => (sum q).trans_le (mul_le_mul_of_nonneg_left ?_ (pz q))⟩
    · obtain _ | a := a
      · have : ∑ a, t p a ^ 2 ≤ Fintype.card ι := (sum_le_sum fun a _ => (sq_le_one_iff_abs_le_one _).2 (entry p a)).trans (by simp)
        grw [Option.elim, abs_sub, abs_sub, small, up (le p), abs_of_nonneg (by positivity), this]; linarith
      grw [Option.elim, abs_add_le, up (by simp [Pi.norm_single]), abs_mul, entry, abs_of_pos (by positivity)]; linarith
    have : ‖t q - t p‖ ^ 2 ≤ ∑ a, (t q a - t p a) ^ 2 := (Real.le_sqrt (norm_nonneg _) (by positivity)).1 <| (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      Real.abs_le_sqrt (single_le_sum (f := fun a => (t q a - t p a) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a))
    linarith [(abs_le.1 (near _ (le q))).1, mul_le_mul_of_nonneg_left this pos.le]
  refine ⟨_, main (ψ := 0) one_pos fun _ _ => ⟨by simp, 0, by simp⟩, fun η pos ψ h => ⟨fun p => z p * ψ (t p),
    ⟨(main pos h).congr fun _ => by dsimp; ring, (main pos h.neg).congr fun _ => by dsimp; ring⟩, fun p s l e => ?_⟩⟩
  by_cases ne : z p = 0 <;> simp [ne, eq p s l e]

end FormsAsCovers.Summit.Exact.Steady
