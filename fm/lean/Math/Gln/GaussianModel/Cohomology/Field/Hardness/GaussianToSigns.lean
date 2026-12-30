import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique
import Gln.GaussianModel.Ramanujan.Pigeonhole.Width
noncomputable section
namespace GaussianCohomology.Fields
open MeasureTheory ProbabilityTheory Finset GaussianFoundations RamanujanBound
open Maass.HardSubspace₂.Permutations (gauss)
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_mul (a b : Bool) : sign a * sign b = sign (a == b) := by cases a <;> cases b <;> simp [sign]

theorem expect_flip (b : I → Bool) (F : (I → ℝ) → ℝ) : (𝔼 e : I → Bool, F fun i => sign (e i) * sign (b i)) = 𝔼 e : I → Bool, F fun i => sign (e i) :=
  Fintype.expect_bijective (fun e i => e i == b i) (Function.Involutive.bijective fun e => funext fun i => by dsimp only; cases e i <;> cases b i <;> rfl) _ _ (by simp only [sign_mul, implies_true])

theorem expect_sq (c : I → ℝ) : 𝔼 e : I → Bool, (∑ i, sign (e i) * c i) ^ 2 = ∑ i, c i ^ 2 := by
  have (i j : I) : 𝔼 e : I → Bool, sign (e i) * sign (e j) = if i = j then 1 else 0 := by
    split_ifs with h
    · simp only [h, sign_mul]; simp [sign]
    · have := expect_flip (fun l => decide (i = l)) fun x => x i * x j
      simp only [h, decide_true, decide_false, show sign true = 1 from rfl, show sign false = -1 from rfl, mul_one, mul_neg, expect_neg_distrib] at this
      linarith
  simp only [sq, sum_mul_sum, expect_sum_comm, mul_mul_mul_comm _ (c _), ← expect_mul, this]; simp

variable (w : Seminorm ℝ (I → ℝ))

theorem contraction {τ : ℝ} (pos : 0 ≤ τ) {c : I → ℝ} (h : ∀ i, |c i| ≤ τ) :
    (𝔼 e : I → Bool, w fun i => sign (e i) * c i) ≤ τ * 𝔼 e : I → Bool, w fun i => sign (e i) := by
  obtain ⟨v, m, l⟩ := ((∑ e : I → Bool, w.comp (.mulLeft ℝ fun i => sign (e i))).convexOn.exists_ge_of_mem_convexHull (Set.subset_univ _))
    (mem_convexHull_pi (x := c) (s := .univ) (t := fun _ => {-τ, τ}) fun i _ => by rw [convexHull_pair, segment_eq_Icc (by simpa)]; exact abs_le.1 (h i))
  have (i : I) : ∃ b, v i = sign b * τ := by simpa [sign] using m i trivial
  choose b e using this
  rw [← expect_flip b w, mul_expect, expect_eq_sum_div_card, expect_eq_sum_div_card]
  gcongr ?_ / _
  simp only [_root_.sum_apply, Seminorm.comp_apply] at l
  refine l.trans (sum_le_sum fun a _ => le_of_eq ?_)
  rw [← Real.norm_of_nonneg pos, ← map_smul_eq_mul]; congr 1; ext i; simp [e]; ring

theorem exists_integral_gauss_le_expect_sign {δ : ℝ} (pos : 0 < δ) : ∃ τ ≥ (1 : ℝ), ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (w : Seminorm ℝ (I → ℝ)), ∀ C ≥ 0,
    (∀ c : I → ℝ, (𝔼 e : I → Bool, w fun i => sign (e i) * c i) ≤ C * √(∑ i, c i ^ 2)) →
    ∫ x, w x ∂gauss I ≤ τ * (𝔼 e : I → Bool, w fun i => sign (e i)) + C * (δ * √(Fintype.card I)) := by
  have four : Integrable (fun x : ℝ => ‖x‖ ^ 4) (gaussianReal 0 1) := (memLp_id_gaussianReal' (4 : ℕ) (by simp)).integrable_norm_pow'
  obtain ⟨τ, one, big⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and (((Filter.tendsto_pow_atTop two_ne_zero).const_div_atTop
    (∫ x, ‖x‖ ^ 4 ∂gaussianReal 0 1)).eventually_le_const (pow_pos pos 2))).exists
  refine ⟨τ, one, fun {I} _ _ _ w C c0 h => ?_⟩
  have m : 0 ≤ 𝔼 e : I → Bool, w fun i => sign (e i) := expect_nonneg (by simp)
  by_cases int : Integrable w (gauss I); swap; · rw [integral_undef int]; positivity
  have keep (e : I → Bool) : MeasurePreserving (fun x i => sign (e i) * x i) (gauss I) (gauss I) :=
    measurePreserving_pi _ _ fun i => ⟨by fun_prop, (gaussianReal_map_const_mul _).trans (by cases e i <;> simp [sign])⟩
  have i (e : I → Bool) : Integrable (fun x => w fun i => sign (e i) * x i) (gauss I) := (keep e).integrable_comp_of_integrable int
  have eq (e : I → Bool) : ∫ x, (w fun i => sign (e i) * x i) ∂gauss I = ∫ x, w x ∂gauss I := by
    rw [← integral_map (f := w) (keep e).aemeasurable (by rw [(keep e).map_eq]; exact int.1), (keep e).map_eq]
  have j (i : I) : Integrable (fun x => ‖x i‖ ^ 4 / τ ^ 2) (gauss I) := (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).integrable_comp_of_integrable (four.div_const _)
  have tail : ∫ x, ∑ i, ‖x i‖ ^ 4 / τ ^ 2 ∂gauss I ≤ (δ * √(Fintype.card I)) ^ 2 := by
    rw [integral_finsetSum _ fun i _ => j i]
    refine (sum_le_card_nsmul _ _ (δ ^ 2) fun i _ => ?_).trans (by simp [mul_pow, mul_comm])
    rwa [integral_div, integral_comp_eval (μ := fun _ : I => gaussianReal 0 1) (i := i) four.1]
  have p : 0 < δ * √(Fintype.card I) := by positivity
  generalize δ * √(Fintype.card I) = a at *
  have bound (x : I → ℝ) : (𝔼 e : I → Bool, w fun i => sign (e i) * x i) ≤
      τ * (𝔼 e : I → Bool, w fun i => sign (e i)) + C * a / 2 + C / (2 * a) * ∑ i, ‖x i‖ ^ 4 / τ ^ 2 := by
    have (i : I) : ∃ t, |x i - t| ≤ τ ∧ t ^ 2 ≤ ‖x i‖ ^ 4 / τ ^ 2 := by
      obtain l | l := le_total |x i| τ
      · exact ⟨0, by simpa, by simp; positivity⟩
      · exact ⟨x i, by simp; positivity, by grw [le_div_iff₀ (by positivity), l, ← sq_abs, ← pow_add]; rfl⟩
    choose t u v using this
    have s : √(∑ i, t i ^ 2) ≤ a / 2 + (∑ i, ‖x i‖ ^ 4 / τ ^ 2) / (2 * a) := by
      grw [← sum_le_sum fun i _ => v i]
      have := two_mul_le_add_sq a √(∑ i, t i ^ 2)
      rw [Real.sq_sqrt (by positivity)] at this; field_simp; linarith
    refine (expect_le_expect fun e _ => le_of_eq_of_le (by congr 1; ext; simp; ring)
      (map_add_le_add w (fun i => sign (e i) * (x i - t i)) fun i => sign (e i) * t i)).trans ?_
    grw [expect_add_distrib, contraction w (by positivity) u, h, s]; exact le_of_eq (by ring)
  simp only [expect_eq_sum_div_card _ fun e : I → Bool => w fun i => sign (e i) * _] at bound
  have k := (integrable_finsetSum univ fun i _ => j i).const_mul (C / (2 * a))
  have := integral_mono ((integrable_finsetSum univ fun e _ => i e).div_const _) ((integrable_const _).add k) bound
  grw [integral_div, integral_finsetSum _ fun e _ => i e, integral_add' (integrable_const _) k, integral_const_mul, tail] at this
  simp [eq] at this
  exact this.trans_eq (by field_simp; ring)

variable {σ : Type} [Fintype σ] {n : ℕ}

def score (ξ : σ × Fin n → ℝ) (s : σ → Fin n → Bool) (π : Equiv.Perm σ) : ℝ := (∑ p, ξ p * sign (s (π p.1) p.2)) / √(Fintype.card σ)

theorem exists_signs {K : ℝ} (pos : 0 < K) : ∃ K' ≥ K, ∀ {L : Lin} [Ranked L] {σ α : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype α] [Nonempty α] {n : ℕ}
    [NeZero n] {y : GaussianFoundations.Flag (L.Sub α)} {π : α → Equiv.Perm σ} {s : σ → Fin n → Bool}, normalisedDist y 0 ≤ 1 →
    √n / K ≤ ∫ ξ, (wid y fun a => score ξ s (π a)) ∂gauss _ → √n / K' ≤ 𝔼 ξ, wid y fun a => matchSum ξ s (π a) := by
  obtain ⟨τ, one, h⟩ := exists_integral_gauss_le_expect_sign (δ := 1 / (4 * K)) (by positivity)
  refine ⟨2 * τ * K, by nlinarith, fun {L} _ {σ α} _ _ _ _ _ {n} _ {y π s} le wide => ?_⟩
  let w : Seminorm ℝ (σ × Fin n → ℝ) := .of (fun ξ => wid y fun a => score ξ s (π a))
    (fun u v => by simpa [score, add_mul, sum_add_distrib, add_div, Pi.add_def] using width_add_le y (fun a => score u s (π a)) fun a => score v s (π a)) fun c u => by
      rw [← width_const_mul _ _ (norm_nonneg c)]
      obtain e | e := abs_choice c
      · simp [e, score, mul_assoc, ← mul_sum, mul_div_assoc]
      · rw [← width_neg]; simp [e, score, mul_assoc, ← mul_sum, mul_div_assoc, Pi.neg_def]
  have r : 0 < √(Fintype.card σ) := by positivity
  have := wide.trans <| h w (2 / √(Fintype.card σ)) (by positivity) fun c => by
    refine le_of_sq_le_sq ((by simpa using expect_mul_sq_le_sq_mul_sq univ (fun e : _ → Bool => w fun i => sign (e i) * c i) 1 :
      _ ≤ 𝔼 e : _ → Bool, (w fun i => sign (e i) * c i) ^ 2).trans ?_) (by positivity)
    refine (expect_le_expect fun e _ => pow_le_pow_left₀ (apply_nonneg w _) ((width_le_mul_ndist y _).trans (mul_le_of_le_one_right (by positivity) le)) 2).trans ?_
    have sq (b) : sign b ^ 2 = 1 := by cases b <;> simp [sign]
    simp only [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← mul_expect]
    rw [expect_comm]
    simp only [score, div_pow, ← expect_div, mul_assoc, expect_sq, mul_pow, sq, mul_one, Fintype.expect_const]; exact le_of_eq (by ring)
  rw [Fintype.expect_equiv (.curry ..) (fun e => w fun i => sign (e i)) (fun ξ => wid y fun a => matchSum ξ s (π a)) fun e => congrArg (wid y) (funext fun a => by
    simp only [score, sign_mul, Fintype.sum_prod_type]; simp [matchSum, sign])] at this
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)] at this
  field_simp at this ⊢; linarith

end GaussianCohomology.Fields
