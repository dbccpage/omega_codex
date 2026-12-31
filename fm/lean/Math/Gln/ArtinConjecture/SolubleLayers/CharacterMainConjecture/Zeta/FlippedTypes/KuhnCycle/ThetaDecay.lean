import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ConeIntegrals
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.KuhnCycle
open Cones MeasureTheory Matrix Metric
variable {A : Type} [AddCommGroup A] {n : ℕ} {f : A → ℂ}

theorem parts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Nonempty I] (z : A →+ E) {a : I → A}
    (kill : ∀ x, ∑ i, f (x + a i) = 0) {δ : ℝ} (hδ : ∀ i, ‖z (a i)‖ ≤ δ) (N : ℕ) {G : E → ℂ} (hG : Differentiable ℂ G) {B : A → ℝ} {b}
    (hB : HasSum B b) (le : ∀ x, ∀ y, dist y (z x) ≤ N → ‖f x * G y‖ ≤ B x) : ‖∑' x, f x * G (z x)‖ ≤ (2 * δ) ^ N * b := by
  induction N generalizing G B b with
  | zero => simpa using tsum_of_norm_bounded hB fun x => le x (z x) (by simp)
  | succ N ih =>
  push_cast at le
  have le1 : ∀ v, ‖v‖ ≤ 1 → ∀ x, ‖f x * G (z x - v)‖ ≤ B x := fun v h x => le x _ (le_add_of_nonneg_of_le N.cast_nonneg (by simpa))
  have le0 : ∀ x, ‖f x * G (z x)‖ ≤ B x := by simpa using le1 0
  obtain h | h := le_or_gt 1 δ
  · have := tsum_of_norm_bounded hB le0
    exact this.trans (le_mul_of_one_le_left ((norm_nonneg _).trans this) (one_le_pow₀ (by linarith)))
  have sm := fun i => hB.summable.of_norm_bounded (le1 _ ((hδ i).trans h.le))
  have k := fun i => ih (G := fun y => G y - G (y - z (a i))) (by fun_prop) (hB.mul_left (2 * δ)) fun x y hy => by
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := y) (R₁ := 1) (R₂ := B x + B x) (z := y - z (a i))
      (hG.const_mul (f x)).differentiableOn (fun w hw => (dist_le_norm_add_norm _ _).trans (add_le_add
        (le x w (by linarith [dist_triangle w y (z x), mem_ball.1 hw])) (le x y (by linarith)))) (by simpa using (hδ i).trans_lt h)
    rw [dist_eq_norm', ← mul_sub, dist_self_sub_left] at this
    nlinarith [hδ i, (norm_nonneg _).trans (le0 x)]
  simp only [mul_sub, (hB.summable.of_norm_bounded le0).tsum_sub (sm _)] at k
  have z0 : ∑ i, ∑' x, f x * G (z x - z (a i)) = 0 :=
    (hasSum_sum fun i _ => (Equiv.addRight (a i)).hasSum_iff.2 (sm i).hasSum).unique (by simp [← Finset.sum_mul, kill])
  simpa [z0, Fintype.card_pos, pow_succ, mul_assoc] using norm_sum_le_of_le Finset.univ fun i _ => k i

theorem gauss_le (k N : ℕ) : ∃ C : ℝ, ∀ u p q : ℂ, dist p u ≤ N → dist q (star u) ≤ N →
    ‖q ^ k * Complex.exp (-(p * q))‖ ≤ Real.exp (C - ‖u‖) := ⟨k * N + N * N + (k + 2 * N + 1) ^ 2 / 4, fun u p q a b => by
  rw [dist_eq_norm] at a b
  have q1 : ‖q‖ ≤ ‖u‖ + N := by linarith [norm_le_insert' q (star u), norm_star u]
  have : ‖(p - u) * q + u * (q - star u)‖ ≤ N * (‖u‖ + N) + ‖u‖ * N := norm_add_le_of_le (norm_mul_le_of_le a q1) (norm_mul_le_of_le le_rfl b)
  rw [show (p - u) * q + u * (q - star u) = p * q - (‖u‖ ^ 2 : ℝ) by push_cast; rw [← Complex.mul_conj', Complex.star_def]; ring] at this
  replace this := (abs_le.1 ((Complex.abs_re_le_norm _).trans this)).1
  rw [Complex.sub_re, Complex.ofReal_re] at this
  grw [norm_mul, norm_pow, Complex.norm_exp, q1.trans ((lt_add_one _).le.trans (Real.add_one_le_exp _))]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Complex.neg_re]
  linarith [sq_nonneg (k + 2 * N + 1 - 2 * ‖u‖)]⟩

variable (z : A →+ Fin (n + 1) → ℂ) (e k : Fin (n + 1) → ℕ)

structure Adm (f : A → ℂ) : Prop where
  zero : ∀ x, z x = 0 → f x = 0
  sum : ∃ c : ℕ, ∀ r : ℝ, r ≤ -c → Summable fun x => ‖f x‖ * ‖z x‖ ^ r
  kill : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∀ x, ∑ i, f (x + a i) = 0

def tm (h : Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℂ) : ℂ :=
  ∏ σ, h σ ^ e σ * star (l σ) ^ k σ * Complex.exp (-(l σ * (h σ * star (l σ))))

def theta (f : A → ℂ) (h : Fin (n + 1) → ℝ) : ℂ := ∑' x, f x * tm e k h (z x)

variable {z}

theorem Adm.bound (a : Adm z f) (R : ℝ) (m : ℤ) : ∃ C : ℝ, ∀ h ∈ orth _, ∀ ρ, (∀ σ, |(h σ).log / 2 - ρ| ≤ R) →
    (Summable fun x => f x * tm e k h (z x)) ∧ ‖theta z e k f h‖ ≤ C * Real.exp (m * ρ) := by
  obtain ⟨c, hc⟩ := a.sum
  obtain ⟨I, _, _, v, kill⟩ := a.kill
  obtain ⟨D, hD⟩ := Finite.exists_le fun i => ‖z (v i)‖
  obtain ⟨N, M, hM, rfl⟩ : ∃ N M : ℕ, c ≤ M ∧ m = ∑ σ, (2 * e σ - k σ : ℤ) + N - M := by
    generalize ∑ σ, (2 * e σ - k σ : ℤ) = t
    exact ⟨c + (m - t).toNat, c + (t - m).toNat, by omega⟩
  obtain ⟨b, hb⟩ := hc (-M) (by simpa)
  choose C hC using fun σ => gauss_le (k σ) N
  refine ⟨Real.exp (∑ σ, |(2 * e σ - k σ : ℝ)| * R) * (2 * Real.exp R * D) ^ N * Real.exp (∑ σ, C σ) * M.factorial * Real.exp R ^ M * b,
    fun h pos ρ near => ?_⟩
  obtain ⟨η, near, hη⟩ : ∃ η : _ → ℝ, (∀ σ, |η σ - ρ| ≤ R) ∧ ∀ σ, h σ = Real.exp (η σ) ^ 2 :=
    ⟨_, near, fun σ => by rw [sq, ← Real.exp_add, add_halves, Real.exp_log (pos σ)]⟩
  let w : A →+ Fin (n + 1) → ℂ × ℂ := .mk' (fun x σ => (Real.exp (η σ) * z x σ, star (Real.exp (η σ) * z x σ)))
    fun _ _ => funext fun _ => by simp only [map_add, Pi.add_apply, mul_add, star_add]; rfl
  let G (y : Fin (n + 1) → ℂ × ℂ) := ∏ σ, (y σ).2 ^ k σ * Complex.exp (-((y σ).1 * (y σ).2))
  have eq : ∀ x, f x * tm e k h (z x) = Real.exp (∑ σ, (2 * e σ - k σ) * η σ) * (f x * G (w x)) := fun x => by
    rw [mul_left_comm, Real.exp_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun σ _ => ?_)
    simp only [w, AddMonoidHom.mk'_apply, hη, sub_mul, two_mul, add_mul, Real.exp_sub, Real.exp_add, Real.exp_nat_mul]
    have := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero (η σ))
    generalize Real.exp (η σ) = t at *
    simp [mul_pow]; field_simp; ring
  have le : ∀ x y, dist y (w x) ≤ N → ‖f x * G y‖ ≤
      Real.exp (∑ σ, C σ) * M.factorial / Real.exp (ρ - R) ^ M * (‖f x‖ * ‖z x‖ ^ (-M : ℝ)) := fun x y hy => by
    by_cases x0 : z x = 0; · simp [a.zero x x0]
    have p := norm_pos_iff.2 x0
    have h1 : ‖G y‖ ≤ ∏ σ, Real.exp (C σ - ‖Real.exp (η σ) * z x σ‖) := (norm_prod ..).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun σ _ => (max_le_iff.1 ((dist_le_pi_dist y (w x) σ).trans hy)).elim (hC σ _ _ _))
    have h2 : Real.exp (ρ - R) * ‖z x‖ ≤ ∑ σ, ‖Real.exp (η σ) * z x σ‖ := by
      rw [← norm_smul_of_nonneg (Real.exp_nonneg _), pi_norm_le_iff_of_nonempty]
      refine fun σ => le_trans ?_ (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ σ))
      simp only [Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      gcongr; linarith [abs_le.1 (near σ)]
    grw [norm_mul, h1, ← Real.exp_sum, Finset.sum_sub_distrib, ← h2, Real.exp_sub,
      ← Real.pow_div_factorial_le_exp (Real.exp (ρ - R) * ‖z x‖) (by positivity) M]
    rw [Real.rpow_neg p.le, Real.rpow_natCast, mul_pow]; apply le_of_eq; field_simp
  simp only [theta, eq, tsum_mul_left]
  refine ⟨((hb.summable.mul_left _).of_norm_bounded fun x => le x (w x) (by simp)).mul_left _, ?_⟩
  have h1 := parts w kill (δ := Real.exp (ρ + R) * D) (fun i => (pi_norm_le_iff_of_nonempty _).2 fun σ => by
    simp only [w, AddMonoidHom.mk'_apply, Prod.norm_mk, norm_star, max_self]
    exact norm_mul_le_of_le (by simp; linarith [abs_le.1 (near σ)]) ((norm_le_pi_norm _ σ).trans (hD i))) N (G := G) (by fun_prop) (hb.mul_left _) le
  have h2 : ∑ σ, (2 * e σ - k σ) * η σ ≤ ∑ σ, |(2 * e σ - k σ : ℝ)| * R + (∑ σ, (2 * e σ - k σ : ℝ)) * ρ := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by grw [← near σ, ← abs_mul, ← le_abs_self]; linarith
  refine (norm_mul_le_of_le ((Complex.norm_of_nonneg (Real.exp_nonneg _)).trans_le (Real.exp_le_exp.2 h2)) h1).trans_eq ?_
  push_cast
  simp only [sub_mul, add_mul, Real.exp_sub, Real.exp_add, Real.exp_nat_mul, div_pow, div_div_eq_mul_div]; ring

theorem Adm.summable (a : Adm z f) {h} (pos : h ∈ orth _) : Summable fun x => f x * tm e k h (z x) :=
  let ⟨R, hR⟩ := Finite.exists_le fun σ => |(h σ).log / 2 - 0|
  ((a.bound e k R 0).choose_spec h pos 0 hR).1

variable {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hV : ∀ i σ, 0 < V i σ)
include hV

theorem cone_pos {t} (h : t ∈ orth _) : t ᵥ* V ∈ orth _ := fun σ => Finset.sum_pos (fun i _ => mul_pos (h i) (hV i σ)) Finset.univ_nonempty

theorem Adm.dom (a : Adm z f) (m : ℕ) : ∃ B, Integrable B ∧ ∀ t ∈ orth _,
    ‖theta z e k f (t ᵥ* V)‖ * Real.exp (m * |∑ σ, ((t ᵥ* V) σ).log|) ≤ B t := by
  obtain ⟨R, hR⟩ := Finite.exists_le fun x : _ × _ => |(V x.1 x.2).log|
  obtain ⟨C, hC⟩ := a.bound e k (R / 2) (2 * (m * (n + 1) + n + 2))
  obtain ⟨D, hD⟩ := a.bound e k (R / 2) (-(2 * (m * (n + 1) + n + 2)))
  refine ⟨_, (integrable_one_add_norm (r := n + 2) (by simp)).const_mul (max |C| |D| * Real.exp (m * (n + 1) * R + (n + 2) * Real.log 2)), fun t ht => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, Real.exp ρ = ∑ i, t i := ⟨_, Real.exp_log (Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty)⟩
  have pos := cone_pos hV ht
  have nr : ∀ σ, ρ + -R ≤ ((t ᵥ* V) σ).log ∧ ((t ᵥ* V) σ).log ≤ ρ + R := fun σ => by
    simp only [Real.le_log_iff_exp_le (pos σ), Real.log_le_iff_le_exp (pos σ), Real.exp_add, hρ, Finset.sum_mul]
    simp only [vecMul, dotProduct]
    constructor <;> refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ht i).le
    exacts [(Real.le_log_iff_exp_le (hV i σ)).1 (abs_le.1 (hR (i, σ))).1, Real.le_exp_of_log_le (abs_le.1 (hR (i, σ))).2]
  generalize t ᵥ* V = h at *
  have n2 : ∀ σ, |(h σ).log / 2 - ρ / 2| ≤ R / 2 := fun σ => abs_le.2 (by constructor <;> linarith [nr σ])
  have h1 : ‖theta z e k f h‖ ≤ max |C| |D| * Real.exp (-(m * (n + 1) + n + 2) * |ρ|) := by
    obtain q | q := abs_choice ρ <;> [grw [(hD h pos _ n2).2]; grw [(hC h pos _ n2).2]] <;>
      exact mul_le_mul (by simp [le_abs_self]) (Real.exp_le_exp.2 (by rw [q]; push_cast; linarith)) (by positivity) (by positivity)
  have h2 : |∑ σ, (h σ).log| ≤ (n + 1) * (|ρ| + R) := by
    simpa [mul_add] using norm_sum_le_of_le (f := fun σ => (h σ).log) (n := fun _ => |ρ| + R) Finset.univ fun σ _ =>
      abs_le.2 (by constructor <;> linarith [nr σ, le_abs_self ρ, neg_abs_le ρ])
  have h3 : (1 + ‖t‖).log ≤ Real.log 2 + |ρ| := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log two_pos, two_mul]
    refine add_le_add (by simp) ((pi_norm_le_iff_of_nonempty _).2 fun i => ?_)
    grw [← le_abs_self, hρ, Real.norm_of_nonneg (ht i).le]
    exact Finset.single_le_sum (fun i _ => (ht i).le) (Finset.mem_univ i)
  grw [h1, h2, Real.rpow_def_of_pos (by positivity), mul_neg, h3]
  rw [mul_assoc (max _ _), mul_assoc (max _ _), ← Real.exp_add, ← Real.exp_add]
  apply le_of_eq; congr 2; ring

theorem Adm.mellin [Countable A] (a : Adm z f) : IntegrableOn (fun t => theta z e k f (t ᵥ* V)) (orth _) ∧
    Differentiable ℂ fun s : ℂ => ∫ t in orth _, theta z e k f (t ᵥ* V) * Complex.exp (s * (∑ σ, ((t ᵥ* V) σ).log : ℝ)) := by
  have m0 : Measurable fun t : Fin (n + 1) → ℝ => t ᵥ* V := Continuous.measurable (by fun_prop)
  have m1 : Measurable (theta z e k f) := Measurable.tsum fun x => Continuous.measurable (by unfold tm; fun_prop)
  have le : ∀ (s : ℂ) (l : ℝ), ‖Complex.exp (s * l)‖ ≤ Real.exp (‖s‖ * |l|) := fun s l => by simpa using Complex.norm_exp_le_exp_norm (s * l)
  have int : ∀ s : ℂ, IntegrableOn (fun t => theta z e k f (t ᵥ* V) * Complex.exp (s * (∑ σ, ((t ᵥ* V) σ).log : ℝ))) (orth _) := fun s => by
    obtain ⟨m, hm⟩ := exists_nat_ge ‖s‖
    obtain ⟨B, i, h⟩ := a.dom e k hV m
    exact i.restrict.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurable_orth fun t ht => by grw [← h t ht, norm_mul, le, hm])
  refine ⟨by simpa using int 0, fun s => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ‖s‖
  obtain ⟨B, i, h⟩ := a.dom e k hV (m + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hm)) (.of_forall fun s => (int s).1) (int s)
    (Measurable.aestronglyMeasurable ?_) (ae_restrict_of_forall_mem measurable_orth fun t ht s hs => ?_) i.restrict
    (.of_forall fun t s _ => (hasDerivAt_mul_const _).cexp.const_mul _)).2.differentiableAt
  · fun_prop
  grw [← h t ht, norm_mul, norm_mul, le, (mem_ball_zero_iff.1 hs).le, Nat.cast_succ, add_one_mul, Real.exp_add, Complex.norm_real]
  gcongr; exact (lt_add_one _).le.trans (Real.add_one_le_exp _)

end ArtinSoluble.C.Zeta.Flip.KuhnCycle
