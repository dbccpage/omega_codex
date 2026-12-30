import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltAlgebraicallyClosed.ApproximationStep
noncomputable section
open Classical Polynomial
namespace PadicSections.G.TiltAlgebraicClosedness
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
variable {B : Type} [Field B] [CharP B l] {O : ValuationSubring B} {sh : B →*₀ K} {θ : WittVector l O →+* K}

theorem norm_sharp_pow_sub_pow_le (hT : IsTiltOf O sh θ) (hl : ‖(l : K)‖ = (l : ℝ)⁻¹) {a b : B} (ha : ‖sh a‖ ≤ 1)
    (hb : ‖sh b‖ ≤ 1) (i : ℕ) : ‖sh (a ^ i - b ^ i)‖ ≤ ‖sh (a - b)‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : a ^ (i + 1) - b ^ (i + 1) = a * (a ^ i - b ^ i) + (a - b) * b ^ i := by ring
    rw [e]
    refine (ult hT hl _ _).trans (max_le ?_ ?_)
    · rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ih
    · rw [map_mul, norm_mul, map_pow, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

theorem eval_sub_le (hT : IsTiltOf O sh θ) (hl : ‖(l : K)‖ = (l : ℝ)⁻¹) (P : B[X])
    (hP : ∀ i, ‖sh (P.coeff i)‖ ≤ 1) {a b : B} (ha : ‖sh a‖ ≤ 1) (hb : ‖sh b‖ ≤ 1) :
    ‖sh (P.eval a - P.eval b)‖ ≤ ‖sh (a - b)‖ := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (sum_near hT hl _ _ _ (norm_nonneg _) fun i _ => ?_).1
  rw [← mul_sub, map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hP i)).trans (norm_sharp_pow_sub_pow_le hT hl ha hb i)

theorem zero_of_small {z : K} (h : ∀ ε > (0 : ℝ), ‖z‖ ≤ ε) : z = 0 := by
  by_contra hz
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have := h (‖z‖ / 2) (by positivity)
  linarith

theorem root_int (hT : IsTiltOf O sh θ) (hl : ‖(l : K)‖ = (l : ℝ)⁻¹) [IsAlgClosed K] [CompleteSpace K]
    (P : B[X]) (hP : P.Monic) (hd : 0 < P.natDegree) (hc : ∀ i, ‖sh (P.coeff i)‖ ≤ 1) :
    ∃ a, P.eval a = 0 := by
  have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have li : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ l1
  have li0 : (0 : ℝ) < (l : ℝ)⁻¹ := by positivity
  choose y hy1 hy2 using step hT hl P hP hd
  let x : ℕ → B := fun k => Nat.rec 0 (fun _ z => z + y z) k
  have hxs : ∀ k, x (k + 1) = x k + y (x k) := fun k => rfl
  have hx0 : x 0 = 0 := rfl
  have hPk : ∀ k, ‖sh (P.eval (x k))‖ ≤ ((l : ℝ)⁻¹) ^ k := by
    intro k
    induction k with
    | zero => rw [hx0, ← coeff_zero_eq_eval_zero, pow_zero]; exact hc 0
    | succ k ih =>
      rw [hxs]
      calc _ ≤ (l : ℝ)⁻¹ * ‖sh (P.eval (x k))‖ := hy2 _
        _ ≤ (l : ℝ)⁻¹ * ((l : ℝ)⁻¹) ^ k := by gcongr
        _ = _ := by ring
  have hyd : ∀ k, ‖sh (y (x k))‖ ^ P.natDegree ≤ ((l : ℝ)⁻¹) ^ k := fun k => (hy1 _).trans (hPk k)
  have hy1' : ∀ k, ‖sh (y (x k))‖ ≤ 1 := fun k =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 ((hyd k).trans (pow_le_one₀ li0.le li.le))
  have hxk : ∀ k, ‖sh (x k)‖ ≤ 1 := by
    intro k
    induction k with
    | zero => rw [hx0, map_zero, norm_zero]; exact zero_le_one
    | succ k ih => rw [hxs]; exact (ult hT hl _ _).trans (max_le ih (hy1' k))
  have hD : ∀ (N : ℕ) (e : ℝ), 0 ≤ e → (∀ i ≥ N, ‖sh (y (x i))‖ ≤ e) →
      ∀ j ≥ N, ‖sh (x j - x N)‖ ≤ e := by
    intro N e he hy j hj
    induction j, hj using Nat.le_induction with
    | base => rw [sub_self, map_zero, norm_zero]; exact he
    | succ j hj ih =>
      rw [hxs, show x j + y (x j) - x N = (x j - x N) + y (x j) by ring]
      exact (ult hT hl _ _).trans (max_le ih (hy j hj))
  have hcau : ∀ ε > (0 : ℝ), ∃ N, ∀ j ≥ N, ∀ k ≥ N, ‖sh (x j - x k)‖ ≤ ε := by
    intro ε hε
    set e := min ε 1
    have he0 : 0 < e := lt_min hε one_pos
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos he0 P.natDegree) li
    have hy : ∀ i ≥ N, ‖sh (y (x i))‖ ≤ e := fun i hi => by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) he0.le hd.ne').1 ?_
      exact (hyd i).trans ((pow_le_pow_of_le_one li0.le li.le hi).trans hN.le)
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [show x j - x k = (x j - x N) - (x k - x N) by ring]
    exact ((norm_sharp_sub_le_max₂ hT hl _ _).trans (max_le (hD N e he0.le hy j hj) (hD N e he0.le hy k hk))).trans
      (min_le_left _ _)
  obtain ⟨a, ha1, ha⟩ := exists_tilt_limit_of_cauchy hT hl x hxk hcau
  refine ⟨a, (map_eq_zero sh).1 (zero_of_small fun ε hε => ?_)⟩
  obtain ⟨N1, hN1⟩ := ha ε hε
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hε li
  set k := max N1 N2
  have h1 := eval_sub_le hT hl P hc ha1 (hxk k)
  rw [show P.eval a = (P.eval a - P.eval (x k)) + P.eval (x k) by ring]
  exact (ult hT hl _ _).trans (max_le (h1.trans (hN1 k (le_max_left _ _)))
    ((hPk k).trans ((pow_le_pow_of_le_one li0.le li.le (le_max_right _ _)).trans hN2.le)))

end PadicSections.G.TiltAlgebraicClosedness
