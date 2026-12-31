import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Steps
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.ZeroDetectingPairing

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.NoTransfers.Fejer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top AutomorphicGLn.Converse AutomorphicGLn.Converse.Zeros
variable {P : Finset (Pl ℚ)} {N : ℕ} {α : Sys ℚ}

def co (P : Finset (Pl ℚ)) (α : Sys ℚ) (n : PlaceExponentPair ℚ) : ℂ := lw P (ps 1 α) n * (Real.exp (-deg (k := ℚ) n) : ℝ)
def b (P : Finset (Pl ℚ)) (α : Sys ℚ) (l : ℕ) : ℂ := dir (k := ℚ) (fun n => co P α n * (deg (k := ℚ) n : ℂ) ^ l) 2 / l.factorial

theorem q2 (v : Pl ℚ) : 2 ≤ q v := (numberFieldPlaces_residueCard_holds ℚ).1 v
theorem Q1 (n : PlaceExponentPair ℚ) : 1 ≤ Qp n := one_le_pow₀ (by linarith [q2 n.1])
theorem deg_eq (n : PlaceExponentPair ℚ) : deg (k := ℚ) n = Real.log (Qp n) := by
  simp [deg, AutomorphicGLn.Statement.size, Weights.Statement.ResidueFieldSize, Qp, q]
theorem lq (n : PlaceExponentPair ℚ) : 0 ≤ Real.log (q n.1) := Real.log_nonneg (by linarith [q2 n.1])

theorem norm_logWeight_le (h : Flat P N α) (n : PlaceExponentPair ℚ) : ‖lw P (ps 1 α) n‖ ≤ N * Real.log (q n.1) := by
  have := lq n
  unfold lw
  split_ifs with hn
  · rw [norm_zero]; positivity
  · have := GeneralLinearForms.Proofs₂.EulerProductLogarithm.ps_norm (α n.1) (1 * n.2) N 1 (h _ hn).1 (fun z hz => ((h _ hn).2 z hz).le) zero_le_one
    rw [norm_mul, norm_real, Real.norm_of_nonneg (lq n)]
    gcongr
    simpa [ps] using this

theorem conv (N : ℕ) : ∃ K : ℝ, ∀ (P : Finset (Pl ℚ)) α, Flat P N α →
    Conv (k := ℚ) (co P α) (1 / 2) ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖dir (k := ℚ) (co P α) s‖ ≤ K := by
  have hs := ((prime_power_sums_aux_one ℚ).1 (3 / 2) (by norm_num)).mul_left (N : ℝ)
  refine ⟨_, fun P α h => conv_of_sum_le fun T => le_trans (Finset.sum_le_sum fun n _ => ?_) (hs.sum_le_tsum T fun n _ => ?_)⟩
  · have h0 : 0 < Qp n := one_pos.trans_le (Q1 n)
    rw [co, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, ← mul_assoc, Real.rpow_def_of_pos h0, deg_eq]
    refine mul_le_mul (norm_logWeight_le h n) (le_of_eq (congrArg _ (by ring))) (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (lq n))
  · have := lq n; have := Q1 n; positivity

theorem conv1 (h : Flat P N α) : Conv (k := ℚ) (co P α) 1 := fun y hy =>
  ((conv N).choose_spec P α h).1 y (by linarith [show (1 : ℝ) < y from hy])

theorem b_le (N : ℕ) : ∃ K : ℝ, ∀ (P : Finset (Pl ℚ)) α, Flat P N α → ∀ l, ‖b P α l‖ ≤ K := by
  obtain ⟨K, hK⟩ := conv N
  refine ⟨K, fun P α h l => ?_⟩
  have := norm_dir_pow_sub_le (conv1 h) (Z := 0) (by simp) (h := dir (k := ℚ) (co P α)) (δ := 0) (c := 2) (r := 1) (B := K) one_pos (by norm_num)
    (fun s hs => ?_) l
  · simpa [b] using this
  · have h1 : 1 ≤ s.re := by
      have := (abs_re_le_norm (s - 2)).trans (mem_closedBall_iff_norm.1 hs)
      simp only [sub_re, re_ofNat] at this; linarith [(abs_le.1 this).1]
    exact ⟨(hK P α h).1.analyticAt (by linarith), (hK P α h).2 s (by linarith), fun _ => by simp⟩

theorem b_pos {ι : Type} (s : Finset ι) (α : ι → Sys ℚ) (h : ∀ i ∈ s, Flat P N (α i))
    (hp : ∀ v ∉ P, ∀ j, 0 ≤ ∑ i ∈ s, FunctorialLifts₂.ps j (α i v)) (l : ℕ) : 0 ≤ ∑ i ∈ s, (b P (α i) l).re := by
  rw [← re_sum]
  refine (Complex.nonneg_iff.1 ?_).1
  simp only [b, dir]
  rw [← Finset.sum_div, ← Summable.tsum_finsetSum fun i hi => ((conv1 (h i hi)).mul_pow l).summable (by norm_num)]
  refine div_nonneg (tsum_nonneg fun n => ?_) (Nat.cast_nonneg _)
  simp only [shift, co, lw, ← Finset.sum_mul]
  have hd : (0 : ℝ) ≤ deg (k := ℚ) n := by rw [deg_eq]; exact Real.log_nonneg (Q1 n)
  have he : cexp (-2 * (deg (k := ℚ) n : ℂ)) = (Real.exp (-2 * deg (k := ℚ) n) : ℝ) := by push_cast; rfl
  rw [he]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (zero_le_real.2 (Real.exp_pos _).le)) (pow_nonneg (zero_le_real.2 hd) _)) (zero_le_real.2 (Real.exp_pos _).le)
  split_ifs with hn
  · simp
  · rw [← Finset.sum_mul]; exact mul_nonneg (hp _ hn _) (zero_le_real.2 (lq n))

theorem dir_eq (h : Flat P N α) {Λ : ℂ → ℂ} (hΛ : IsEntirePartialLFunction₃ P α Λ) {s : ℂ} (hs : 1 < s.re) : dir (k := ℚ) (co P α) s = -logDeriv Λ (s + 1) := by
  obtain ⟨C, hC⟩ := s_EulerProductPoles_St_eul ℚ N
  have := ((hC P α Λ (fun v hv => ⟨(h v hv).1, fun z hz => by rw [(h v hv).2 z hz]; linarith [q2 v]⟩) hΛ.2).1 (s + 1) (by simp; linarith)).2.2
  rw [← this.tsum_eq, dir]
  refine tsum_congr fun n => ?_
  have h0 : 0 < Qp n := one_pos.trans_le (Q1 n)
  rw [shift, co, mul_assoc, cpow_def_of_ne_zero (ofReal_ne_zero.2 h0.ne'), ← ofReal_log h0.le, deg_eq]
  push_cast
  rw [← Complex.exp_add]; congr 2; ring

theorem geo (J : ℕ) : ∑ l ∈ Finset.range J, (5 / 2 : ℝ) ^ (l + 1) ≤ 2 * 3 ^ J ∧
    ∑ l ∈ Finset.range J, (5 / 2 : ℝ) ^ (l + 1) / 3 ^ l ≤ 15 - 15 * (5 / 6) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : (5 / 2 : ℝ) ^ J ≤ 3 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have h2 : (5 / 2 : ℝ) ^ (J + 1) / 3 ^ J = 5 / 2 * (5 / 6) ^ J := by
      rw [pow_succ', mul_div_assoc, ← div_pow]; norm_num
    have : (0 : ℝ) ≤ 3 ^ J := by positivity
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h2]
    constructor
    · rw [pow_succ (5 / 2 : ℝ) J, pow_succ]; linarith [ih.1]
    · rw [pow_succ (5 / 6 : ℝ)]; linarith [ih.2]

theorem zeros {J : ℕ} {w : ℕ → ℝ} (hw : IsFejer J w) (Z : Multiset ℂ) (hZ : ∀ ρ ∈ Z, ρ.re ≤ 1 / 2) :
    -(Z.card : ℝ) / 2 + Z.count (1 / 2) * J / 2 ≤
      ∑ l ∈ Finset.range J, w l * (5 / 2) ^ (l + 1) * (Z.map fun ρ => (3 - ρ)⁻¹ ^ (l + 1)).sum.re := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons ρ Z ih =>
    have ih := ih fun x hx => hZ x (Multiset.mem_cons_of_mem hx)
    have hρ := hZ ρ (Multiset.mem_cons_self _ _)
    have e : ∀ l, w l * (5 / 2) ^ (l + 1) * ((3 - ρ)⁻¹ ^ (l + 1)).re = w l * ((((5 / 2 : ℝ) : ℂ) * (3 - ρ)⁻¹) ^ (l + 1)).re := fun l => by
      rw [mul_pow, ← ofReal_pow, re_ofReal_mul, mul_assoc]
    simp only [Multiset.map_cons, Multiset.sum_cons, add_re, mul_add, Finset.sum_add_distrib, Multiset.card_cons, Multiset.count_cons, e]
    push_cast
    split_ifs with h
    · have : (5 / 2 : ℂ) * (3 - ρ)⁻¹ = 1 := by rw [← h]; norm_num
      simp only [this, one_pow, one_re, mul_one, hw.3]; linarith
    · have hn : (5 / 2 : ℝ) ≤ ‖3 - ρ‖ := le_trans (by simp; linarith) (re_le_norm (3 - ρ))
      have := hw.4 ((5 / 2 : ℂ) * (3 - ρ)⁻¹) (by
        rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one (by linarith)]; simpa using hn)
      linarith

end GeneralLinearForms.NoTransfers.Fejer

namespace GeneralLinearForms.NoTransfers
open Fejer AutomorphicGLn.Converse AutomorphicGLn.Converse.Zeros

theorem s_fejer : St_fejer := by
  obtain ⟨C, hC0, hC⟩ := landau (r' := 3) (r := 4) (R := 5) (by norm_num) (by norm_num) (by norm_num)
  choose! w hw using fun T : ℕ => exists_fejer (T := T)
  refine ⟨16 * C, fun P N => ?_⟩
  obtain ⟨K, hK⟩ := b_le N
  refine ⟨fun J α => ∑ l ∈ Finset.range J, w J l * (5 / 2) ^ (l + 1) * (b P α l).re, 2 * K, fun J ι s α h hp => ?_, fun J hJ α h => ⟨?_, ?_⟩⟩
  · rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun l hl => ?_
    have := (hw J (by have := Finset.mem_range.1 hl; omega)).1 l hl
    rw [← Finset.mul_sum]
    exact mul_nonneg (by positivity) (b_pos s α h hp l)
  · have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK P α h 0)
    calc _ ≤ ∑ l ∈ Finset.range J, (5 / 2 : ℝ) ^ (l + 1) * K := Finset.sum_le_sum fun l hl => by
          have h0 := (hw J hJ).1 l hl
          calc _ ≤ w J l * (5 / 2) ^ (l + 1) * K := by gcongr; exact (re_le_norm _).trans (hK P α h l)
            _ ≤ 1 * (5 / 2) ^ (l + 1) * K := by gcongr; exact (hw J hJ).2 l hl
            _ = _ := by ring
      _ ≤ _ := by rw [← Finset.sum_mul]; nlinarith [(geo J).1]
  · intro Λ M B hΛ hz hM hB hb
    obtain ⟨Z, g, hL⟩ := hC Λ 3 B hB (fun s _ => hΛ.1.analyticAt s) (hz 3 (by norm_num)) hb
    have hZ : ∀ ρ ∈ Z, ρ.re ≤ 1 / 2 := fun ρ hρ => not_lt.1 fun h' => hz ρ h' ((hL.1 ρ).1 hρ).2
    have hcnt : (M : ℝ) ≤ Z.count (1 / 2) := by
      rw [hL.2 (1 / 2) (by rw [mem_closedBall_iff_norm]; norm_num)] at hM
      exact_mod_cast hM
    have key : ∀ l, ‖b P α l + (Z.map fun ρ => (3 - ρ)⁻¹ ^ (l + 1)).sum‖ ≤ C * B / 3 ^ l := fun l => by
      have := norm_dir_pow_sub_le (conv1 h) (Z := Z.map (· - 1)) (by simp only [Multiset.forall_mem_map_iff]; intro ρ hρ; simp; linarith [hZ ρ hρ])
        (h := fun s => -g (s + 1)) (δ := 0) (c := 2) (r := 3) (B := C * B) (by norm_num) (by norm_num) (fun s hs => ?_) l
      · have e : ∀ ρ : ℂ, 2 - (ρ - 1) = 3 - ρ := fun ρ => by ring
        simpa only [b, zero_mul, sub_zero, Multiset.map_map, Function.comp_def, e] using this
      · have h3 : s + 1 ∈ Metric.closedBall (3 : ℂ) 3 := by
          rw [mem_closedBall_iff_norm] at hs ⊢; convert hs using 2; ring
        have h4 := Metric.closedBall_subset_closedBall (show (3 : ℝ) ≤ 4 by norm_num) h3
        refine ⟨(AnalyticAt.comp (g := g) (f := fun s => s + 1) (hL.4 _ h4) (by fun_prop)).neg, by rw [norm_neg]; exact hL.5 _ h3, fun h1 => ?_⟩
        have e : ∀ ρ : ℂ, s - (ρ - 1) = s + 1 - ρ := fun ρ => by ring
        rw [dir_eq h hΛ h1, hL.6 _ h4 (hz _ (by simp; linarith))]
        simp only [Multiset.map_map, Function.comp_def, e]; ring
    have hCB : 0 < C * B := mul_pos hC0 hB
    have h1 : ∑ l ∈ Finset.range J, w J l * (5 / 2) ^ (l + 1) * (b P α l + (Z.map fun ρ => (3 - ρ)⁻¹ ^ (l + 1)).sum).re ≤ 15 * (C * B) := by
      calc _ ≤ ∑ l ∈ Finset.range J, (5 / 2 : ℝ) ^ (l + 1) / 3 ^ l * (C * B) := Finset.sum_le_sum fun l hl => by
            have h0 := (hw J hJ).1 l hl
            calc _ ≤ w J l * (5 / 2) ^ (l + 1) * (C * B / 3 ^ l) := by gcongr; exact (re_le_norm _).trans (key l)
              _ ≤ 1 * (5 / 2) ^ (l + 1) * (C * B / 3 ^ l) := by gcongr; exact (hw J hJ).2 l hl
              _ = _ := by ring
        _ ≤ _ := by
            rw [← Finset.sum_mul]; gcongr
            have : (0 : ℝ) ≤ (5 / 6) ^ J := by positivity
            linarith [(geo J).2]
    have h2 := zeros (hw J hJ) Z hZ
    simp only [add_re, mul_add, Finset.sum_add_distrib] at h1
    have h3 := hL.3
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hcnt hJ0
    linarith

end GeneralLinearForms.NoTransfers
