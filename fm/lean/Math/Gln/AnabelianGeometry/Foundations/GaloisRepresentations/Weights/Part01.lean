import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part05
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.PowerSums
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands LocalFactorRoots FormalCombinationPowerSums
variable {l r : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem one_lt_card_constants [Finite ka] : (1 : ℝ) < Nat.card ka := Nat.one_lt_cast.2 Finite.one_lt_card
theorem ct_add_ct_card_div_star_eq (ws : CompleteLFunctionSymmetry) [Finite ka] (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) {sq : LadicAlgebraicClosure₂ l} (hq : sq ^ 2 = Nat.card ka)
    {σ : Gal K l r} {S : Finset (P ka K)} {A Y : Sat ka K (LadicAlgebraicClosure₂ l)} {io : LadicAlgebraicClosure₂ l →+* ℂ} (hP : IsPureOffSet σ S A io) (hY : ∀ V, σ.HasInertiaInvariantRoots V (Y V) ∧ ∀ Y', σ.HasInertiaInvariantRoots V Y' → Y' = Y V) :
    ∃ B B' D, A.IsPartialLFunction₄ (B2.sS S) B B' ∧ Y.IsPartialLFunction₄ ∅ B (B' + D) ∧ (∀ b ∈ D, b ≠ 0 ∧ ‖io b‖ ≤ 1) ∧ ∀ w : ℂ, ‖w‖ < Nat.card ka →
      ct io B w + ct io B' ((Nat.card ka : ℝ) / star w) = ct io B' w + ct io D w + ct io B ((Nat.card ka : ℝ) / star w) := by
  obtain ⟨p, f, hB, hr⟩ := exists_bs_and_card_eq_pow hK hl
  have q1 := one_lt_card_constants (ka := ka)
  obtain ⟨B, B', D, D', h1, h2, h3, h4, h5, h6⟩ := ws ka K l sq r hK hl hq σ S A io hP Y fun V => (hY V).1
  have k : ∀ w : ℂ, ‖w‖ < Nat.card ka → ct io B w + ct io B' ((Nat.card ka : ℝ) / star w) = ct io B' w + ct io D w + ct io B ((Nat.card ka : ℝ) / star w) := fun w hw => by
    have := congrArg (Multiset.count w) h6
    rw [Multiset.count_add, Multiset.count_add, count_map_div_star_eq_imageCount io (by linarith), count_map_div_star_eq_imageCount io (by linarith), ← ct, ← ct, imageCount_add, imageCount_add,
      ct0 io (M := D') fun b hb => (hw.trans_le (h5 b hb)).ne'] at this
    exact this
  refine ⟨B, B', D, ⟨h1.1, fun n hn => (sn_congr_of_eq_outside (fun V hV => (hY V).2 _ (iv_and_eq_charpoly_roots_of_rt hB (hP.2 V (mt mS.2 hV)).1).1) n).trans (h1.2 n hn)⟩, h2, fun b hb => ⟨?_, h4 b hb⟩, k⟩
  rintro rfl
  have := k 0 (by rw [norm_zero]; linarith)
  rw [star_zero, div_zero, ← map_zero io, ct_apply_eq_count io D] at this
  have := Multiset.count_pos.2 hb
  omega
theorem lFunction_zeros_poles_weight_bound (wg : LFunctionRootPoleBounds) (wy : LocalEigenvaluesNormLeOne) (ws : CompleteLFunctionSymmetry) (wf : PureRootsAfterFieldExtension) [Finite ka] (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) {sq : LadicAlgebraicClosure₂ l} (hq : sq ^ 2 = Nat.card ka)
    {σ : Gal K l r} {S : Finset (P ka K)} {A : Sat ka K (LadicAlgebraicClosure₂ l)} {io : LadicAlgebraicClosure₂ l →+* ℂ} (hP : IsPureOffSet σ S A io) (ok : σ.IsIrreducibleFiniteOrderDet ka) :
    ∃ B B', A.IsPartialLFunction₄ (B2.sS S) B B' ∧ (∀ b ∈ B, ‖io b‖ ^ 2 ≤ Nat.card ka) ∧ ∀ b ∈ B', ‖io b‖ = Nat.card ka := by
  obtain ⟨B, B', h1, h2, h3⟩ := wg ka K l sq r hK hl hq σ S A io hP
  refine ⟨B, B', h1, fun b hb => le_of_not_gt fun hc => ?_, h3⟩
  obtain ⟨K₁, _, _, T, N, d, Φ, C, c, ga, X, X', X'', hK1, a1, a2, a3, a4⟩ := wf ka K l sq r hK hl hq σ S A io hP ok
  choose Y hY using fun i V => (wy ka K₁ l sq _ hK1 hl hq _ _ _ io (a1 i).1 V).1
  choose E E' D e1 e2 e3 e4 using fun i => ct_add_ct_card_div_star_eq ws hK1 hl hq (a1 i).1 (hY i)
  have q1 := one_lt_card_constants (ka := ka)
  have a5 := fun i => (a1 i).2
  have b2 := h2 b hb
  generalize (Nat.card ka : ℝ) = q at *
  have g1 : ∀ i, 1 < ‖io (ga i)‖ := fun i => lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [a5]; linarith)
  have g0 : ∀ i, ga i ≠ 0 := fun i e => by have := g1 i; rw [e] at this; norm_num at this
  have f := fun z => fam io (B := E) (B' := E') (c := c) g0 (X := X + X' + B) (X' := X'' + B') (z := z) fun n hn => by
    simp only [← fun i => (e1 i).2 n hn, a4 n hn, h1.2 n hn, ProductFormulaTraceTheory.MultisetOfRthRoots.psm_add_eq]; ring
  have z0 : io b ≠ 0 := fun e => by rw [e] at hc; norm_num at hc; linarith
  have z1 := norm_pos_iff.2 z0
  have n1 : q < ‖(q : ℂ) ^ 2 / star (io b)‖ := by
    rw [norm_div, norm_star, norm_pow, Complex.norm_of_nonneg (by linarith), lt_div_iff₀ z1]; nlinarith
  have f1 := f _ z0
  have f2 := f ((q : ℂ) ^ 2 / star (io b)) (norm_pos_iff.1 (by linarith))
  have x2 : ∀ x ∈ X'' + B', ‖io x‖ = q := fun x hx => (Multiset.mem_add.1 hx).elim (fun k => a3 x (by simp [k])) (h3 x)
  rw [ct0 io (M := X'' + B') fun x hx => by rw [x2 x hx]; exact n1.ne, ct0 io (M := X + X' + B) fun x hx => ne_of_lt (lt_of_le_of_lt (by
    simp only [Multiset.mem_add] at hx
    rcases hx with (k | k) | k
    exacts [(a2 x k).le, (a3 x (by simp [k])).le, (h2 x k).le]) n1)] at f2
  rw [ct0 io (M := X'' + B') fun x hx => by rw [x2 x hx]; exact b2.ne', imageCount_add, ct_apply_eq_count io B, Finset.sum_congr rfl fun i _ => ?_, f2] at f1
  · have := Multiset.count_pos.2 hb
    omega
  have g2 := g1 i
  have g3 : ‖io (ga i)‖ < ‖io b‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rwa [a5])
  have := e4 i (io b / io (ga i)) (by rw [norm_div, div_lt_iff₀ (by linarith)]; nlinarith)
  have e : (q : ℂ) / star (io b / io (ga i)) = (q : ℂ) ^ 2 / star (io b) / io (ga i) := by
    have := Complex.mul_conj' (io (ga i))
    rw [← Complex.ofReal_pow, a5] at this
    rw [star_div₀, div_div_eq_mul_div, eq_div_iff ((map_ne_zero io).2 (g0 i)), div_mul_eq_mul_div, mul_assoc, mul_comm (star _), pow_two]
    exact congrArg (_ * · / _) this
  rw [e, ct0 io (M := D i) fun x hx => ((e3 i x hx).2.trans_lt (by rwa [norm_div, one_lt_div (by linarith)])).ne] at this
  congr 1
  omega
theorem weil_weight_bound_on_curves_implication : E1 → LC → K0 → LFunctionRootPoleBounds → LocalEigenvaluesNormLeOne → CompleteLFunctionSymmetry → PureRootsAfterFieldExtension → W2 := by
  intro _ lc k0 wg wy ws wf ka K _ _ _ _ l _ sq r hK hl hq σ S A io hP
  obtain ⟨B, B', h1, h2, h3⟩ := exists_isL_norm_of_reduction lc k0 hK hl hq hP (· ^ 2 ≤ (Nat.card ka : ℝ)) (· = (Nat.card ka : ℝ)) fun d τ C ok pu _ => lFunction_zeros_poles_weight_bound wg wy ws wf hK hl hq pu ok
  have y := wy ka K l sq r hK hl hq σ S A io hP
  choose Y hY using fun V => (y V).1
  obtain ⟨E, E', D, e1, e2, e3, e4⟩ := ct_add_ct_card_div_star_eq ws hK hl hq hP hY
  have q1 := one_lt_card_constants (ka := ka)
  refine ⟨⟨B, B', h1, h2, h3⟩, Y, hY, fun V a ha => ((y V).2 _ (hY V).1 a ha).2, B - D, B' + (D - B), ⟨fun k => h1.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) k), fun n hn => ?_⟩, ?_⟩
  · have : D + (B - D) = B + (D - B) := by ext z; simp only [Multiset.count_add, Multiset.count_sub]; omega
    have := congrArg (psm · n) this
    simp only [e2.2 n hn, ProductFormulaTraceTheory.MultisetOfRthRoots.psm_add_eq] at this ⊢
    linear_combination this + (h1.2 n hn) - e1.2 n hn
  generalize (Nat.card ka : ℝ) = q at *
  have k : ∀ b, b ≠ 0 → ‖io b‖ ^ 2 < q → B.count b + ct io B' (q / star (io b)) = D.count b := fun b b0 hb => by
    have z0 := (map_ne_zero io).2 b0
    have z1 := norm_pos_iff.2 z0
    have z2 : ‖io b‖ < q := by nlinarith
    have p := fun z => pair io (z := z) fun n hn => (h1.2 n hn).symm.trans (e1.2 n hn)
    have p1 := p _ z0
    have p2 := p (q / star (io b)) (div_ne_zero (by norm_cast; linarith) (by simpa using b0))
    have p3 := e4 _ z2
    rw [ct0 io (M := B') fun x hx => by rw [h3 x hx]; exact z2.ne', ct_apply_eq_count io B] at p1
    rw [ct0 io (M := B) fun x hx e => by
      have := h2 x hx
      rw [e, norm_div, norm_star, Complex.norm_of_nonneg (by linarith), div_pow, div_le_iff₀ (by positivity)] at this
      nlinarith] at p2
    rw [ct_apply_eq_count io D] at p3
    omega
  refine ⟨fun b hb => ?_, fun b hb => (Multiset.mem_add.1 hb).imp (h3 b) fun hb => by_contra fun n => ?_⟩
  · have m := Multiset.mem_of_le (Multiset.sub_le_self _ _) hb
    refine (h2 b m).eq_of_not_lt fun n => ?_
    have := k b (fun e => h1.1 (e ▸ m)) n
    have := Multiset.count_pos.2 hb
    rw [Multiset.count_sub] at this
    omega
  · obtain ⟨b0, m⟩ := e3 b (Multiset.mem_of_le (Multiset.sub_le_self _ _) hb)
    have := k b b0 (by nlinarith [norm_nonneg (io b)])
    rw [ct0 io fun x hx e => n (by
      rw [h3 x hx, norm_div, norm_star, Complex.norm_of_nonneg (by linarith), eq_div_iff (by simpa using b0)] at e
      exact mul_left_cancel₀ (by linarith) (e.trans (mul_one q).symm))] at this
    have := Multiset.count_pos.2 hb
    rw [Multiset.count_sub] at this
    omega
end PadicSections.G.PurityGeneralLinear
