import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Polynomial ProPGrothendieck.CurveTowers.O AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℂ_[p]} {β B r : ℝ}
theorem ultrametric_norm_add_lt₇ (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x + y‖ < r := (norm_add_le_max x y).trans_lt (max_lt a b)
theorem ultrametric_norm_add_le₃ (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (norm_add_le_max x y).trans (max_le a b)
theorem ultrametric_norm_sub_lt₄ (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x - y‖ < r := (padicComplex_norm_sub_le_max₄ x y).trans_lt (max_lt a b)
theorem norm_sub_le_of_norm_le_of_norm_le (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := (padicComplex_norm_sub_le_max₄ x y).trans (max_le a b)
theorem norm_mul_le_right_of_norm_le_one (a : ‖x‖ ≤ 1) : ‖x * y‖ ≤ ‖y‖ := (norm_mul x y).trans_le (mul_le_of_le_one_left (norm_nonneg y) a)
theorem norm_pow_le_one_of_norm_le_one₃ (a : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := (norm_pow x n).trans_le (pow_le_one₀ (norm_nonneg x) a)
theorem norm_pow_sub_pow_le_norm_sub₇ (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul]
  exact norm_mul_le_right_of_norm_le_one (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ a _)).trans (norm_pow_le_one_of_norm_le_one₃ b _))
theorem norm_add_pow_sub_pow_sub_pow_le (a : ‖x‖ ≤ β) (b : ‖y‖ ≤ β) (e : ℕ) : ‖(x + y) ^ p ^ e - x ^ p ^ e - y ^ p ^ e‖ ≤ β ^ p ^ e / p := by
  have := (norm_nonneg x).trans a
  rw [add_pow_prime_pow_eq' hp.out, add_assoc, add_sub_cancel_left, add_sub_cancel_left, norm_mul, padicComplex_norm_prime₄, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_) (by positivity)
  rw [mul_comm]
  refine (norm_mul_le_right_of_norm_le_one (norm_natCast_le_one _ _)).trans ?_
  rw [norm_mul, norm_pow, norm_pow, ← pow_mul_pow_sub β (Finset.mem_Ioo.1 m).2.le]
  gcongr
theorem norm_pow_sub_sub_pow_sub_pow_le (a : ‖x‖ ≤ β) (b : ‖y‖ ≤ β) (e : ℕ) : ‖x ^ p ^ e - (x - y) ^ p ^ e - y ^ p ^ e‖ ≤ β ^ p ^ e / p := by simpa using norm_add_pow_sub_pow_sub_pow_le (norm_sub_le_of_norm_le_of_norm_le a b) b e
theorem norm_sum_pow_sub_sum_pow_le {f : ℕ → ℂ_[p]} (a : ∀ i, ‖f i‖ ≤ β) (e n : ℕ) : ‖(∑ i ∈ Finset.range n, f i) ^ p ^ e - ∑ i ∈ Finset.range n, f i ^ p ^ e‖ ≤ β ^ p ^ e / p := by
  have := (norm_nonneg _).trans (a 0)
  induction n with
  | zero => simp [hp.out.ne_zero]; positivity
  | succ n i =>
    convert ultrametric_norm_add_le₃ (norm_add_pow_sub_pow_sub_pow_le (norm_sum_le_of_forall_le_of_nonneg (s := Finset.range n) this fun i _ => a i) (a n) e) i using 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring
theorem norm_pow_le_of_norm_pow_sub_self_le (a : ‖x ^ p - x‖ ≤ β) (b : 1 ≤ β) : ‖x‖ ^ p ≤ β ∧ ‖x‖ ≤ β := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact ⟨(pow_le_one₀ (norm_nonneg x) h).trans b, h.trans b⟩
  have l := lt_self_pow₀ h hp.out.one_lt
  rw [norm_eq_of_norm_sub_lt_norm₂ (y := x ^ p) (by simpa using l), norm_pow] at a
  exact ⟨a, l.le.trans a⟩
theorem div_prime_lt_one (h : B < p) : B / p < 1 := (div_lt_one (Nat.cast_pos.2 hp.out.pos)).2 h
theorem norm_sub_pow_sub_sub_lt_one_of_artinSchreier {α : ℂ_[p]} (a : ‖x ^ p - x - α‖ < 1) (b : ‖y ^ p - y - α‖ < 1) (c : ‖α‖ ≤ B) (o : 1 ≤ B) (h : B < p) : ‖(x - y) ^ p - (x - y)‖ < 1 := by
  have k {x : ℂ_[p]} (a : ‖x ^ p - x - α‖ < 1) : ‖x‖ ^ p ≤ B := (norm_pow_le_of_norm_pow_sub_self_le (by simpa using ultrametric_norm_add_le₃ (a.le.trans o) c) o).1
  have := norm_pow_sub_sub_pow_sub_pow_le (le_max_left ‖x‖ ‖y‖) (le_max_right _ _) 1
  rw [pow_one] at this
  convert ultrametric_norm_sub_lt₄ (ultrametric_norm_sub_lt₄ a b) (this.trans_lt (div_prime_lt_one (lt_of_le_of_lt ?_ h))) using 2
  · ring
  · rcases max_choice ‖x‖ ‖y‖ with e | e <;> rw [e]
    exacts [k a, k b]
theorem norm_artinSchreier_cocycle_sub_lt_one (γ : ℂ_[p] →+* ℂ_[p]) (f : ∀ x, ‖x ^ p - x‖ < 1 → ‖γ x - x‖ < 1) {α : ℂ_[p]} {e : ℕ} (c : ‖α‖ ≤ β) (o : 1 ≤ β) (h : β ^ p ^ e < p) (g : γ α = α)
    (a : ‖x ^ p - x - α ^ p ^ e‖ < 1) (b : y ^ p - y = α) : ‖γ x - x - (γ y - y)‖ < 1 := by
  have b' : γ y ^ p - γ y = α := by rw [← map_pow, ← map_sub, b, g]
  have y1 := (norm_pow_le_of_norm_pow_sub_self_le (b ▸ c) o).2
  have k1 := (norm_add_pow_sub_pow_sub_pow_le y1 c e).trans_lt (div_prime_lt_one h)
  rw [← eq_add_of_sub_eq' b, pow_right_comm] at k1
  have k2 := f _ (norm_sub_pow_sub_sub_lt_one_of_artinSchreier a k1 (by rw [norm_pow]; gcongr) (one_le_pow₀ o) h)
  have k3 := norm_sub_pow_sub_sub_lt_one_of_artinSchreier (α := α) (by simp [b']) (show ‖y ^ p - y - α‖ < 1 by simp [b]) c o ((le_self_pow₀ o (NeZero.ne _)).trans_lt h) (x := γ y)
  have k4 := (norm_pow_sub_sub_pow_sub_pow_le (norm_pow_le_of_norm_pow_sub_self_le (b' ▸ c) o).2 y1 e).trans_lt (div_prime_lt_one h)
  have k5 (n : ℕ) : ‖(γ y - y) ^ p ^ n - (γ y - y)‖ < 1 := by
    have := (norm_pow_le_of_norm_pow_sub_self_le k3.le le_rfl).2
    induction n with
    | zero => simp
    | succ n i => simpa [pow_succ', pow_mul] using ultrametric_norm_add_lt₇ ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ this p) this (p ^ n)).trans_lt k3) i
  convert ultrametric_norm_add_lt₇ (ultrametric_norm_add_lt₇ k2 k4) (k5 e) using 2
  simp only [map_sub, map_pow]
  ring
theorem hasSum_mul_pow_of_norm_le {a : ℕ → ℂ_[p]} (h : ∀ n, ‖a n‖ ≤ B) (o : ‖x‖ < 1) : HasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n) :=
  (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg x) o).mul_left B) fun n => by rw [norm_mul, norm_pow]; gcongr; exact h n).hasSum
theorem lipschitz_norm_powerSeries_sum_sub_le_mul {a : ℕ → ℂ_[p]} {S S' : ℂ_[p]} (h : ∀ n, ‖a n‖ ≤ B) (o : ‖x‖ ≤ 1) (o' : ‖y‖ ≤ 1) (s : HasSum (fun n => a n * x ^ n) S) (s' : HasSum (fun n => a n * y ^ n) S') : ‖S - S'‖ ≤ B * ‖x - y‖ :=
  norm_le_of_hasSum_of_forall_le (s.sub s') fun n => by rw [← mul_sub, norm_mul]; exact mul_le_mul (h n) (norm_pow_sub_pow_le_norm_sub₇ o o' n) (norm_nonneg _) ((norm_nonneg _).trans (h n))
theorem norm_sub_sum_range_le_of_hasSum {f : ℕ → ℂ_[p]} (s : HasSum f x) (N : ℕ) (h : ∀ n ≥ N, ‖f n‖ ≤ r) : ‖x - ∑ n ∈ Finset.range N, f n‖ ≤ r := norm_le_of_hasSum_of_forall_le ((hasSum_nat_add_iff' N).2 s) fun n => h _ (by omega)
theorem exists_uniform_partial_sum_approx {c : ℕ → ℂ_[p]} {R ε : ℝ} (l : R < r) (R0 : 0 ≤ R) (h : ∀ n, ‖c n‖ * r ^ n ≤ B) (e : 0 < ε) :
    ∃ N, ∀ t S : ℂ_[p], ‖t‖ ≤ R → HasSum (fun n => c n * t ^ n) S → ‖S - ∑ n ∈ Finset.range N, c n * t ^ n‖ < ε := by
  have r0 := R0.trans_lt l
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg R0 r0.le) ((div_lt_one r0).2 l)).const_mul B
  rw [mul_zero] at this
  obtain ⟨N, k⟩ := eventually_atTop.1 (this.eventually_le_const (half_pos e))
  refine ⟨N, fun t S a s => (norm_sub_sum_range_le_of_hasSum s N fun n m => le_trans ?_ (k n m)).trans_lt (half_lt_self e)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h n) (by positivity))
  rw [norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_div_cancel₀ _ r0.ne']
  gcongr
theorem norm_eval_sub_eval_zero_lt_of_ne_zero (P : ℂ_[p][X]) (h : ∀ t, ‖t‖ ≤ r → P.eval t ≠ 0) (a : ‖x‖ ≤ r) : ‖P.eval x - P.eval 0‖ < ‖P.eval 0‖ := by
  have k : ‖eval x (P.roots.map (X - C ·)).prod - eval 0 (P.roots.map (X - C ·)).prod‖ < ‖eval 0 (P.roots.map (X - C ·)).prod‖ := by
    refine Multiset.prod_induction (fun f : ℂ_[p][X] => ‖f.eval x - f.eval 0‖ < ‖f.eval 0‖) _ (fun f g i j => ?_) (by simp) ?_
    · rw [eval_mul, eval_mul, show f.eval x * g.eval x - f.eval 0 * g.eval 0 = (f.eval x - f.eval 0) * g.eval x + f.eval 0 * (g.eval x - g.eval 0) by ring]
      refine ultrametric_norm_add_lt₇ ?_ ?_ <;> rw [norm_mul, norm_mul]
      · exact norm_eq_of_norm_sub_lt_norm₂ j ▸ mul_lt_mul_of_pos_right i (norm_eq_of_norm_sub_lt_norm₂ j ▸ (norm_nonneg _).trans_lt j)
      · exact mul_lt_mul_of_pos_left j ((norm_nonneg _).trans_lt i)
    · simp only [Multiset.forall_mem_map_iff]
      intro z m
      simpa using a.trans_lt (not_le.1 fun o => h z o (isRoot_of_mem_roots m))
  rw [(IsAlgClosed.splits P).eq_prod_roots, eval_mul, eval_mul, eval_C, eval_C, ← mul_sub, norm_mul, norm_mul]
  exact mul_lt_mul_of_pos_left k (norm_pos_iff.2 (leadingCoeff_ne_zero.2 fun o => h x a (by simp [o])))
theorem norm_tsum_sub_coeff_zero_lt_one {g : ℕ → ℂ_[p]} (g1 : ∀ n, ‖g n‖ ≤ 1) (o : ‖x‖ < 1) : ‖∑' n, g n * x ^ n - g 0‖ < 1 := by
  simpa using (norm_sub_sum_range_le_of_hasSum (hasSum_mul_pow_of_norm_le g1 o) 1 fun n m => (norm_mul_le_right_of_norm_le_one (g1 n)).trans ((norm_pow x n).trans_le (pow_le_of_le_one (norm_nonneg x) o.le (by omega)))).trans_lt o
theorem norm_sub_lt_one_on_sheet {S : Type} {T y ω A : S → ℂ_[p]} {c d g : ℕ → ℂ_[p]} {l : ℂ_[p]} {R ρ B' : ℝ} {o : S} (t1 : ∀ t, ‖t‖ ≤ R → ∃ s, T s = t) (t2 : ∀ s, ‖T s‖ ≤ R) (t0 : T o = 0) (lt : R < r)
    (c1 : ∀ n, ‖c n‖ * r ^ n ≤ B) (c2 : ∀ s, HasSum (fun n => c n * T s ^ n) (y s)) (d1 : ∀ n, ‖d n‖ * r ^ n ≤ B') (d2 : ∀ s, HasSum (fun n => d n * T s ^ n) (ω s)) (w1 : ∀ s, ‖ω s - 1‖ ≤ ρ) (ρ1 : ρ < 1)
    (g1 : ∀ n, ‖g n‖ ≤ 1) (g0 : ‖g 0‖ = 1) (l0 : l ≠ 0) (l1 : ‖l‖ ≤ 1) (l2 : ‖l * A o‖ ≤ 1) (e : ∀ s, y s = (∑' n, g n * (ω s - 1) ^ n) * (1 + l * A s))
    (a : ∀ s, ‖(A s - A o) ^ p - (A s - A o)‖ < 1) (s : S) : ‖A s - A o‖ < 1 := by
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_root (X ^ p - (X + 1) : ℂ_[p][X]) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [← C_1, degree_X_add_C, degree_X_pow]; exact_mod_cast hp.out.one_lt), degree_X_pow]; exact_mod_cast hp.out.ne_zero)
  replace hκ : κ ^ p - κ = 1 := by simpa [sub_eq_zero, sub_eq_iff_eq_add'] using hκ
  have κ1 := (norm_pow_le_of_norm_pow_sub_self_le (x := κ) (by simp [hκ]) le_rfl).2
  have n1 (s) : ‖A s - A o - κ‖ = 1 := by
    have := (norm_pow_le_of_norm_pow_sub_self_le (a s).le le_rfl).2
    refine (norm_sub_le_of_norm_le_of_norm_le this κ1).antisymm (not_lt.1 fun h => ?_)
    have := ultrametric_norm_sub_lt₄ (a s) (ultrametric_norm_sub_lt₄ ((norm_pow_sub_pow_le_norm_sub₇ this κ1 p).trans_lt h) h)
    rw [sub_sub_sub_comm _ (κ ^ p), sub_sub_cancel, hκ] at this
    simp at this
  have R0 := (norm_nonneg _).trans (t2 o)
  have L0 := norm_pos_iff.2 l0
  have w2 (s) := (w1 s).trans_lt ρ1
  have G1 (s) := norm_tsum_sub_coeff_zero_lt_one g1 (w2 s)
  have G2 (s) : ‖∑' n, g n * (ω s - 1) ^ n‖ = 1 := (norm_eq_of_norm_sub_lt_norm₂ (g0 ▸ G1 s)).trans g0
  obtain ⟨N₁, h₁⟩ := exists_uniform_partial_sum_approx lt R0 c1 L0
  obtain ⟨N₂, h₂⟩ := exists_uniform_partial_sum_approx lt R0 d1 L0
  obtain ⟨N, h⟩ := exists_uniform_partial_sum_approx (c := g) (B := 1) ρ1 ((norm_nonneg _).trans (w1 o)) (by simpa using g1) L0
  obtain ⟨P, hP⟩ : ∃ P : ℂ_[p][X], ∀ s, ‖P.eval (T s) - l * ((∑' n, g n * (ω s - 1) ^ n) * (A s - A o - κ))‖ < ‖l‖ := by
    refine ⟨∑ n ∈ Finset.range N₁, C (c n) * X ^ n - C (1 + l * A o + l * κ) * ∑ n ∈ Finset.range N, C (g n) * (∑ n ∈ Finset.range N₂, C (d n) * X ^ n - 1) ^ n, fun s => ?_⟩
    have i := h₂ _ _ (t2 s) (d2 s)
    rw [← sub_sub_sub_cancel_right _ _ 1] at i
    have j := (norm_sum_le_of_forall_le_of_nonneg (s := Finset.range N) (norm_nonneg _) fun n _ => (norm_mul_le_right_of_norm_le_one (g1 n)).trans (norm_pow_sub_pow_le_norm_sub₇ (w2 s).le (by simpa using norm_sub_le_of_norm_le_of_norm_le (w2 s).le (i.le.trans l1)) n)).trans_lt i
    convert ultrametric_norm_sub_lt₄ ((norm_mul_le_right_of_norm_le_one (ultrametric_norm_add_le₃ (ultrametric_norm_add_le₃ norm_one.le l2) ((norm_mul_le_right_of_norm_le_one l1).trans κ1))).trans_lt (ultrametric_norm_add_lt₇ (h _ _ (w1 s) (hasSum_mul_pow_of_norm_le g1 (w2 s))) j)) (h₁ _ _ (t2 s) (c2 s)) using 2
    simp only [eval_sub, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, eval_one, e, mul_sub (g _), Finset.sum_sub_distrib]
    ring
  have n2 (s) : ‖P.eval (T s)‖ = ‖l‖ := by
    have : ‖l * ((∑' n, g n * (ω s - 1) ^ n) * (A s - A o - κ))‖ = ‖l‖ := by rw [norm_mul, norm_mul, G2, n1]; ring
    exact (norm_eq_of_norm_sub_lt_norm₂ (this ▸ hP s)).trans this
  have k := norm_eval_sub_eval_zero_lt_of_ne_zero P (fun t m => (t1 t m).elim fun s e => norm_pos_iff.1 (by rwa [← e, n2])) (t2 s)
  rw [← t0, n2] at k
  have k2 := ultrametric_norm_add_lt₇ (ultrametric_norm_sub_lt₄ k (hP s)) (hP o)
  rw [show ∀ a b c d : ℂ_[p], a - b - (a - l * c) + (b - l * d) = l * (c - d) by intros; ring, norm_mul, mul_lt_iff_lt_one_right L0] at k2
  rw [← one_mul ‖A s - A o‖, ← G2 s, ← norm_mul, G2]
  convert ultrametric_norm_add_lt₇ k2 ((norm_mul_le_right_of_norm_le_one κ1).trans_lt (ultrametric_norm_sub_lt₄ (G1 s) (G1 o))) using 2
  ring
end ProPGrothendieck.CurveTowers.C
