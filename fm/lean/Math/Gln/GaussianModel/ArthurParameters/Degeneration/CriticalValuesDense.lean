import Gln.GaussianModel.ArthurParameters.Degeneration.Defs
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Filter Topology
variable {k : Type} [Field k]

namespace Critical

theorem exists_rat {F : Bool → ℝ → ℝ} (c : ∀ i, Continuous (F i)) (top : ∀ i, Tendsto (F i) atTop atTop) {κ u v : ℝ}
    (fin : {w | F false w = κ}.Finite) {W : Bool → ℝ} (le : F false (W false) * F true (W true) ≤ u) (l : u < v) :
    ∃ w : Bool → ℚ, (∀ i, W i < w i) ∧ F false (w false) * F true (w true) ∈ Set.Ioo u v ∧ F false (w false) ≠ κ := by
  have t i : Tendsto (fun x => F i (W i + x)) atTop atTop := (top i).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have := c false; have := c true
  obtain ⟨x, p, e⟩ := intermediate_value_Ioi (a := 0) (Continuous.continuousOn (by fun_prop)) ((t false).atTop_mul_atTop₀ (t true))
    (show (u + v) / 2 ∈ _ by simp; linarith)
  have near {G : ℝ → ℝ} (c : Continuous G) (i) (h : G (W i + x) ∈ Set.Ioo u v) : ∃ w : ℚ, W i < w ∧ G w ∈ Set.Ioo u v ∧ F false w ≠ κ := by
    obtain ⟨_, ⟨⟨w, rfl⟩, n⟩, a, b⟩ := (Dense.sdiff_finite (Rat.denseRange_cast (𝕜 := ℝ)) fin).exists_mem_open
      ((isOpen_Ioi (a := W i)).inter (isOpen_Ioo.preimage c)) ⟨_, lt_add_of_pos_right (W i) (show 0 < x from p), h⟩
    exact ⟨w, a, b, n⟩
  obtain ⟨a, p, q, r⟩ := near (G := fun w => F false w * F true (W true + x)) (by fun_prop) false (by beta_reduce at e; constructor <;> linarith)
  obtain ⟨b, p', q, -⟩ := near (G := fun w => F false a * F true w) (by fun_prop) true q
  exact ⟨fun i => bif i then b else a, Bool.forall_bool.2 ⟨p, p'⟩, q, r⟩

theorem exists_nat {ι : Type} [Fintype ι] (q : ι → ℚ) (h : ∀ i, (0 : ℝ) ≤ q i) : ∃ A : ℕ, 0 < A ∧ ∀ i, ∃ n : ℕ, (n : ℝ) = A * q i := by
  refine ⟨∏ i, (q i).den, by positivity, fun i => ?_⟩
  obtain ⟨j, e⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  obtain ⟨n, z⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (h i)))
  have : (q i : ℝ) * (q i).den = n := mod_cast (Rat.mul_den_eq_num _).trans (congrArg Int.cast z)
  exact ⟨n * j, by rw [e]; push_cast; linear_combination -j * this⟩

open Polynomial in
theorem exists_polynomial {T : Cone k} {x : T.EigenvectorSplitting} {n : ℕ} (h : x.Positive n) :
    ∃ Q : ℝ[X], 0 < Q.degree ∧ 0 < Q.leadingCoeff ∧ ∀ w, Q.eval w = ∑ d ∈ x.weights, x.mass d * (w + d) ^ (n + 1) := by
  obtain ⟨N, l, z, p⟩ := h
  let Q : ℝ[X] := ∑ d ∈ x.weights, C (x.mass d) * (X + C (d : ℝ)) ^ (n + 1)
  have c j : Q.coeff j = (∑ d ∈ x.weights, x.mass d * (d : ℝ) ^ (n + 1 - j)) * (n + 1).choose j := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, Finset.sum_mul, mul_assoc]
  have top : 0 < Q.coeff (n + 1 - N) := by
    rw [c, show n + 1 - (n + 1 - N) = N by omega]; exact mul_pos p (mod_cast Nat.choose_pos (by omega))
  have d : Q.natDegree = n + 1 - N := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j h => by
    obtain a | a := lt_or_ge (n + 1) j
    · simp [c, Nat.choose_eq_zero_of_lt a]
    · rw [c, z _ (by omega), zero_mul]) top.ne'
  exact ⟨Q, natDegree_pos_iff_degree_pos.1 (by omega), by rwa [leadingCoeff, d], by simp [Q, eval_finsetSum]⟩

end Critical

namespace Carrier
variable {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} (𝒦 : Carrier C T) (x : ∀ i, (T i).EigenvectorSplitting) (n : ℕ)

def critical (A : ℕ) (e w : Bool → ℕ) (N : ℕ) (i : Bool) : ℝ :=
  ∑ d ∈ (x i).weights, (x i).mass d * ((N * w i + (N * A + 1) * 𝒦.a i * d) / (N * e i - 𝒦.a i * d)) ^ (n + 1)

theorem tendsto_critical (A : ℕ) {e : Bool → ℕ} (w : Bool → ℕ) {i : Bool} (h : 0 < e i) : Tendsto (fun N => 𝒦.critical x n A e w N i) atTop
    (𝓝 (∑ d ∈ (x i).weights, (x i).mass d * ((w i + A * 𝒦.a i * d) / e i) ^ (n + 1))) := by
  refine tendsto_finsetSum _ fun d _ => .const_mul _ (.pow ?_ _)
  have z := tendsto_const_div_atTop_nhds_zero_nat (𝒦.a i * d : ℝ)
  have := (z.const_add (w i + A * 𝒦.a i * d : ℝ)).div (z.const_sub (e i : ℝ)) (by simpa using h.ne')
  rw [add_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N p
  have p : (N : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, ← mul_div_mul_left _ _ p]
  congr 1 <;> field_simp
  ring

variable {x n} in
theorem exists_critical (h : ∀ i, (x i).Positive n) {u v : ℝ} (le : 𝒦.bound x n ≤ u) (l : u < v) (κ : ℝ) : ∃ (A : ℕ) (e w : Bool → ℕ),
    (∀ i, 0 < e i ∧ 50 * e i ≤ A * 𝒦.s * (T i).unit ∧ 50 * A * (𝒦.a i * (T i).spread + 𝒦.s) * (T i).unit ≤ w i) ∧
    ∀ᶠ N in atTop, 𝒦.critical x n A e w N false * 𝒦.critical x n A e w N true ∈ Set.Ioo u v ∧ 𝒦.critical x n A e w N false ≠ κ := by
  have s := 𝒦.s_pos
  have unit i : (0 : ℝ) < (T i).unit := mod_cast (T i).unit_pos
  have a i : (0 : ℝ) < 𝒦.a i := mod_cast 𝒦.a_pos i
  choose ε lo hi using fun i => exists_rat_btwn (show 𝒦.s * (T i).unit / 100 < 𝒦.s * (T i).unit / 50 by linarith [mul_pos s (unit i)])
  have pos i : (0 : ℝ) < ε i := by linarith [mul_pos s (unit i), lo i]
  choose Q deg lead eval using fun i => Critical.exists_polynomial (h i)
  let F i (w : ℝ) := ∑ d ∈ (x i).weights, (x i).mass d * ((w + 𝒦.a i * d) / ε i) ^ (n + 1)
  let W i : ℝ := 50 * (𝒦.a i * (T i).spread + 𝒦.s) * (T i).unit
  have eq i : F i = fun w : ℝ => (𝒦.a i / ε i : ℝ) ^ (n + 1) * (Q i).eval (w / 𝒦.a i) := funext fun w => by
    rw [eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have := a i
    rw [mul_left_comm, ← mul_pow]; congr 2; field_simp
  have c i := pow_pos (div_pos (a i) (pos i)) (n + 1)
  have size i : |F i (W i)| ≤ (∑ d ∈ (x i).weights, |(x i).mass d|) * (10 ^ 4 * (1 + 𝒦.a i * (T i).spread / 𝒦.s)) ^ (n + 1) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun d m => ?_)
    have b : |(d : ℝ)| ≤ (T i).spread * (T i).unit := mod_cast (x i).abs_le d m
    rw [abs_mul, abs_pow]
    gcongr
    rw [abs_div, abs_of_pos (pos i), div_le_iff₀ (pos i)]
    grw [← lo i, abs_add_le, abs_mul (𝒦.a i : ℝ), b, abs_of_pos (a i), abs_of_nonneg (by positivity)]
    calc _ ≤ 100 * (𝒦.a i * (T i).spread + 𝒦.s) * (T i).unit := by
          have : (0 : ℝ) ≤ 𝒦.a i * (T i).spread * (T i).unit := by positivity
          simp only [W]; linarith [mul_pos s (unit i)]
      _ = _ := by field_simp; ring
  obtain ⟨ω, big, mem, ne⟩ := Critical.exists_rat (F := F) (W := W) (κ := κ) (by fun_prop)
    (fun i => eq i ▸ (((Q i).tendsto_atTop_of_leadingCoeff_nonneg (deg i) (lead i).le).comp (tendsto_id.atTop_div_const (a i))).const_mul_atTop (c i))
    (by
      have z : Q false - .C (κ / (𝒦.a false / ε false : ℝ) ^ (n + 1)) ≠ 0 := fun z => (deg false).not_ge (sub_eq_zero.1 z ▸ Polynomial.degree_C_le)
      refine ((Polynomial.finite_setOfPred_isRoot z).image (· * (𝒦.a false : ℝ))).subset fun w (e : _ = κ) => ⟨_, ?_, div_mul_cancel₀ w (a false).ne'⟩
      simp only [← e, eq, Set.mem_ofPred, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, mul_div_cancel_left₀ _ (c false).ne', sub_self])
    (by
      grw [← le, le_abs_self (F _ _ * _), abs_mul, bound, Fintype.prod_bool, mul_comm |F _ _|, size, size]) l
  obtain ⟨A, p, num⟩ := Critical.exists_nat (Sum.elim ε ω) (Sum.rec (fun i => (pos i).le) fun i => le_trans (by positivity) (big i).le)
  choose e he using fun i => num (.inl i)
  choose w hw using fun i => num (.inr i)
  dsimp at he hw
  have p : (0 : ℝ) < A := mod_cast p
  have pos' i : 0 < e i := Nat.cast_pos.1 (he i ▸ mul_pos p (pos i))
  have lim i : Tendsto (fun N => 𝒦.critical x n A e w N i) atTop (𝓝 (F i (ω i))) := by
    convert 𝒦.tendsto_critical x n A w (pos' i) using 2
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [he, hw, mul_assoc, ← mul_add, mul_div_mul_left _ _ p.ne']
  refine ⟨A, e, w, fun i => ⟨pos' i, ?_, ?_⟩, (((lim false).mul (lim true)).eventually (isOpen_Ioo.mem_nhds mem)).and ((lim false).eventually_ne ne)⟩
  · rw [he]; nlinarith [hi i]
  · rw [hw]; have := big i; simp only [W] at this; nlinarith

end Carrier
end ArthurParameters.Cut
