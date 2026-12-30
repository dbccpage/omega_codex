import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open Polynomial IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [NormedField F] [IsUltrametricDist F]
theorem r1_add {u v : F} (h : ‖v‖ < ‖u‖) : ‖u + v‖ = ‖u‖ := by
  rw [norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]
theorem r1_sub (u v : F) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by simpa [sub_eq_add_neg] using norm_add_le_max u (-v)
theorem r1_pow {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (i : ℕ) : ‖x ^ i - y ^ i‖ ≤ ‖x - y‖ := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [show x ^ (i + 1) - y ^ (i + 1) = x * (x ^ i - y ^ i) + (x - y) * y ^ i by ring]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans h
    · exact mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy)
theorem r1_lip {P : F[X]} (h : ∀ i, ‖P.coeff i‖ ≤ 1) {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖P.eval x - P.eval y‖ ≤ ‖x - y‖ := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (r1_pow hx hy i)
theorem r1_unit {P : F[X]} (h : ∀ i, ‖P.coeff i‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) {x : F} (hx : ‖x‖ < 1) : ‖P.eval x‖ = 1 := by
  have := r1_lip h hx.le (y := 0) (by simp)
  rw [sub_zero, ← coeff_zero_eq_eval_zero] at this
  rw [← add_sub_cancel (P.coeff 0) (P.eval x), r1_add (h0 ▸ this.trans_lt hx), h0]
theorem r1_iso {P : F[X]} (h : ∀ i, ‖P.coeff i‖ ≤ 1) (h1 : ‖P.coeff 1‖ = 1) {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖P.eval x - P.eval y‖ = ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | n
  · simp
  have k : ∀ i, ‖P.divX.coeff i‖ ≤ 1 := fun i => coeff_divX (p := P) ▸ h _
  have u := r1_unit k (coeff_divX (p := P) ▸ h1) hx
  have l := r1_lip k hx.le hy.le
  have e : ∀ z, P.eval z = z * P.divX.eval z + P.coeff 0 := fun z => by
    conv_lhs => rw [← X_mul_divX_add P]
    rw [eval_add, eval_mul, eval_X, eval_C]
  have a : ‖(x - y) * P.divX.eval x‖ = ‖x - y‖ := by rw [norm_mul, u, mul_one]
  rw [e x, e y, show x * P.divX.eval x + P.coeff 0 - (y * P.divX.eval y + P.coeff 0) = (x - y) * P.divX.eval x + y * (P.divX.eval x - P.divX.eval y) by ring, r1_add, a]
  rw [a, norm_mul]
  exact (mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 n)) hy)
theorem r1_der {P : F[X]} (h : ∀ i, ‖P.coeff i‖ ≤ 1) (h1 : ‖P.coeff 1‖ = 1) {x : F} (hx : ‖x‖ < 1) : ‖(derivative P).eval x‖ = 1 :=
  r1_unit (fun i => by
    rw [coeff_derivative, norm_mul, ← Nat.cast_succ]
    exact mul_le_one₀ (h _) (norm_nonneg _) (norm_natCast_le_one F _)) (by simpa [coeff_derivative] using h1) hx
theorem r1_frob {p : ℕ} (hp : p.Prime) (b : ℕ) {a c : F} (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a ^ p ^ b - c ^ p ^ b - (a - c) ^ p ^ b‖ ≤ ‖(p : F)‖ * ‖a - c‖ := by
  have d : ‖a - c‖ ≤ 1 := (r1_sub _ _).trans (max_le ha hc)
  have e := add_pow_prime_pow_eq hp (a - c) c b
  rw [sub_add_cancel] at e
  rw [e, show ∀ u v w : F, u + v + w - v - u = w from fun _ _ _ => by ring, mul_assoc, norm_mul, norm_mul, norm_mul]
  refine mul_le_of_le_one_right (by positivity) (mul_le_one₀ hc (norm_nonneg _) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_))
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) d) (by positivity) (pow_le_one₀ (norm_nonneg _) hc)) (norm_nonneg _) (norm_natCast_le_one F _)
theorem r1_prod [IsAlgClosed F] {f : F[X]} (f0 : f ≠ 0) (h : ∀ w, f.eval w = 0 → ‖w‖ < 1 → (derivative f).eval w ≠ 0) :
    ∃ (T : Finset F) (c : ℝ), (T : Set F) = {w | f.eval w = 0 ∧ ‖w‖ < 1} ∧ ∀ z, ‖z‖ < 1 → ‖f.eval z‖ = c * ∏ r ∈ T, ‖z - r‖ := by
  classical
  have nd : (f.roots.filter (‖·‖ < 1)).Nodup := Multiset.nodup_iff_count_le_one.2 fun a => by
    rw [Multiset.count_filter, count_roots]
    split_ifs with m
    · exact not_lt.1 fun k => h a ((one_lt_rootMultiplicity_iff_isRoot f0).1 k).1 m ((one_lt_rootMultiplicity_iff_isRoot f0).1 k).2
    · exact zero_le_one
  refine ⟨⟨_, nd⟩, ‖f.leadingCoeff‖ * ((f.roots.filter (¬ ‖·‖ < 1)).map (‖·‖)).prod, Set.ext fun w => by simp [f0], fun z m => ?_⟩
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots, norm_mul, mul_assoc]
  congr 1
  conv_lhs => rw [← Multiset.filter_add_not (‖·‖ < 1) f.roots]
  rw [Multiset.map_add, Multiset.prod_add, norm_mul, mul_comm]
  have e : ∀ s : Multiset F, ‖(s.map (z - ·)).prod‖ = (s.map (‖z - ·‖)).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s i => simp [i]
  rw [e, e]
  congr 2
  refine Multiset.map_congr rfl fun r k => ?_
  rw [norm_sub_rev, sub_eq_add_neg, r1_add]
  rw [norm_neg]
  exact m.trans_le (not_lt.1 (Multiset.mem_filter.1 k).2)
variable {p b : ℕ} {β : F} {S Ψ : F[X]}
theorem r1_key (hp : p.Prime) (hS : ∀ i, ‖S.coeff i‖ ≤ 1) (hΨ : ∀ i, ‖Ψ.coeff i‖ ≤ 1) (s0 : S.coeff 0 = 0) (s1 : ‖S.coeff 1‖ = 1) (t1 : ‖Ψ.coeff 1‖ = 1) (hβ : ‖(p : F)‖ < ‖β‖)
    {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (n : x ≠ y) : ∃ u v, (S ^ p ^ b + C β * Ψ).eval x - (S ^ p ^ b + C β * Ψ).eval y = u + v ∧ ‖u‖ = ‖x - y‖ ^ p ^ b ∧ ‖v‖ = ‖β‖ * ‖x - y‖ := by
  have s : ∀ z, ‖z‖ < 1 → ‖S.eval z‖ ≤ 1 := fun z m => by
    have := r1_iso hS s1 m (y := 0) (by simp)
    rw [← coeff_zero_eq_eval_zero, s0, sub_zero, sub_zero] at this
    exact this ▸ m.le
  have a := r1_frob hp b (s x hx) (s y hy)
  rw [r1_iso hS s1 hx hy] at a
  have c : ‖β * (Ψ.eval x - Ψ.eval y)‖ = ‖β‖ * ‖x - y‖ := by rw [norm_mul, r1_iso hΨ t1 hx hy]
  refine ⟨(S.eval x - S.eval y) ^ p ^ b, β * (Ψ.eval x - Ψ.eval y) + (S.eval x ^ p ^ b - S.eval y ^ p ^ b - (S.eval x - S.eval y) ^ p ^ b), by simp; ring,
    by rw [norm_pow, r1_iso hS s1 hx hy], (r1_add ?_).trans c⟩
  exact a.trans_lt (c ▸ mul_lt_mul_of_pos_right hβ (norm_pos_iff.2 (sub_ne_zero.2 n)))
theorem r1_main [IsAlgClosed F] (hp : p.Prime) (b0 : b ≠ 0) (hS : ∀ i, ‖S.coeff i‖ ≤ 1) (hΨ : ∀ i, ‖Ψ.coeff i‖ ≤ 1) (s0 : S.coeff 0 = 0) (s1 : ‖S.coeff 1‖ = 1) (t0 : ‖Ψ.coeff 0‖ = 1)
    (t1 : ‖Ψ.coeff 1‖ = 1) (hβ : ‖(p : F)‖ < ‖β‖) (β1 : ‖β‖ < 1) {f : F[X]} (hf : f = S ^ p ^ b + C β * Ψ) {R : Set F} (hR : R = {w | f.eval w = 0 ∧ ‖w‖ < 1}) :
    R.ncard = p ^ b ∧ (∀ w ∈ R, ‖w‖ ^ p ^ b = ‖β‖ ∧ ‖(derivative f).eval w‖ = ‖β‖ ∧ ∀ w' ∈ R, w' ≠ w → ‖w' - w‖ ^ (p ^ b - 1) = ‖β‖) ∧
      ∀ (z : F) (r : ℝ), ‖z‖ < 1 → 0 ≤ r → r ^ (p ^ b - 1) < ‖β‖ → ‖f.eval z‖ ≤ ‖β‖ * r → ∃! w, w ∈ R ∧ ‖z - w‖ ≤ r := by
  have B0 : 0 < ‖β‖ := (norm_nonneg _).trans_lt hβ
  obtain ⟨m, hm⟩ : ∃ m, p ^ b = m + 2 := Nat.exists_eq_add_of_le' (Nat.one_lt_pow b0 hp.one_lt)
  have s : ∀ z, ‖z‖ < 1 → ‖S.eval z‖ = ‖z‖ := fun z m => by
    have := r1_iso hS s1 m (y := 0) (by simp)
    rwa [← coeff_zero_eq_eval_zero, s0, sub_zero, sub_zero] at this
  have t : ∀ z, ‖z‖ < 1 → ‖β * Ψ.eval z‖ = ‖β‖ := fun z m => by rw [norm_mul, r1_unit hΨ t0 m, mul_one]
  have ev : ∀ z, f.eval z = S.eval z ^ p ^ b + β * Ψ.eval z := fun z => by simp [hf]
  have d : ∀ z, ‖z‖ < 1 → ‖(derivative f).eval z‖ = ‖β‖ := fun z k => by
    have c : ‖β * (derivative Ψ).eval z‖ = ‖β‖ := by rw [norm_mul, r1_der hΨ t1 k, mul_one]
    obtain ⟨j, hj⟩ := dvd_pow_self p b0
    rw [show (derivative f).eval z = β * (derivative Ψ).eval z + p * (j * S.eval z ^ (p ^ b - 1) * (derivative S).eval z) by
      rw [hf, derivative_add, derivative_pow, hj]; simp; ring, r1_add, c]
    rw [c, norm_mul, norm_mul, norm_mul, r1_der hS s1 k, mul_one, norm_pow, s z k]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (norm_natCast_le_one F _) (by positivity) (pow_le_one₀ (norm_nonneg _) k.le))).trans_lt hβ
  have e0 : ‖f.eval 0‖ = ‖β‖ := by rw [ev, ← coeff_zero_eq_eval_zero S, s0, hm, zero_pow (by omega), zero_add, t 0 (by simp)]
  obtain ⟨T, c, hT, hc⟩ := r1_prod (f := f) (fun z => by simp [z, B0.ne] at e0) fun w _ k z => by simpa [z, B0.ne] using d w k
  rw [← hR] at hT
  have rw1 : ∀ w ∈ R, ‖w‖ ^ p ^ b = ‖β‖ := fun w k => by
    rw [hR] at k
    rw [← s w k.2, ← norm_pow, eq_neg_of_add_eq_zero_left ((ev w).symm.trans k.1), norm_neg, t w k.2]
  have rw2 : ∀ w ∈ R, ∀ w' ∈ R, w' ≠ w → ‖w' - w‖ ^ (p ^ b - 1) = ‖β‖ := fun w k w' k' n => by
    rw [hR] at k k'
    obtain ⟨u, v, e, a, a'⟩ := r1_key (b := b) hp hS hΨ s0 s1 t1 hβ k'.2 k.2 n
    rw [← hf, k.1, k'.1, sub_zero] at e
    rw [eq_neg_of_add_eq_zero_left e.symm, norm_neg, a', hm, pow_succ] at a
    rw [hm]
    exact (mul_right_cancel₀ (norm_pos_iff.2 (sub_ne_zero.2 n)).ne' a).symm
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq β (n := 2 * p ^ b) (by omega)
  have ny : (‖y‖ ^ 2) ^ p ^ b = ‖β‖ := by rw [← pow_mul, ← norm_pow, hy]
  have y0 : 0 < ‖y‖ := norm_pos_iff.2 fun z => by simp [z, hm, B0.ne] at ny
  have y1 : ‖y‖ < 1 := (pow_lt_one_iff_of_nonneg y0.le (n := 2 * p ^ b) (by omega)).1 (by rwa [pow_mul, ny])
  have y2 : ‖y‖ ^ 2 < ‖y‖ := by nlinarith
  have nw : ∀ w ∈ T, ‖w‖ = ‖y‖ ^ 2 := fun w k => (pow_left_inj₀ (norm_nonneg _) (by positivity) (n := p ^ b) (by omega)).1 ((rw1 w (hT ▸ k)).trans ny.symm)
  have c0 := hc 0 (by simp)
  have c1 := hc y y1
  rw [e0, Finset.prod_congr rfl fun w (k : w ∈ T) => show ‖0 - w‖ = ‖y‖ ^ 2 by simpa using nw w k, Finset.prod_const, ← ny] at c0
  rw [Finset.prod_congr rfl fun w (k : w ∈ T) => show ‖y - w‖ = ‖y‖ by rw [sub_eq_add_neg, r1_add (by rwa [norm_neg, nw w k])], Finset.prod_const, ev,
    r1_add (by rw [t y y1, norm_pow, s y y1, ← ny]; exact pow_lt_pow_left₀ y2 (by positivity) (by omega)), norm_pow, s y y1] at c1
  have N : T.card = p ^ b := by
    rw [sq, mul_pow, mul_pow, ← mul_assoc, ← c1] at c0
    exact (pow_right_injective₀ y0 y1.ne (mul_left_cancel₀ (pow_pos y0 _).ne' c0)).symm
  have cc : c = 1 := by
    rw [N] at c1
    exact (mul_left_eq_self₀.1 c1.symm).resolve_right (pow_pos y0 _).ne'
  refine ⟨by rw [← hT, Set.ncard_coe_finset, N], fun w k => ⟨rw1 w k, d w (hR ▸ k : _ ∧ _).2, rw2 w k⟩, fun z r z1 r0 hr hz => existsUnique_of_exists_of_unique ?_ ?_⟩
  · by_contra! n
    have g : ∀ w ∈ T, ‖β‖ ≤ ‖z - w‖ ^ (m + 1) := fun w k => not_lt.1 fun l => by
      have k' : w ∈ R := hT ▸ k
      have q := r0.trans_lt (n w k')
      have k'' := k'
      rw [hR] at k''
      obtain ⟨u, v, e, a, a'⟩ := r1_key (b := b) hp hS hΨ s0 s1 t1 hβ z1 k''.2 (sub_ne_zero.1 (norm_pos_iff.1 q))
      rw [← hf, k''.1, sub_zero, add_comm] at e
      rw [e, r1_add (by rw [a, a', hm, pow_succ]; exact mul_lt_mul_of_pos_right l q), a'] at hz
      exact (n w k').not_ge (le_of_mul_le_mul_left hz B0)
    have := Finset.prod_le_prod₀ (fun _ _ => B0.le) g
    rw [Finset.prod_const, N, Finset.prod_pow, ← one_mul (∏ _ ∈ T, _), ← cc, ← hc z z1, hm, pow_succ] at this
    have := this.trans (pow_le_pow_left₀ (norm_nonneg _) hz _)
    rw [mul_pow] at this
    rw [hm] at hr
    exact hr.not_ge (le_of_mul_le_mul_left this (pow_pos B0 _))
  · rintro w w' ⟨k, a⟩ ⟨k', a'⟩
    by_contra n
    have : ‖w - w'‖ ≤ r := by
      rw [show w - w' = (z - w') - (z - w) by ring]
      exact (r1_sub _ _).trans (max_le a' a)
    exact hr.not_ge (rw2 w' k' w k n ▸ pow_le_pow_left₀ (norm_nonneg _) this _)
end
theorem r1_holds : R1 := by
  rintro p _ K E ϖ Z b n d β S Ψ R ⟨-, E0, -⟩ - ⟨b0, co, s0, s1, t0, t1, -, hβ, nE, nd, -, -, hR⟩
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans p1
  have e0 : (0 : ℝ) < E := Nat.cast_pos.2 (Nat.pos_of_ne_zero E0)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun z => nd (z ▸ dvd_zero _))
  have n1 : (n : ℝ) < E := Nat.cast_lt.2 (by omega)
  have np : ‖(p : Qb p)‖ = (p : ℝ) ^ (-1 : ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, Real.rpow_neg_one]
  have q1 : 1 < p ^ b := Nat.one_lt_pow b0 hp.one_lt
  have qc : (p : ℝ) ^ b - 1 = (p ^ b - 1 : ℕ) := by rw [Nat.cast_pred (by omega), Nat.cast_pow]
  unfold HasValuationEq at hβ
  generalize hμ : (n / E : ℝ) = μ at hβ ⊢
  have rt : ∀ (k : ℕ) (a : Qb p), k ≠ 0 → ‖a‖ ^ k = ‖β‖ → HasValuationEq a (μ / k) := fun k a k0 h => (pow_left_inj₀ (norm_nonneg _) (by positivity) k0).1 (by
    rw [h, hβ, ← Real.rpow_mul_natCast p0.le, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 k0)])
  obtain ⟨a, c, e⟩ := r1_main hp b0 (fun i => (co i).2.2.1) (fun i => (co i).2.2.2) s0 s1 t0 t1
    (by rw [np, hβ]; exact Real.rpow_lt_rpow_of_exponent_lt p1 (neg_lt_neg (hμ ▸ (div_lt_one e0).2 n1)))
    (by rw [hβ]; exact Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (hμ ▸ div_pos n0 e0))) rfl hR
  refine ⟨a, fun w k => ⟨?_, (c w k).2.1.trans hβ, fun w' k' n => ?_⟩, fun z ρ z1 hρ hz => e z _ z1 (by positivity) ?_ ?_⟩
  · rw [← Nat.cast_pow]
    exact rt _ _ (by omega) (c w k).1
  · rw [qc]
    exact rt _ _ (by omega) ((c w k).2.2 w' k' n)
  · rw [hβ, ← Real.rpow_mul_natCast p0.le, neg_mul]
    rw [qc, div_lt_iff₀ (Nat.cast_pos.2 (by omega))] at hρ
    exact Real.rpow_lt_rpow_of_exponent_lt p1 (neg_lt_neg hρ)
  · rw [hβ, ← Real.rpow_add p0, ← neg_add]
    exact hz
end ProPGrothendieck.CurveTowers.R
