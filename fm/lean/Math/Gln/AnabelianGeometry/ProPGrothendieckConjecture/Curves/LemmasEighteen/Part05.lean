import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part04
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {F : IntermediateField K (Qb p)}
section
variable [FiniteDimensional K F] {b : ℝ}
theorem exists_polynomial_eval_embedding_eq_norm_le (b0 : 0 < b) (b1 : b < 1) (hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k)) {z : F} (hz : ‖z.1‖ = b) (x : F) (x1 : ‖x.1‖ < 1) :
    ∃ U ∈ (mapRingHom (algebraicClosureIntegers p).subtype).range, (∀ σ : F →ₐ[K] Qb p, U.eval (σ z) = σ x) ∧ ‖z.1 * (derivative U).eval z.1‖ ≤ ‖x.1‖ ∧ ‖U.eval 0‖ ≤ b ^ Module.finrank K F := by
  obtain ⟨a, rfl⟩ := exists_sum_smul_pow_eq_of_norm_eq b0 b1 hK hz x
  have o := norm_term_le_norm_sum_smul_pow b0 b1 hK hz a
  have n0 := Module.finrank_pos (R := K) (M := F)
  have s : ∀ i, ‖(a i).1‖ ≤ 1 ∧ (i.1 = 0 → ‖(a i).1‖ ≤ b ^ Module.finrank K F) := fun i => by
    by_cases c : a i = 0
    · simp [c]; intro; positivity
    obtain ⟨k, hk⟩ := hK _ (a i).2 (by simpa using c)
    have := (o i).trans_lt x1
    rw [norm_mul, norm_pow, hz, hk, ← zpow_natCast, ← zpow_add₀ b0.ne', zpow_lt_one_iff_right_of_lt_one₀ b0 b1] at this
    rw [hk, ← zpow_natCast, zpow_le_one_iff_right_of_lt_one₀ b0 b1, zpow_le_zpow_iff_right_of_lt_one₀ b0 b1]
    have := i.2
    have : 0 ≤ k := by nlinarith
    refine ⟨by positivity, fun e => ?_⟩
    have : 1 ≤ k := by nlinarith
    nlinarith
  refine ⟨∑ i, C (a i).1 * X ^ i.1, sum_mem fun i _ => mul_mem ⟨C ⟨_, (mem_algebraicClosureIntegers_iff _).2 (s i).1⟩, by simp⟩ (pow_mem (RingHom.mem_range.2 ⟨X, by simp⟩) _), fun σ => ?_, ?_, ?_⟩
  · simp [eval_finsetSum, Algebra.smul_def]
  · rw [derivative_sum, eval_finsetSum, Finset.mul_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => .trans ?_ (o i)
    have : z.1 * (derivative (C (a i).1 * X ^ i.1)).eval z.1 = (i.1 : Qb p) * ((a i).1 * z.1 ^ i.1) := by
      rcases i with ⟨_ | i, _⟩
      · simp
      · simp; ring
    rw [this, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  · rw [eval_finsetSum, Finset.sum_eq_single ⟨0, n0⟩ (fun i _ h => by simp [show i.1 ≠ 0 from fun e => h (Fin.ext e)]) (by simp)]
    simpa using (s _).2 rfl
theorem norm_mul_derivative_eval_eq_pow_mul_prod (b0 : 0 < b) (b1 : b < 1) (hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k)) {z : F} (hz : ‖z.1‖ = b) {g : (Qb p)[X]} (hg : g ∈ (mapRingHom (algebraicClosureIntegers p).subtype).range)
    (rg : ∀ σ : F →ₐ[K] Qb p, g.eval (σ z) = 0) (g0 : ‖g.eval 0‖ = b ^ Module.finrank K F) : ‖z.1 * (derivative g).eval z.1‖ = b ^ Module.finrank K F * ∏ σ ∈ Finset.univ.erase F.val, ‖σ z / z - 1‖ := by
  have z0 : z.1 ≠ 0 := norm_pos_iff.1 (hz ▸ b0)
  have k := norm_derivative_eval_root_eq_prod hg (fun σ : F →ₐ[K] Qb p => σ z) F.val
    (fun σ => by rwa [norm_algHom_apply_eq, hz]) (fun σ => by simpa using z0) (fun σ τ e => AlgHom.ext fun x => by
      obtain ⟨a, rfl⟩ := exists_sum_smul_pow_eq_of_norm_eq b0 b1 hK hz x
      simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, show σ z = τ z from e]) rg (by simp only [g0, norm_algHom_apply_eq, hz, Finset.prod_const, Finset.card_univ, AlgHom.card])
  have e1 : ∏ σ ∈ Finset.univ.erase F.val, ‖F.val z - σ z‖ = ∏ σ ∈ Finset.univ.erase F.val, b * ‖σ z / z - 1‖ := Finset.prod_congr rfl fun σ _ => by
    rw [← hz, ← norm_mul, norm_sub_rev, mul_sub, mul_div_cancel₀ _ z0, mul_one]; rfl
  rw [e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AlgHom.card] at k
  rw [norm_mul, hz, ← mul_pow_sub_one (Module.finrank_pos (R := K) (M := F)).ne', mul_assoc, ← k]; rfl
omit [FiniteDimensional K F] in
theorem false_of_norm_mul_derivative_eval_eq {ϖ u x : Qb p} {U H : (Qb p)[X]} {D : ℝ} (q : ‖(p : Qb p)‖ < D) (h : ‖ϖ / u ^ p - 1‖ < D) (h2 : ‖ϖ / u ^ p‖ = 1) (h3 : ‖ϖ‖ = ‖u‖ ^ p) (wp : 0 < ‖ϖ‖) (a1 : U.eval x = u) (a2 : H.eval x = ϖ / u ^ p - 1)
    (U2 : ‖x * (derivative U).eval x‖ ≤ ‖u‖) (H2 : ‖x * (derivative H).eval x‖ ≤ ‖ϖ / u ^ p - 1‖) (k : ‖x * (derivative (U ^ p * (H + 1) - C ϖ)).eval x‖ = ‖ϖ‖ * D) : False := by
  have e2 : x * (derivative (U ^ p * (H + 1) - C ϖ)).eval x = u ^ (p - 1) * (x * (derivative U).eval x) * p * (ϖ / u ^ p) + u ^ p * (x * (derivative H).eval x) := by
    simp [derivative_pow, a1, a2]; ring
  rw [e2] at k
  refine (k.ge.trans (IsUltrametricDist.norm_add_le_max _ _)).not_gt (max_lt ?_ ?_)
  · rw [norm_mul, norm_mul, norm_mul, h2, mul_one, norm_pow]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left q wp)
    rw [h3, ← pow_sub_one_mul (Fact.out : p.Prime).ne_zero ‖u‖]
    gcongr
  · rw [norm_mul, norm_pow, ← h3]
    exact mul_lt_mul_of_pos_left (H2.trans_lt h) wp
omit [FiniteDimensional K F] in
theorem norm_eval_zero_pow_mul_sub_C {ϖ : Qb p} {U H : (Qb p)[X]} (wp : 0 < ‖ϖ‖) (wl : ‖ϖ‖ < 1) (U3 : ‖U.eval 0‖ ≤ ‖ϖ‖) (H3 : ‖H.eval 0‖ ≤ ‖ϖ‖) : ‖(U ^ p * (H + 1) - C ϖ).eval 0‖ = ‖ϖ‖ := by
  have : ‖U.eval 0 ^ p * (H.eval 0 + 1)‖ < ‖-ϖ‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one₆ (w := _ + 1) (by simpa using H3.trans_lt wl), mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) U3 p).trans_lt (pow_lt_self_of_lt_one₀ wp wl (Fact.out : p.Prime).one_lt)
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_C]
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, norm_neg]
theorem false_of_norm_div_pow_sub_one_lt_prod (b0 : 0 < b) (b1 : b < 1) (hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k)) {z : F} (hz : ‖z.1‖ = b) {ϖ u : Qb p} (w0 : ϖ ∈ K) (w : ‖ϖ‖ = b ^ Module.finrank K F) (m : u ∈ F)
    {D : ℝ} (d : D = ∏ σ ∈ Finset.univ.erase F.val, ‖σ z / z - 1‖) (d1 : D ≤ 1) (q : ‖(p : Qb p)‖ < D) (h : ‖ϖ / u ^ p - 1‖ < D) : False := by
  have n0 := Module.finrank_pos (R := K) (M := F)
  have h1 := h.trans_le d1
  have h2 := norm_eq_one_of_norm_sub_one_lt_one₆ h1
  have wl : ‖ϖ‖ < 1 := w ▸ pow_lt_one₀ b0.le b1 n0.ne'
  have wp : 0 < ‖ϖ‖ := w ▸ pow_pos b0 _
  have u0 : u ^ p ≠ 0 := fun e => by simp [e] at h2
  have h3 : ‖ϖ‖ = ‖u‖ ^ p := by rwa [norm_div, div_eq_one_iff_eq (by simpa using u0), norm_pow] at h2
  lift u to F using m
  obtain ⟨y, hy⟩ : ∃ y : F, y.1 = ϖ / u.1 ^ p - 1 := ⟨⟨_, sub_mem (div_mem (F.algebraMap_mem ⟨ϖ, w0⟩) (pow_mem u.2 p)) (one_mem F)⟩, rfl⟩
  have e : u ^ p * (y + 1) = algebraMap K F ⟨ϖ, w0⟩ := Subtype.ext (by
    show u.1 ^ p * (y.1 + 1) = ϖ
    rw [hy, sub_add_cancel, mul_div_cancel₀ _ u0])
  obtain ⟨U, U0, U1, U2, U3⟩ := exists_polynomial_eval_embedding_eq_norm_le b0 b1 hK hz u (lt_of_pow_lt_pow_left₀ p zero_le_one (by rwa [← h3, one_pow]))
  obtain ⟨H, H0, H1, H2, H3⟩ := exists_polynomial_eval_embedding_eq_norm_le b0 b1 hK hz y (by rwa [hy])
  rw [← w] at U3 H3
  rw [hy] at H2
  refine false_of_norm_mul_derivative_eval_eq q h h2 h3 wp (U1 F.val) ((H1 F.val).trans hy) U2 H2 ?_
  rw [d, w]
  refine norm_mul_derivative_eval_eq_pow_mul_prod b0 b1 hK hz (sub_mem (mul_mem (pow_mem U0 _) (add_mem H0 (one_mem _))) (RingHom.mem_range.2 ⟨C ⟨ϖ, (mem_algebraicClosureIntegers_iff _).2 wl.le⟩, by simp⟩)) (fun σ => ?_) ((norm_eval_zero_pow_mul_sub_C wp wl U3 H3).trans w)
  rw [eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_C, U1, H1, ← map_one σ, ← map_add, ← map_pow, ← map_mul, e, σ.commutes]
  exact sub_self _
end
theorem norm_natCast_prime_eq_rpow_neg_one : ‖(p : Qb p)‖ = (p : ℝ) ^ (-1 : ℝ) := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p, Real.rpow_neg_one]
theorem nonneg_and_not_norm_div_pow_sub_one_lt {E : ℕ} {ϖ : Qb p} {l : ℝ} (ba : Ba K E ϖ) (df : HasSmallDifferent K E F l) : 0 ≤ l ∧ (l < 1 → ∀ u ∈ F, ¬ ‖ϖ / u ^ p - 1‖ < (p : ℝ) ^ (-l)) := by
  obtain ⟨-, E0, T, w0, w1, w2⟩ := ba
  obtain ⟨_, df⟩ := df
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have n0 := Module.finrank_pos (R := K) (M := F)
  set b : ℝ := p ^ (-(1 / (E * Module.finrank K F) : ℝ)) with hb
  have b0 : 0 < b := by positivity
  have b1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (by positivity))
  have hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k) := fun a m o => (w2 a m o).imp fun k e => e.trans (by
    rw [hb, ← Real.rpow_mul_intCast (by positivity)]; congr 1; push_cast; field_simp)
  have w : ‖ϖ‖ = b ^ Module.finrank K F := w1.trans (by
    rw [hb, ← Real.rpow_mul_natCast (by positivity)]; congr 1; field_simp)
  obtain ⟨z, hz⟩ := exists_norm_eq_of_norm_eq_pow_finrank b0 b1 hK T ⟨ϖ, w0⟩ w
  have d := df z hz
  clear_value b
  rw [finprod_cond_eq_prod_of_cond_iff _ (t := Finset.univ.erase F.val) (by simp)] at d
  have z0 : z.1 ≠ 0 := norm_pos_iff.1 (hz ▸ b0)
  have d1 : ∏ σ ∈ Finset.univ.erase F.val, ‖σ z / z - 1‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun σ _ => padicAlgCl_norm_sub_le_max.trans (by simp [norm_algHom_apply_eq, z0])
  refine ⟨by simpa using (Real.rpow_le_rpow_left_iff p1).1 (d.trans (d1.trans_eq (Real.rpow_zero _).symm)), fun l1 u m h => ?_⟩
  exact false_of_norm_div_pow_sub_one_lt_prod b0 b1 hK hz w0 w m rfl d1 ((norm_natCast_prime_eq_rpow_neg_one.trans_lt ((Real.rpow_lt_rpow_left_iff p1).2 (by linarith))).trans_le d) (h.trans_le d)
theorem norm_add_pow_pow_sub_le_mul {x y : Qb p} {s : ℝ} (a : ‖x‖ ≤ s) (b : ‖y‖ ≤ s) (n : ℕ) : ‖(x + y) ^ p ^ n - x ^ p ^ n - y ^ p ^ n‖ ≤ ‖(p : Qb p)‖ * (s ^ (p ^ n - 1) * ‖x‖) := by
  have s0 := (norm_nonneg _).trans a
  rw [add_pow_prime_pow_eq' Fact.out, add_assoc, add_sub_cancel_left, add_sub_cancel_left, norm_mul]
  refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_) (norm_nonneg _)
  obtain ⟨m0, m1⟩ := Finset.mem_Ioo.1 m
  rw [norm_mul, norm_mul, norm_pow, norm_pow, show p ^ n - 1 = k - 1 + (p ^ n - k) by omega, pow_add, ← pow_sub_one_mul m0.ne', mul_right_comm _ ‖x‖]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (by gcongr)
theorem norm_add_pow_pow_sub_le_norm_p {x y : Qb p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) : ‖(x + y) ^ p ^ n - x ^ p ^ n - y ^ p ^ n‖ ≤ ‖(p : Qb p)‖ :=
  (norm_add_pow_pow_sub_le_mul a b n).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using a))
theorem norm_add_pow_sub_le_one {x y : Qb p} {s : ℝ} (h : ‖(p : Qb p)‖ * s ^ p ≤ 1) (a : ‖x‖ ≤ s) (b : ‖y‖ ≤ s) : ‖(x + y) ^ p - x ^ p - y ^ p‖ ≤ 1 := by
  have s0 := (norm_nonneg _).trans a
  have := norm_add_pow_pow_sub_le_mul a b 1
  rw [pow_one] at this
  refine this.trans (.trans ?_ h)
  rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero s]
  gcongr
theorem norm_add_le_of_norm_le_of_norm_le₃ {x y : Qb p} {s : ℝ} (a : ‖x‖ ≤ s) (b : ‖y‖ ≤ s) : ‖x + y‖ ≤ s := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem norm_sum_pow_prime_sub_sum_pow_le_one {s : ℝ} (s0 : 0 ≤ s) (h : ‖(p : Qb p)‖ * s ^ p ≤ 1) {f : ℕ → Qb p} (a : ∀ i, ‖f i‖ ≤ s) (n : ℕ) : ‖(∑ i ∈ Finset.range n, f i) ^ p - ∑ i ∈ Finset.range n, f i ^ p‖ ≤ 1 := by
  induction n with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | succ n ih =>
    have := norm_add_le_of_norm_le_of_norm_le₃ ih (norm_add_pow_sub_le_one h (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg s0 (s := Finset.range n) fun i _ => a i) (a n))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    convert this using 2; ring
def caN (p : ℕ) [Fact p.Prime] {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ ≤ 1) : Submonoid (Qb p) where
  carrier := {x | ‖x - 1‖ < ρ}
  one_mem' := by simpa
  mul_mem' {x y} a b := by
    show ‖x * y - 1‖ < ρ
    rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ a)
    rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt_one₆ (lt_of_lt_of_le a r1), one_mul]
theorem norm_div_sub_one_lt_of_norm_sub_lt {x y : Qb p} {ρ : ℝ} (h : ‖x - y‖ < ρ * ‖y‖) : ‖x / y - 1‖ < ρ := by
  have : y ≠ 0 := fun e => by simp [e] at h; exact h.not_ge (norm_nonneg _)
  rwa [div_sub_one this, norm_div, div_lt_iff₀ (norm_pos_iff.2 this)]
theorem norm_sub_one_lt_of_norm_pow_pow_sub_one_lt {x : Qb p} {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ ≤ 1) (c : ℕ) (q : ‖(p : Qb p)‖ < ρ ^ p ^ c) (h : ‖x ^ p ^ c - 1‖ < ρ ^ p ^ c) : ‖x - 1‖ < ρ := by
  have := (padicAlgCl_norm_sub_le_max.trans_lt (max_lt h ((norm_add_pow_pow_sub_le_norm_p (norm_sub_one_lt_one_of_pow_prime_pow₅ c (h.trans_le (pow_le_one₀ r0.le r1))).le norm_one.le c).trans_lt q)))
  refine lt_of_pow_lt_pow_left₀ (p ^ c) r0.le ?_
  rw [← norm_pow]
  exact lt_of_eq_of_lt (congrArg norm (by rw [sub_add_cancel, one_pow]; ring)) this
theorem norm_natCast_pow_pow_sub_le (n d : ℕ) : ‖(d : Qb p) ^ p ^ n - d‖ ≤ ‖(p : Qb p)‖ := by
  induction d with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | succ d ih => convert norm_add_le_of_norm_le_of_norm_le₃ ih (norm_add_pow_pow_sub_le_norm_p (IsUltrametricDist.norm_natCast_le_one _ d) norm_one.le n) using 2; simp; ring
theorem norm_primitiveRoot_sub_one_eq_one {ω : Qb p} {d : ℕ} (h : IsPrimitiveRoot ω d) (n : ¬ p ∣ d) (d1 : 1 < d) : ‖ω‖ = 1 ∧ ‖ω - 1‖ = 1 := by
  have o : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (show d ≠ 0 by omega)).1 (by rw [← norm_pow, h.pow_eq_one, norm_one])
  have l : ∀ k, ‖1 - ω ^ k‖ ≤ 1 := fun k => padicAlgCl_norm_sub_le_max.trans (by simp [o])
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 + 1 := ⟨d - 2, by omega⟩
  have := congrArg norm h.prod_one_sub_pow_eq_order
  rw [← Nat.cast_add_one, padicAlgCl_norm_natCast_eq_one n, Finset.prod_range_succ', norm_mul, norm_prod, zero_add, pow_one] at this
  refine ⟨o, norm_sub_rev ω 1 ▸ le_antisymm (by simpa using l 1) ?_⟩
  exact this ▸ mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => l _)
theorem pow_apply_eq_self_of_finrank_eq_mul {F₂ : IntermediateField K (Qb p)} [FiniteDimensional K F] (τ : Qb p ≃ₐ[K] Qb p) {d : ℕ} (d0 : d ≠ 0) (le : F ≤ F₂) (r : Module.finrank K F₂ = Module.finrank K F * d)
    (h : ∀ a ∈ F₂, τ a ∈ F₂ ∧ (τ a = a ↔ a ∈ F)) : ∀ a ∈ F₂, (τ ^ d) a = a := by
  have n0 := Module.finrank_pos (R := K) (M := F)
  have : FiniteDimensional K F₂ := Module.finite_of_finrank_pos (by rw [r]; positivity)
  let f : F₂ →ₐ[K] F₂ := (τ.toAlgHom.comp F₂.val).codRestrict F₂.toSubalgebra fun a => (h _ a.2).1
  let g := AlgEquiv.ofBijective f f.bijective
  have k : ∀ (i : ℕ) (a : F₂), ((g ^ i) a).1 = (τ ^ i) a := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro a; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  have e : fixedField (Subgroup.zpowers g) = restrict le := IntermediateField.ext fun a => by
    rw [mem_restrict, ← (h _ a.2).2, mem_fixedField_iff]
    refine ⟨fun u => congrArg Subtype.val (u g (Subgroup.mem_zpowers g)), fun u => ?_⟩
    exact Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer _ a) (Subtype.ext u)
  have : Module.Free K (fixedField (Subgroup.zpowers g)) := .of_divisionRing _ _
  have : Module.Free (fixedField (Subgroup.zpowers g)) F₂ := .of_divisionRing _ _
  have t := Module.finrank_mul_finrank K (fixedField (Subgroup.zpowers g)) F₂
  rw [finrank_fixedField_eq_card, Nat.card_zpowers, e, ← (restrictAlgEquiv le).toLinearEquiv.finrank_eq, r, mul_right_inj' n0.ne'] at t
  intro a m
  rw [← k d ⟨a, m⟩, ← t, pow_orderOf_eq_one]; rfl
end ProPGrothendieck.CurveTowers.R
