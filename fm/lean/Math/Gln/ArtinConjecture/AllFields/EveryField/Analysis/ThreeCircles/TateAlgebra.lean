import Mathlib
noncomputable section
namespace ArtinAllFields.EF.An.Circ
open Filter Topology IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type}

theorem norm_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [norm_nat, Padic.norm_p]
theorem p1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
theorem p0 : (0 : ℝ) < p := one_pos.trans p1
theorem q0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 p0
theorem q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
theorem qe (e : ℕ) : 0 < (p : ℝ)⁻¹ ^ e := pow_pos q0 e
theorem qle {a b : ℕ} (h : a ≤ b) : (p : ℝ)⁻¹ ^ b ≤ (p : ℝ)⁻¹ ^ a := pow_le_pow_of_le_one q0.le q1.le h
theorem qe1 (e : ℕ) : (p : ℝ)⁻¹ ^ e ≤ 1 := pow_le_one₀ q0.le q1.le
theorem pne : (p : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (norm_p (p := p) ▸ q0)

section
variable {L : Type} [NormedField L] [IsUltrametricDist L] {a b : L} {c : ℝ}
theorem add_le (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := (norm_add_le_max _ _).trans (max_le h k)
theorem sub_le (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := sub_eq_add_neg a b ▸ add_le h (by rwa [norm_neg])
theorem le_left (h : ‖a - b‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a‖ ≤ c := by simpa using add_le h k
theorem le_right (h : ‖a - b‖ ≤ c) (k : ‖a‖ ≤ c) : ‖b‖ ≤ c := by simpa using sub_le k h
omit [IsUltrametricDist L] in
theorem mul_le (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ c) : ‖a * b‖ ≤ c := by simpa using norm_mul_le_of_le h k
omit [IsUltrametricDist L] in
theorem mul_le' (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ 1) : ‖a * b‖ ≤ c := by simpa using norm_mul_le_of_le h k
end

theorem norm_fact (k : ℕ) : ∃ v, (p - 1) * v ≤ k ∧ ‖(k.factorial : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ v := by
  refine ⟨padicValNat p k.factorial, by rw [sub_one_mul_padicValNat_factorial]; omega, ?_⟩
  rw [norm_nat, Padic.norm_eq_zpow_neg_valuation (mod_cast k.factorial_ne_zero)]
  simp

theorem cauchy [Finite ι] {Q : MvPolynomial ι ℂ_[p]} {c : ℝ} (h : ∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) → ‖Q.eval x‖ ≤ c) (m) : ‖Q.coeff m‖ ≤ c := by
  classical
  have := Fintype.ofFinite ι
  have c0 : 0 ≤ c := (norm_nonneg _).trans (h 0 (by simp))
  by_cases hm : m ∈ Q.support
  swap; · rwa [show Q.coeff m = 0 from MvPolynomial.notMem_support_iff.1 hm, norm_zero]
  obtain ⟨n, lt, n1⟩ : ∃ n, Q.totalDegree < n ∧ ‖(n : ℂ_[p])‖ = 1 :=
    ⟨p * Q.totalDegree + 1, by nlinarith [hp.out.one_lt], by rw [norm_nat, Padic.norm_natCast_eq_one_iff]; simp⟩
  have : NeZero (n : ℂ_[p]) := ⟨fun h => by simp [h] at n1⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] n
  have z1 : ‖ζ‖ = 1 := (hζ.isOfFinOrder (by omega)).norm_eq_one
  have z0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have deg {m} (hm : m ∈ Q.support) (i) : m i < n :=
    ((MvPolynomial.monomial_le_degreeOf i hm).trans (Q.degreeOf_le_totalDegree i)).trans_lt lt
  have e : ∑ k : ι → Fin n, Q.eval (fun i => ζ ^ (k i).1) / ∏ i, (ζ ^ (k i).1) ^ m i =
      ∑ m' ∈ Q.support, Q.coeff m' * ∏ i, ∑ k : Fin n, (ζ ^ m' i / ζ ^ m i) ^ k.1 := by
    simp only [MvPolynomial.eval_eq', Finset.sum_div, Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [div_pow, Finset.prod_div_distrib, mul_div_assoc, ← pow_mul, Nat.mul_comm]
  rw [Finset.sum_eq_single_of_mem m hm] at e
  · have := norm_sum_le_of_forall_le_of_nonneg (s := .univ) (f := fun k : ι → Fin n => Q.eval (fun i => ζ ^ (k i).1) / ∏ i, (ζ ^ (k i).1) ^ m i) c0
      fun k _ => by simpa [z1] using h (fun i => ζ ^ (k i).1) (by simp [z1])
    rw [e] at this
    simpa [z0, n1] using this
  · intro m' hm' ne
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ne
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rw [Fin.sum_univ_eq_sum_range fun k => (ζ ^ m' i / ζ ^ m i) ^ k, geom_sum_eq, div_pow, pow_right_comm, pow_right_comm _ (m i), hζ.1]
    · simp
    · exact fun h => hi (hζ.pow_inj (deg hm' i) (deg hm i) (eq_of_div_eq_one h))

open Polynomial in
theorem cauchy₁ {Q : ℂ_[p][X]} {c : ℝ} (h : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖Q.eval x‖ ≤ c) (n) : ‖Q.coeff n‖ ≤ c := by
  have e (Q : ℂ_[p][X]) : (Q.toMvPolynomial ()).coeff (.single () n) = Q.coeff n := by
    induction Q using Polynomial.induction_on' with
    | add _ _ a b => simp only [map_add, MvPolynomial.coeff_add, coeff_add, a, b]
    | monomial k a =>
      rw [coeff_monomial, ← C_mul_X_pow_eq_monomial]
      simp [MvPolynomial.coeff_X_pow, (Finsupp.single_injective ()).eq_iff]
  exact e Q ▸ cauchy (fun x hx => by simpa using h _ (hx ())) _

open Polynomial in
theorem divide {Q : ℂ_[p][X]} (h : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖Q.eval x‖ ≤ 1) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) :
    ∃ R : ℂ_[p][X], (∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖R.eval x‖ ≤ 1) ∧ ∀ x, Q.eval x = Q.eval a + (x - a) * R.eval x := by
  have pw {x : ℂ_[p]} (h : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := norm_pow x n ▸ pow_le_one₀ (norm_nonneg _) h
  refine ⟨Q /ₘ (X - C a), fun x hx => ?_, fun x => ?_⟩
  · rw [eval_eq_sum_range]
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => mul_le ?_ (pw hx _)
    rw [coeff_divByMonic_X_sub_C]
    exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => mul_le (pw ha _) (cauchy₁ h _)
  · have := congrArg (eval x) (modByMonic_add_div Q (X - C a)).symm
    rwa [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_C] at this

theorem norm_node (j n : ℕ) : ‖(p : ℂ_[p]) ^ j * n‖ ≤ (p : ℝ)⁻¹ ^ j := mul_le' (by rw [norm_pow, norm_p]) (norm_natCast_le_one _ n)

open Polynomial in
theorem circles₁ (j e : ℕ) {Q : ℂ_[p][X]} (h : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖Q.eval x‖ ≤ 1)
    (s : ∀ n : ℕ, ‖Q.eval ((p : ℂ_[p]) ^ (j + 1) * n)‖ ≤ (p : ℝ)⁻¹ ^ ((j + 3) * e)) {x : ℂ_[p]} (hx : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖Q.eval x‖ ≤ (p : ℝ)⁻¹ ^ e := by
  set π := (p : ℂ_[p]) ^ (j + 1)
  set ε := (p : ℝ)⁻¹ ^ ((j + 3) * e)
  let B (k : ℕ) (x : ℂ_[p]) := ∏ i ∈ .range k, (x - π * i)
  have hB (k n : ℕ) : B k (π * n) = n.choose k * (π ^ k * k.factorial) := by
    simp only [B, ← mul_sub, Finset.prod_mul_distrib, ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Finset.prod_const, Finset.card_range, Nat.cast_mul]
    ring
  have Bx (k) : ‖B k x‖ ≤ (p : ℝ)⁻¹ ^ k := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => sub_le hx ((norm_node _ i).trans ((qle (by omega)).trans (pow_one _).le))).trans (by simp)
  have key (k) (hk : k ≤ e) : ∃ R : ℂ_[p][X], (∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖R.eval x‖ ≤ 1) ∧ (∀ n : ℕ, ‖B k (π * n) * R.eval (π * n)‖ ≤ ε) ∧
      ‖Q.eval x - B k x * R.eval x‖ ≤ (p : ℝ)⁻¹ ^ e := by
    induction k with
    | zero => exact ⟨Q, h, by simpa [B] using s, by simp [B]⟩
    | succ k ih =>
      obtain ⟨R, r1, r2, r3⟩ := ih (by omega)
      obtain ⟨S, s1, s2⟩ := divide (a := π * k) r1 ((norm_node _ k).trans (qe1 _))
      have eq (y) : B (k + 1) y * S.eval y = B k y * R.eval y - B k y * R.eval (π * k) := by
        rw [s2 y]; simp only [B, Finset.prod_range_succ]; ring
      have c : ‖π ^ k * k.factorial * R.eval (π * k)‖ ≤ ε := by simpa only [hB, Nat.choose_self, Nat.cast_one, one_mul] using r2 k
      refine ⟨S, s1, fun n => eq _ ▸ sub_le (r2 n) (by rw [hB, mul_assoc]; exact mul_le (norm_natCast_le_one _ _) c), ?_⟩
      rw [eq, ← sub_add]
      refine add_le r3 (mul_le ((Bx k).trans (qe1 k)) ?_)
      obtain ⟨v, hv, f⟩ := norm_fact (p := p) k
      have : v ≤ k := (Nat.le_mul_of_pos_left v (Nat.sub_pos_of_lt hp.out.one_lt)).trans hv
      simp only [π, norm_mul, norm_pow, norm_p, f, ← pow_mul, ← pow_add] at c
      refine le_of_mul_le_mul_left (c.trans ?_) (qe _)
      rw [← pow_add]
      exact qle (by nlinarith)
  obtain ⟨R, r1, -, r3⟩ := key e le_rfl
  exact le_left r3 (mul_le' (Bx e) (r1 x (hx.trans q1.le)))

theorem circles_poly (ι : Type) [Finite ι] (j : ℕ) : ∃ a : ℕ, ∀ (Q : MvPolynomial ι ℂ_[p]) (e : ℕ), (∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) → ‖Q.eval x‖ ≤ 1) →
    (∀ n : ι → ℕ, ‖Q.eval fun i => (p : ℂ_[p]) ^ j * n i‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) → ∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ (p : ℝ)⁻¹) → ‖Q.eval x‖ ≤ (p : ℝ)⁻¹ ^ e := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨(j + 3) ^ Fintype.card ι, fun Q e h s x hx => ?_⟩
  suffices ∀ (S : Finset ι) (e : ℕ), (∀ n : ι → ℕ, ‖Q.eval fun i => (p : ℂ_[p]) ^ j * n i‖ ≤ (p : ℝ)⁻¹ ^ ((j + 3) ^ S.card * e)) →
      ∀ x : ι → ℂ_[p], (∀ i ∈ S, ‖x i‖ ≤ (p : ℝ)⁻¹) → (∀ i ∉ S, ∃ n : ℕ, x i = (p : ℂ_[p]) ^ j * n) → ‖Q.eval x‖ ≤ (p : ℝ)⁻¹ ^ e from
    this .univ e s x (fun i _ => hx i) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro e s x _ hx
    choose n hn using fun i => hx i (by simp)
    simpa [← hn] using s n
  | insert i S hi ih =>
    intro e s x x1 x2
    have x0 (k) : ‖x k‖ ≤ 1 := by
      by_cases hk : k ∈ insert i S
      exacts [(x1 k hk).trans q1.le, (x2 k hk).elim fun n h => h ▸ (norm_node j n).trans (qe1 j)]
    obtain ⟨R, hR⟩ : ∃ R : Polynomial ℂ_[p], ∀ t, R.eval t = Q.eval (Function.update x i t) := by
      refine ⟨Q.aeval fun k => if k = i then .X else .C (x k), fun t => ?_⟩
      rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      exact congrArg (MvPolynomial.eval · Q) (funext fun k => by by_cases h : k = i <;> simp [h])
    have := circles₁ (Q := R) j e (fun t ht => hR t ▸ h _ fun k => by by_cases h : k = i <;> simp [h, ht, x0]) (fun n => ?_) (x1 i (by simp))
    · simpa only [hR, Function.update_eq_self] using this
    rw [hR]
    refine ih _ (by rwa [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc] at s) _ (fun k hk => ?_) fun k hk => ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hi hk)]; exact x1 k (by simp [hk])
    by_cases h : k = i
    · exact ⟨p * n, by simp [h, pow_succ, mul_assoc]⟩
    · rw [Function.update_of_ne h]; exact x2 k (by simp [h, hk])

def IsPolydiscAnalytic (φ : (ι → ℂ_[p]) → ℂ_[p]) : Prop := ∀ ε > (0 : ℝ), ∃ Q : MvPolynomial ι ℂ_[p], ∀ x, (∀ i, ‖x i‖ ≤ 1) → ‖φ x - Q.eval x‖ ≤ ε

namespace IsPolydiscAnalytic
variable {φ ψ : (ι → ℂ_[p]) → ℂ_[p]}

theorem poly (Q : MvPolynomial ι ℂ_[p]) : IsPolydiscAnalytic fun x => Q.eval x := fun _ h => ⟨Q, by simp [h.le]⟩
theorem const (c : ℂ_[p]) : IsPolydiscAnalytic fun _ : ι → _ => c := by simpa using poly (ι := ι) (.C c)
theorem coord (i : ι) : IsPolydiscAnalytic fun x : ι → ℂ_[p] => x i := by simpa using poly (p := p) (.X i)

theorem closed (h : ∀ ε > (0 : ℝ), ∃ ψ, IsPolydiscAnalytic ψ ∧ ∀ x, (∀ i, ‖x i‖ ≤ 1) → ‖φ x - ψ x‖ ≤ ε) : IsPolydiscAnalytic φ := fun ε e =>
  let ⟨_, a, b⟩ := h ε e; (a ε e).imp fun Q c x hx => by simpa using add_le (b x hx) (c x hx)

theorem congr (h : IsPolydiscAnalytic ψ) (e : ∀ x, (∀ i, ‖x i‖ ≤ 1) → φ x = ψ x) : IsPolydiscAnalytic φ := closed fun _ e0 => ⟨ψ, h, fun x hx => by simp [e x hx, e0.le]⟩

theorem add (h : IsPolydiscAnalytic φ) (k : IsPolydiscAnalytic ψ) : IsPolydiscAnalytic fun x => φ x + ψ x := fun ε e =>
  let ⟨Q, a⟩ := h ε e; let ⟨R, b⟩ := k ε e; ⟨Q + R, fun x hx => by rw [map_add, add_sub_add_comm]; exact add_le (a x hx) (b x hx)⟩

theorem bdd (h : IsPolydiscAnalytic φ) : ∃ M > 0, ∀ x, (∀ i, ‖x i‖ ≤ 1) → ‖φ x‖ ≤ M := by
  have (Q : MvPolynomial ι ℂ_[p]) : ∃ M, ∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) → ‖Q.eval x‖ ≤ M := by
    induction Q using MvPolynomial.induction_on with
    | C a => exact ⟨‖a‖, by simp⟩
    | add _ _ a b => exact a.elim fun M a => b.elim fun M' b => ⟨M + M', fun x hx => by rw [map_add]; exact norm_add_le_of_le (a x hx) (b x hx)⟩
    | mul_X _ i a => exact a.imp fun M a x hx => by rw [map_mul, MvPolynomial.eval_X]; exact mul_le' (a x hx) (hx i)
  obtain ⟨Q, a⟩ := h 1 one_pos
  obtain ⟨M, b⟩ := this Q
  exact ⟨max 1 M, by positivity, fun x hx => le_left (le_max_of_le_left (a x hx)) (le_max_of_le_right (b x hx))⟩

theorem mul (h : IsPolydiscAnalytic φ) (k : IsPolydiscAnalytic ψ) : IsPolydiscAnalytic fun x => φ x * ψ x := fun ε e => by
  obtain ⟨M, M0, m⟩ := k.bdd
  obtain ⟨Q, a⟩ := h _ (div_pos e M0)
  obtain ⟨M', M0', m'⟩ := (poly Q).bdd
  obtain ⟨R, b⟩ := k _ (div_pos e M0')
  refine ⟨Q * R, fun x hx => ?_⟩
  rw [show φ x * ψ x - (Q * R).eval x = (φ x - Q.eval x) * ψ x + (ψ x - R.eval x) * Q.eval x by rw [map_mul]; ring]
  exact add_le ((norm_mul_le_of_le (a x hx) (m x hx)).trans (div_mul_cancel₀ _ M0.ne').le)
    ((norm_mul_le_of_le (b x hx) (m' x hx)).trans (div_mul_cancel₀ _ M0'.ne').le)

variable (p ι) in
def ring : Subring ((ι → ℂ_[p]) → ℂ_[p]) where
  carrier := {φ | IsPolydiscAnalytic φ}
  zero_mem' := const 0
  one_mem' := const 1
  add_mem' := add
  mul_mem' := mul
  neg_mem' h := ((const (-1)).mul h).congr (by simp)

theorem sub (h : IsPolydiscAnalytic φ) (k : IsPolydiscAnalytic ψ) : IsPolydiscAnalytic fun x => φ x - ψ x := (ring p ι).sub_mem h k
theorem pow (h : IsPolydiscAnalytic φ) (n : ℕ) : IsPolydiscAnalytic fun x => φ x ^ n := (ring p ι).pow_mem h n
theorem sum {J : Type} {S : Finset J} {φ : J → (ι → ℂ_[p]) → ℂ_[p]} (h : ∀ j ∈ S, IsPolydiscAnalytic (φ j)) : IsPolydiscAnalytic fun x => ∑ j ∈ S, φ j x :=
  congr ((ring p ι).sum_mem h) (by simp)
theorem prod {J : Type} {S : Finset J} {φ : J → (ι → ℂ_[p]) → ℂ_[p]} (h : ∀ j, IsPolydiscAnalytic (φ j)) : IsPolydiscAnalytic fun x => ∏ j ∈ S, φ j x :=
  congr ((ring p ι).prod_mem (t := S) fun j _ => h j) (by simp)
theorem ite (c : Prop) [Decidable c] (h : IsPolydiscAnalytic φ) (k : IsPolydiscAnalytic ψ) : IsPolydiscAnalytic fun x => if c then φ x else ψ x := by by_cases c <;> simpa [*]

theorem eval₂ {J : Type} {φ : J → (ι → ℂ_[p]) → ℂ_[p]} (h : ∀ j, IsPolydiscAnalytic (φ j)) (f : ℤ →+* ℂ_[p]) (Q : MvPolynomial J ℤ) : IsPolydiscAnalytic fun x => Q.eval₂ f (φ · x) := by
  simp only [MvPolynomial.eval₂_eq]
  exact sum fun _ _ => (const _).mul (prod fun j => (h j).pow _)

theorem det {J : Type} [Fintype J] [DecidableEq J] {A : (ι → ℂ_[p]) → Matrix J J ℂ_[p]} (h : ∀ i j, IsPolydiscAnalytic (A · i j)) : IsPolydiscAnalytic fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ => (const _).mul (prod fun j => h _ _)

theorem series (h : IsPolydiscAnalytic ψ) {r : ℝ} (le : ∀ x, (∀ i, ‖x i‖ ≤ 1) → ‖ψ x‖ ≤ r) {c : ℕ → ℂ_[p]} (t : Tendsto (fun k => ‖c k‖ * r ^ k) atTop (𝓝 0))
    (s : ∀ x, (∀ i, ‖x i‖ ≤ 1) → HasSum (fun k => c k * ψ x ^ k) (φ x)) : IsPolydiscAnalytic φ := closed fun ε e => by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (t.eventually_le_const e)
  refine ⟨fun x => ∑ k ∈ .range n, c k * ψ x ^ k, sum fun k _ => (const _).mul (h.pow k), fun x hx => ?_⟩
  rw [← ((hasSum_nat_add_iff' n).2 (s x hx)).tsum_eq]
  refine norm_tsum_le_of_forall_le fun k => le_trans ?_ (hn (k + n) (by omega))
  rw [norm_mul, norm_pow]; gcongr; exact le x hx

theorem inv (h : IsPolydiscAnalytic φ) {r : ℝ} (r1 : r < 1) (le : ∀ x, (∀ i, ‖x i‖ ≤ 1) → ‖1 - φ x‖ ≤ r) : IsPolydiscAnalytic fun x => (φ x)⁻¹ :=
  ((const 1).sub h).series (c := fun _ => 1) le (by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans (le 0 (by simp))) r1)
    fun x hx => by simpa using hasSum_geometric_of_norm_lt_one ((le x hx).trans_lt r1)
end IsPolydiscAnalytic

variable (p) in
theorem three_circles_analytic (ι : Type) [Finite ι] (j : ℕ) : ∃ a : ℕ, ∀ (φ : (ι → ℂ_[p]) → ℂ_[p]) (e : ℕ), IsPolydiscAnalytic φ → (∀ x, (∀ i, ‖x i‖ ≤ 1) → ‖φ x‖ ≤ 1) →
    (∀ n : ι → ℕ, ‖φ fun i => (p : ℂ_[p]) ^ j * n i‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) → ∀ x, (∀ i, ‖x i‖ ≤ (p : ℝ)⁻¹) → ‖φ x‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨a, h⟩ := circles_poly (p := p) ι j
  refine ⟨a, fun φ e an le s x hx => ?_⟩
  obtain ⟨Q, hQ⟩ := an _ (qe (p := p) (a * e + e))
  refine le_left ((hQ x fun i => (hx i).trans q1.le).trans (qle (by omega))) (h Q e (fun x hx => le_right ((hQ x hx).trans (qe1 _)) (le x hx))
    (fun n => le_right ((hQ _ fun i => (norm_node j _).trans (qe1 _)).trans (qle (by omega))) (s n)) x hx)

end ArtinAllFields.EF.An.Circ
