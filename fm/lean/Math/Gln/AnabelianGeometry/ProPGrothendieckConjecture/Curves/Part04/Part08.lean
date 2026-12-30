import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Finset
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

def residueCongruent (v : AbsoluteValue F ℝ) (a b : F) : Prop := v a ≤ 1 ∧ v (a - b) < 1

theorem abv_mul_le_one {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one₀ ha (v.nonneg _) hb
theorem abv_mul_lt_one {a b : F} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ha (v.nonneg _) hb
theorem abv_pow_le_one {a : F} (ha : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ (v.nonneg _) ha
theorem residueCongruent_refl {a : F} (ha : v a ≤ 1) : residueCongruent v a a := ⟨ha, by simp⟩

section
variable (h : IsNonarchimedean v)
include h
theorem abv_add_lt_of_lt {a b : F} {r : ℝ} (ha : v a < r) (hb : v b < r) : v (a + b) < r :=
  (h a b).trans_lt (max_lt ha hb)
theorem abv_add_le_of_le {a b : F} {r : ℝ} (ha : v a ≤ r) (hb : v b ≤ r) : v (a + b) ≤ r :=
  (h a b).trans (max_le ha hb)
theorem abv_sub_lt_of_lt {a b : F} {r : ℝ} (ha : v a < r) (hb : v b < r) : v (a - b) < r := by
  rw [sub_eq_add_neg]; exact abv_add_lt_of_lt h ha (by rwa [v.map_neg])
theorem abv_sub_le_of_le {a b : F} {r : ℝ} (ha : v a ≤ r) (hb : v b ≤ r) : v (a - b) ≤ r := by
  rw [sub_eq_add_neg]; exact abv_add_le_of_le h ha (by rwa [v.map_neg])
theorem abv_sum_le_of_forall_le₂ {ι : Type} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, v (f i) ≤ r) :
    v (∑ i ∈ s, f i) ≤ r :=
  sum_induction f (fun a => v a ≤ r) (fun _ _ => abv_add_le_of_le h) (by simpa using hr) hf
theorem abv_right_le_one_of_residueCongruent {a b : F} (e : residueCongruent v a b) : v b ≤ 1 := by
  have := abv_sub_le_of_le h e.1 e.2.le; rwa [sub_sub_cancel] at this
theorem residueCongruent_symm {a b : F} (e : residueCongruent v a b) : residueCongruent v b a := ⟨abv_right_le_one_of_residueCongruent h e, by rw [v.map_sub]; exact e.2⟩
theorem residueCongruent_trans {a b c : F} (e : residueCongruent v a b) (e' : residueCongruent v b c) : residueCongruent v a c :=
  ⟨e.1, by have := abv_add_lt_of_lt h e.2 e'.2; rwa [sub_add_sub_cancel] at this⟩
theorem residueCongruent_add {a b c d : F} (e : residueCongruent v a b) (e' : residueCongruent v c d) : residueCongruent v (a + c) (b + d) :=
  ⟨abv_add_le_of_le h e.1 e'.1, by rw [add_sub_add_comm]; exact abv_add_lt_of_lt h e.2 e'.2⟩
theorem residueCongruent_mul {a b c d : F} (e : residueCongruent v a b) (e' : residueCongruent v c d) : residueCongruent v (a * c) (b * d) :=
  ⟨abv_mul_le_one e.1 e'.1, by
    rw [show a * c - b * d = a * (c - d) + d * (a - b) by ring]
    exact abv_add_lt_of_lt h (abv_mul_lt_one e.1 e'.2) (abv_mul_lt_one (abv_right_le_one_of_residueCongruent h e') e.2)⟩
theorem residueCongruent_add_of_abv_lt_one {a b : F} (ha : v a ≤ 1) (hb : v b < 1) : residueCongruent v (a + b) a :=
  ⟨abv_add_le_of_le h ha hb.le, by rwa [add_sub_cancel_left]⟩
theorem residueCongruent_sum {ι : Type} (s : Finset ι) (f g : ι → F) (e : ∀ i ∈ s, residueCongruent v (f i) (g i)) :
    residueCongruent v (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact residueCongruent_refl (by simp)
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact residueCongruent_add h (e a (mem_insert_self _ _)) (ih fun i hi => e i (mem_insert_of_mem hi))
theorem residueCongruent_prod {ι : Type} (s : Finset ι) (f g : ι → F) (e : ∀ i ∈ s, residueCongruent v (f i) (g i)) :
    residueCongruent v (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact residueCongruent_refl (by simp)
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact residueCongruent_mul h (e a (mem_insert_self _ _)) (ih fun i hi => e i (mem_insert_of_mem hi))
theorem residueCongruent_pow {a b : F} (e : residueCongruent v a b) (n : ℕ) : residueCongruent v (a ^ n) (b ^ n) := by
  simpa using residueCongruent_prod h (range n) (fun _ => a) (fun _ => b) fun _ _ => e
theorem abv_eq_one_of_residueCongruent {a b : F} (e : residueCongruent v a b) (hb : v b = 1) : v a = 1 := by
  refine le_antisymm e.1 (not_lt.1 fun ha => ?_)
  have := abv_sub_lt_of_lt h ha e.2
  rw [sub_sub_cancel] at this; exact this.ne hb
theorem residueCongruent_inv {a b : F} (e : residueCongruent v a b) (hb : v b = 1) : residueCongruent v a⁻¹ b⁻¹ := by
  have ha := abv_eq_one_of_residueCongruent h e hb
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  refine ⟨by rw [map_inv₀, ha, inv_one], ?_⟩
  rw [inv_sub_inv a0 b0, map_div₀, map_mul, ha, hb, mul_one, div_one, v.map_sub]; exact e.2

def abvIntegerSubring₂ : Subring F where
  carrier := {a | v a ≤ 1}
  mul_mem' := abv_mul_le_one
  one_mem' := by simp
  add_mem' := abv_add_le_of_le h
  zero_mem' := by simp
  neg_mem' := fun ha => by simpa using ha

variable {p : ℕ} (hp : p.Prime) (hv : v (p : F) < 1)
include hp hv
theorem frobenius_residueCongruent_add_pow_prime {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : residueCongruent v ((a + b) ^ p) (a ^ p + b ^ p) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨a, ha⟩ : abvIntegerSubring₂ h) ⟨b, hb⟩
  have e : (a + b) ^ p = a ^ p + b ^ p + a * b * r * p := by
    have := congrArg Subtype.val hr
    push_cast at this; rw [this]; ring
  rw [e]
  exact residueCongruent_add_of_abv_lt_one h (abv_add_le_of_le h (abv_pow_le_one ha _) (abv_pow_le_one hb _)) (abv_mul_lt_one (abv_mul_le_one (abv_mul_le_one ha hb) r.2) hv)
theorem frobenius_residueCongruent_sum_pow_prime {ι : Type} (s : Finset ι) (f : ι → F) (e : ∀ i ∈ s, v (f i) ≤ 1) :
    residueCongruent v ((∑ i ∈ s, f i) ^ p) (∑ i ∈ s, f i ^ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hp.ne_zero] using residueCongruent_refl (v := v) (a := 0) (by simp)
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have e' := fun i hi => e i (mem_insert_of_mem hi)
    have ea := e a (mem_insert_self _ _)
    exact residueCongruent_trans h (frobenius_residueCongruent_add_pow_prime h hp hv ea (abv_sum_le_of_forall_le₂ h s f zero_le_one e')) (residueCongruent_add h (residueCongruent_refl (abv_pow_le_one ea _)) (ih e'))
theorem frobenius_residueCongruent_natCast_pow_prime (n : ℕ) : residueCongruent v ((n : F) ^ p) n := by
  simpa using frobenius_residueCongruent_sum_pow_prime h hp hv (range n) (fun _ => (1 : F)) (by simp)
theorem abv_natCast_eq_one_of_lt_prime {k : ℕ} (k0 : 0 < k) (kp : k < p) : v (k : F) = 1 := by
  refine le_antisymm (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one h) (not_lt.1 fun hk => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime k0.ne' kp hp)
  have e := congrArg (Int.cast : ℤ → F) hab
  push_cast at e
  have := abv_add_lt_of_lt h (abv_mul_lt_one (a := (a : F)) (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one h) hv) (abv_mul_lt_one (a := (b : F)) (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one h) hk)
  rw [e] at this; simp at this

theorem abv_prod_one_add_sub_le_of_newton_sums (x : ℕ → F) (hx : ∀ i, v (x i) ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hs : ∀ k, 0 < k → v (∑ i ∈ range p, x i ^ k) ≤ r) :
    v (∏ i ∈ range p, (1 + x i) - 1 - ∏ i ∈ range p, x i) ≤ r := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  let s : ℕ → F := fun k => ∑ t ∈ powersetCard k (univ : Finset (Fin (n + 1))), ∏ i ∈ t, x i
  have s1 : ∀ k, v (s k) ≤ 1 := fun k => abv_sum_le_of_forall_le₂ h _ _ zero_le_one fun t _ =>
    prod_induction _ (fun a => v a ≤ 1) (fun _ _ => abv_mul_le_one) (by simp) fun i _ => hx i
  have s2 : ∀ k, 0 < k → k < n + 1 → v (s k) ≤ r := by
    intro k k0 kp
    have e := congrArg (MvPolynomial.aeval (R := ℤ) fun i : Fin (n + 1) => x i) (MvPolynomial.mul_esymm_eq_sum (Fin (n + 1)) ℤ k)
    simp only [MvPolynomial.esymm, MvPolynomial.psum, map_mul, map_sum, map_prod, map_pow, map_neg, map_one, map_natCast,
      MvPolynomial.aeval_X] at e
    have e2 := congrArg v e
    rw [map_mul, abv_natCast_eq_one_of_lt_prime h hp hv k0 kp, one_mul, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul] at e2
    refine e2.trans_le (abv_sum_le_of_forall_le₂ h _ _ hr fun a ha => ?_)
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
    rw [map_mul, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul, Fin.sum_univ_eq_sum_range (fun i => x i ^ a.2)]
    have := mul_le_mul (s1 a.1) (hs a.2 (by omega)) (v.nonneg _) zero_le_one
    rwa [one_mul] at this
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + x i), ← Fin.prod_univ_eq_prod_range x, prod_one_add, sum_powerset,
    sum_range_succ, powersetCard_self, sum_singleton, card_univ, Fintype.card_fin, sum_range_succ', powersetCard_zero,
    sum_singleton, prod_empty]
  rw [show ∀ a b : F, a + 1 + b - 1 - b = a from fun a b => by ring]
  exact abv_sum_le_of_forall_le₂ h _ _ hr fun k hk => s2 (k + 1) k.succ_pos (by simpa using hk)

omit hv in
theorem abv_add_mul_pow_sub_lt_one {κ X Y A B C : F} {q : ℝ} (e : residueCongruent v (X ^ p) Y) (hX : v X ≤ 1) (hA : v A < 1) (hB : v B < 1)
    (q1 : q < 1) (hC : v C ≤ q * v κ) (hκ : 1 < v κ → v X = 1) (h1 : v (B + κ ^ p * Y + C) = 1) :
    v ((A + κ * X) ^ p - (B + κ ^ p * Y + C)) < 1 := by
  rcases le_or_gt (v κ) 1 with k1 | k1
  · have c1 : v C < 1 := by
      have := v.nonneg κ
      rcases le_total q 0 with q0 | q0 <;> nlinarith
    have e1 := residueCongruent_pow h (residueCongruent_add_of_abv_lt_one h (abv_mul_le_one k1 hX) hA) p
    have e2 := residueCongruent_mul h (residueCongruent_refl (abv_pow_le_one k1 p)) e
    rw [mul_pow, add_comm] at e1
    have e3 := residueCongruent_add_of_abv_lt_one h (abv_right_le_one_of_residueCongruent h e2) (abv_add_lt_of_lt h hB c1)
    rw [show κ ^ p * Y + (B + C) = B + κ ^ p * Y + C by ring] at e3
    exact (residueCongruent_trans h (residueCongruent_trans h e1 e2) (residueCongruent_symm h e3)).2
  · exfalso
    have y1 := abv_eq_one_of_residueCongruent h (residueCongruent_symm h e) (by rw [map_pow, hκ k1, one_pow])
    have c1 : v C < v κ := by nlinarith
    have := abv_sub_lt_of_lt h (abv_sub_lt_of_lt h (h1.trans_lt k1) c1) (hB.trans k1)
    rw [show B + κ ^ p * Y + C - C - B = κ ^ p * Y by ring, map_mul, y1, mul_one, map_pow] at this
    exact absurd (le_self_pow₀ k1.le hp.ne_zero) (not_le.2 this)

omit hv in
theorem abv_prime_le_abv_primitiveRoot_sub_one_pow {ζ : F} (hζ : IsPrimitiveRoot ζ p) : v (p : F) ≤ v (ζ - 1) ^ (p - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  have z1 : v ζ = 1 := by
    have := congrArg v hζ.pow_eq_one
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) n.succ_ne_zero).1 this
  have a : ∀ k, v (1 - ζ ^ k) ≤ v (ζ - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 1 - ζ ^ (k + 1) = ζ * (1 - ζ ^ k) - (ζ - 1) by ring]
      exact abv_sub_le_of_le h (by rwa [map_mul, z1, one_mul]) le_rfl
  rw [Nat.cast_succ, ← hζ.prod_one_sub_pow_eq_order, map_prod]
  simpa using prod_le_prod₀ (s := range n) (fun k _ => v.nonneg _) fun k _ => a (k + 1)
end
end ProPGrothendieck.CurveTowers.F
