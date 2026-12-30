import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
open scoped IntermediateField
open Filter Polynomial

theorem mem_of_eq {F : Type} [Field F] (W : ValuationSubring F) (x : F) (n : ℕ) (c : ℕ → F)
    (hc : ∀ i ∈ Finset.range n, c i ∈ W) (h : x ^ n + ∑ i ∈ Finset.range n, c i * x ^ i = 0) : x ∈ W := by
  rcases W.mem_or_inv_mem x with hx | hx
  · exact hx
  by_cases h0 : x = 0
  · exact h0 ▸ W.zero_mem
  cases n with
  | zero => simp at h
  | succ n =>
    have : x = -∑ i ∈ Finset.range (n + 1), c i * x⁻¹ ^ (n - i) := by
      apply mul_right_cancel₀ (pow_ne_zero n h0)
      rw [neg_mul, Finset.sum_mul, ← pow_succ', eq_neg_of_add_eq_zero_left h]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
      field_simp
    rw [this]
    exact neg_mem (sum_mem fun i hi => mul_mem (hc i hi) (pow_mem hx _))

theorem eq_of_integral {F B : Type} [Field F] [CommRing B] [Algebra B F] {x : F} (h : IsIntegral B x) :
    ∃ (n : ℕ) (c : ℕ → B), x ^ n + ∑ i ∈ Finset.range n, algebraMap B F (c i) * x ^ i = 0 := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p.natDegree, p.coeff, ?_⟩
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, add_comm] at h
  exact h

theorem adjoin_mem {k F : Type} [Field k] [Field F] [Algebra k F] {w : ValuationSubring F}
    (hw : ∀ a, algebraMap k F a ∈ w) {s x : F} (hs : s ∈ w) (hx : x ∈ Algebra.adjoin k {s}) : x ∈ w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ hs
  | algebraMap a => exact hw a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem integral_of_places {k F : Type} [Field k] [Field F] [Algebra k F] {s x : F}
    (h : ∀ w : Place k F, s ∈ w.1 → x ∈ w.1) : IsIntegral (Algebra.adjoin k {s}) x := by
  have h1 : x ∈ (integralClosure (Subring.closure ((Algebra.adjoin k {s}).toSubring : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    by_cases h0 : V = ⊤
    · subst h0; trivial
    · exact h ⟨V, h0, fun a => hV (Subalgebra.algebraMap_mem _ a)⟩ (hV (Algebra.subset_adjoin rfl))
  rw [Subring.closure_eq] at h1
  exact h1

universe u
variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] {I : Type u} (𝓕 : Filter I)
  (κ : I → Type) {E : I → Type} [∀ i, Field (κ i)] [∀ i, Field (E i)] [∀ i, Algebra (κ i) (E i)] (φ : ∀ i, F → E i)

structure Approx : Prop where
  add (x y : F) : ∀ᶠ i in 𝓕, φ i (x + y) = φ i x + φ i y
  mul (x y : F) : ∀ᶠ i in 𝓕, φ i (x * y) = φ i x * φ i y
  one : ∀ᶠ i in 𝓕, φ i 1 = 1
  const (a : k) : ∀ᶠ i in 𝓕, ∃ b, algebraMap (κ i) (E i) b = φ i (algebraMap k F a)

namespace Approx
variable {k 𝓕 κ φ} (h : Approx k 𝓕 κ φ)
include h

theorem mono {𝓖 : Filter I} (hle : 𝓖 ≤ 𝓕) : Approx k 𝓖 κ φ :=
  ⟨fun x y => hle (h.add x y), fun x y => hle (h.mul x y), hle h.one, fun a => hle (h.const a)⟩

theorem zero : ∀ᶠ i in 𝓕, φ i 0 = 0 := by
  filter_upwards [h.add 0 0] with i hi
  simpa using hi

theorem mul_inv {x : F} (hx : x ≠ 0) : ∀ᶠ i in 𝓕, φ i x * φ i x⁻¹ = 1 := by
  filter_upwards [h.mul x x⁻¹, h.one] with i h1 h2
  rw [← h1, mul_inv_cancel₀ hx, h2]

theorem ne {x : F} (hx : x ≠ 0) : ∀ᶠ i in 𝓕, φ i x ≠ 0 := by
  filter_upwards [h.mul_inv hx] with i h1
  exact left_ne_zero_of_mul_eq_one h1

theorem inv (x : F) : ∀ᶠ i in 𝓕, φ i x⁻¹ = (φ i x)⁻¹ := by
  by_cases hx : x = 0
  · filter_upwards [h.zero] with i h1
    simp [hx, h1]
  · filter_upwards [h.mul_inv hx] with i h1
    exact eq_inv_of_mul_eq_one_right h1

theorem pow (x : F) (n : ℕ) : ∀ᶠ i in 𝓕, φ i (x ^ n) = φ i x ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    filter_upwards [ih, h.mul (x ^ n) x] with i h1 h2
    rw [pow_succ, h2, h1, pow_succ]

theorem sum (f : ℕ → F) (n : ℕ) : ∀ᶠ i in 𝓕, φ i (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, φ i (f j) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih =>
    filter_upwards [ih, h.add (∑ j ∈ Finset.range n, f j) (f n)] with i h1 h2
    rw [Finset.sum_range_succ, h2, h1, Finset.sum_range_succ]

theorem adjoin {s x : F} (hx : x ∈ Algebra.adjoin k {s}) : ∀ᶠ i in 𝓕, φ i x ∈ Algebra.adjoin (κ i) {φ i s} := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact .of_forall fun i => hx ▸ Algebra.subset_adjoin rfl
  | algebraMap a =>
    filter_upwards [h.const a] with i ⟨b, hb⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy, h.add x y] with i h1 h2 h3
    exact h3 ▸ add_mem h1 h2
  | mul x y _ _ hx hy =>
    filter_upwards [hx, hy, h.mul x y] with i h1 h2 h3
    exact h3 ▸ mul_mem h1 h2

theorem integral {s x : F} (hx : IsIntegral (Algebra.adjoin k {s}) x) :
    ∀ᶠ i in 𝓕, ∀ w : Place (κ i) (E i), φ i s ∈ w.1 → φ i x ∈ w.1 := by
  obtain ⟨n, c, hc⟩ := eq_of_integral hx
  have h1 : ∀ᶠ i in 𝓕, ∀ j ∈ Finset.range n, φ i (c j) ∈ Algebra.adjoin (κ i) {φ i s} ∧
      φ i (c j * x ^ j) = φ i (c j) * φ i x ^ j := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [h.adjoin (c j).2, h.mul (c j) (x ^ j), h.pow x j] with i h1 h2 h3
    exact ⟨h1, by rw [h2, h3]⟩
  filter_upwards [h1, h.zero, h.pow x n, h.sum (fun j => c j * x ^ j) n,
    h.add (x ^ n) (∑ j ∈ Finset.range n, c j * x ^ j)] with i h1 h2 h3 h4 h5 w hw
  refine mem_of_eq w.1 _ n (fun j => φ i (c j)) (fun j hj => adjoin_mem w.2.mem hw (h1 j hj).1) ?_
  rw [← h3, ← Finset.sum_congr rfl fun j hj => (h1 j hj).2, ← h4, ← h5, ← h2]
  exact congrArg _ hc

theorem places {s x : F} (hx : ∀ w : Place k F, s ∈ w.1 → x ∈ w.1) :
    ∀ᶠ i in 𝓕, ∀ w : Place (κ i) (E i), φ i s ∈ w.1 → φ i x ∈ w.1 :=
  h.integral (integral_of_places hx)

theorem deriv_zero [CharZero k] {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (E i) (M i)] (e : ∀ i, F → M i)
    (t : F) [Algebra.IsAlgebraic k⟮t⟯ F]
    (hadd : ∀ x y, ∀ᶠ i in 𝓕, e i (x + y) = e i x + e i y)
    (hmul : ∀ x y, ∀ᶠ i in 𝓕, e i (x * y) = φ i x • e i y + φ i y • e i x)
    (hk : ∀ a, ∀ᶠ i in 𝓕, e i (algebraMap k F a) = 0) (ht : ∀ᶠ i in 𝓕, e i t = 0) (b : F) : ∀ᶠ i in 𝓕, e i b = 0 := by
  have h1 : ∀ x ∈ k⟮t⟯, ∀ᶠ i in 𝓕, e i x = 0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hx ▸ ht
    | algebraMap a => exact hk a
    | add x y _ _ hx hy =>
      filter_upwards [hx, hy, hadd x y] with i h1 h2 h3
      rw [h3, h1, h2, add_zero]
    | mul x y _ _ hx hy =>
      filter_upwards [hx, hy, hmul x y] with i h1 h2 h3
      rw [h3, h1, h2, smul_zero, smul_zero, add_zero]
    | inv x _ hx =>
      by_cases h0 : x = 0
      · simpa [h0] using hx
      filter_upwards [hx, hmul x x⁻¹, hk 1, h.ne h0] with i h1 h2 h3 h4
      rw [map_one] at h3
      rw [mul_inv_cancel₀ h0, h3, h1, smul_zero, add_zero] at h2
      exact (smul_eq_zero.mp h2.symm).resolve_left h4
  have h2 : ∀ p : k⟮t⟯[X], ∀ᶠ i in 𝓕, e i (aeval b p) = φ i (aeval b (derivative p)) • e i b := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      filter_upwards [h1 a a.2, h.zero] with i h1 h2
      simp only [aeval_C, derivative_C, map_zero, h2, zero_smul]
      exact h1
    | add p q hp hq =>
      filter_upwards [hp, hq, hadd (aeval b p) (aeval b q), h.add (aeval b (derivative p)) (aeval b (derivative q))]
        with i h1 h2 h3 h4
      simp only [map_add]
      rw [h3, h4, h1, h2, add_smul]
    | monomial n a hp =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = p at hp
      filter_upwards [hp, hmul (aeval b p) b, h.add (aeval b (derivative p) * b) (aeval b p),
        h.mul (aeval b (derivative p)) b] with i h1 h2 h3 h4
      simp only [derivative_mul, map_add, map_mul, aeval_X, derivative_X, mul_one]
      rw [h2, h3, h4, h1, add_smul, smul_smul, add_comm, mul_comm]
  haveI : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have hs : (minpoly k⟮t⟯ b).Separable := Algebra.IsSeparable.isSeparable k⟮t⟯ b
  filter_upwards [h2 (minpoly k⟮t⟯ b), hk 0, h.ne (hs.aeval_derivative_ne_zero (minpoly.aeval _ b))] with i h1 h2 h3
  rw [map_zero] at h2
  rw [minpoly.aeval, h2] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_left h3

end Approx
end SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
