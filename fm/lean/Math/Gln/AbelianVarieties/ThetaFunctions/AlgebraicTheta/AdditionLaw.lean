import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs

namespace ThetaAlgebraization

open Matrix MvPolynomial AnalyticThetaSeries.K
namespace WLaw

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RationalVectorPair n → k}

def sL (n : Type) [Fintype n] : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ sy
  (fun a b c => by simp only [sy, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by simp only [sy, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [sy, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by simp only [sy, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sy_eq_sL (a b : RationalVectorPair n) : sy a b = sL n a b := rfl

omit [DecidableEq n] in
theorem sL_swap (a b : RationalVectorPair n) : sL n a b = -sL n b a := by
  simp only [← sy_eq_sL, sy, dotProduct_comm a.1, dotProduct_comm a.2]; ring

def intPairToRational (z : (n → ℤ) × (n → ℤ)) : RationalVectorPair n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_integralVectors2_iff_exists_iz {l : RationalVectorPair n} : l ∈ IntegralVectors₂ n ↔ ∃ z, l = intPairToRational z := by
  simp only [IntegralVectors₂, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem smul_pq_eq_iz {m : ℕ} (hm : m ≠ 0) (b : ThetaIndex n m) :
    m • pq b = intPairToRational (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [pq, intPairToRational] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem smul_pq_mem_integralVectors2 {m : ℕ} (hm : m ≠ 0) (b : ThetaIndex n m) : m • pq b ∈ IntegralVectors₂ n :=
  mem_integralVectors2_iff_exists_iz.2 ⟨_, smul_pq_eq_iz hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem sq_mem {a : RationalVectorPair n} (h : r • a ∈ IntegralVectors₂ n) : r ^ 2 • a ∈ IntegralVectors₂ n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem exists_sub_pq_mem_and_eq_emod {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : RationalVectorPair n} (h : m • β = intPairToRational z) :
    ∃ b : ThetaIndex n m, β - pq b ∈ IntegralVectors₂ n ∧ ∀ i, ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), mem_integralVectors2_iff_exists_iz.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [intPairToRational] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [intPairToRational] using congrFun (congrArg Prod.snd h) i)

def T (e : ℚ → k) (θ : RationalVectorPair n → k) (A β : RationalVectorPair n) : k := e (sy β A) * θ (A + β)

variable (h : ThetaRelations₂ r e θ)
include h

theorem e_zero : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem e_ne (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, e_zero h]))

theorem e_sum {J : Type} (s : Finset J) (f : J → ℚ) : ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem e_two (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [e_zero h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by push_cast; ring] at this
    rw [← this, ih]

theorem T_neg (A β : RationalVectorPair n) : T e θ (-A) (-β) = T e θ A β := by
  rw [T, T, ← neg_add, h.even, sy_eq_sL, sy_eq_sL]
  simp

theorem T_zero (β : RationalVectorPair n) : T e θ 0 β = θ β := by
  rw [T, sy_eq_sL, map_zero, e_zero h, zero_add, one_mul]

theorem T_per {β β' : RationalVectorPair n} (hl : β - β' ∈ IntegralVectors₂ n) :
    ∃ u, u ≠ 0 ∧ ∀ A, T e θ A β = u * T e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + sy β' l), e_ne h _, fun A => ?_⟩
  rw [T, T, ← add_assoc, h.per _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [sy_eq_sL, map_add, LinearMap.add_apply, sL_swap l A]
  congr 2
  ring

theorem riemann_theta_relation₂ (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J] (hJ : Fintype.card J = 2 * r)
    (β : J → RationalVectorPair n) (h₁ : ∀ j, r ^ 2 • β j ∈ IntegralVectors₂ n) (h₂ : r • ∑ j, β j ∈ IntegralVectors₂ n) :
    ∃ (κ : ThetaIndex n r → k) (ι : ThetaIndex n r → J → ThetaIndex n (r ^ 2)), ∀ (A : J → RationalVectorPair n) (B : RationalVectorPair n),
      ∑ j, A j = r • B → ∏ j, T e θ (A j) (β j) = ∑ b, κ b * ∏ j, T e θ (A j - B) (pq (ι b j)) := by
  have r0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.riemannTheta₂
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ r0]⟩
  have : ∀ (b : ThetaIndex n r) j, ∃ i : ThetaIndex n (r ^ 2), ∃ u, ∀ A,
      T e θ A (β j - δ + pq b) = u * T e θ A (pq i) := fun b j => by
    obtain ⟨z, hz⟩ := mem_integralVectors2_iff_exists_iz.1 (show r ^ 2 • (β j - δ + pq b) ∈ IntegralVectors₂ n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by rwa [sq, mul_smul, ← hδ])) (sq_mem (smul_pq_mem_integralVectors2 hr b)))
    obtain ⟨i, h1, -⟩ := exists_sub_pq_mem_and_eq_emod (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := T_per h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - sy (pq b) (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq hJ).symm
  have s1 : ∀ (A : J → RationalVectorPair n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hJ]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j => θ (A j - B + (β j - δ) + pq (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ r0]
    abel
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib, e_sum h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e3 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [T, Finset.prod_mul_distrib, e_sum h, ← add_assoc] at e3
  simp only [← add_assoc, add_sub_assoc'] at e3 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← e3]
  have e4 : ∑ j, sy (β j) (A j) + (c b + sy (pq b) (-(r • (B + δ)))) =
      c b - sy (pq b) (r • δ) + ∑ j, sy (β j - δ + pq b) (A j - B) := by
    simp only [sy_eq_sL, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hJ]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, e4, h.add]
  ring

end WLaw

open WLaw
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RationalVectorPair (Fin 2) → k}
end ThetaAlgebraization
