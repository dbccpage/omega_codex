import Gln.ForMathlib.Elimination.DegreeHeightBounds

open Set Polynomial

namespace Size

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : K →*₀ Γ} {g m n : ℕ}
  {a a' b b' c : K}

variable (v g) in
abbrev boundedElements : Set K := smallPolyValues g {x | v x ≤ 1}

variable (v g a b) in
def IsBoundedMultiple : Prop := ∃ u ∈ boundedElements v g, a = u * b

namespace IsBoundedMultiple

theorem of_le (le : v a ≤ v b) : IsBoundedMultiple v 1 a b :=
  ⟨a / b, mem_smallPolyValues_self le_rfl (by simpa using div_le_one_of_le₀ le zero_le),
    (div_mul_cancel_of_imp fun zero ↦ by simpa [zero] using le).symm⟩

variable (h : IsBoundedMultiple v m a b)
include h

theorem mono (le : m ≤ n) : IsBoundedMultiple v n a b :=
  h.imp fun _ ↦ .imp_left (smallPolyValues_mono le le_rfl ·)

theorem ne_zero (ne : a ≠ 0) : b ≠ 0 :=
  have ⟨_, _, eq⟩ := h
  right_ne_zero_of_mul (eq.symm.trans_ne ne)

theorem trans (h' : IsBoundedMultiple v n b c) : IsBoundedMultiple v (m + n) a c := by
  obtain ⟨⟨u, hu, rfl⟩, u', hu', rfl⟩ := And.intro h h'
  exact ⟨_, mul_mem_smallPolyValues_add hu hu', (mul_assoc ..).symm⟩

theorem div (h' : IsBoundedMultiple v n b' a') (ne : b' ≠ 0) :
    IsBoundedMultiple v (m + n) (a / a') (b / b') := by
  obtain ⟨⟨u, hu, rfl⟩, u', hu', rfl⟩ := And.intro h h'
  exact ⟨_, mul_mem_smallPolyValues_add hu hu', by grind⟩

end IsBoundedMultiple

variable (v)

theorem isBoundedMultiple_sub_or (a b : K) :
    IsBoundedMultiple v 2 (a - b) a ∨ IsBoundedMultiple v 2 (a - b) b := by
  obtain le | le := le_total (v b) (v a) <;> obtain ⟨u, hu, rfl⟩ := IsBoundedMultiple.of_le le
  · exact .inl ⟨_, sub_mem_smallPolyValues_succ one_mem_smallPolyValues hu, by ring⟩
  · exact .inr ⟨_, sub_mem_smallPolyValues_succ hu one_mem_smallPolyValues, by ring⟩

theorem exists_isBoundedMultiple_sum {I : Finset ι} (nonempty : I.Nonempty) (few : I.card ≤ 2 ^ g)
    (x : ι → K) : ∃ i ∈ I, IsBoundedMultiple v (g + 1) (∑ j ∈ I, x j) (x i) := by
  obtain ⟨i, hi, largest⟩ := I.exists_max_image (v <| x ·) nonempty
  choose! u hu eq using fun j hj ↦ IsBoundedMultiple.of_le (largest j hj)
  exact ⟨i, hi, _, sum_mem_smallPolyValues_add few hu, by rw [I.sum_mul, I.sum_congr rfl eq]⟩

section Taylor

variable {A : Type*} [CommRing A] (φ : A →+* K) {S : Set A} {α d : A} {P : A[X]}
  (small : P ∈ smallPolyValues g (insert X (C '' S)))
include small

theorem exists_isBoundedMultiple_eval_taylor : ∃ k ≤ g,
    IsBoundedMultiple v (g + 1) (φ (P.eval (d + α))) (φ ((taylor α P).coeff k * d ^ k)) := by
  have degree : (taylor α P).natDegree < g + 1 := by
    simpa [Nat.lt_succ_iff] using natDegree_le_of_mem_smallPolyValues small
  simpa only [← taylor_eval, eval_eq_sum_range' degree, map_sum, Finset.mem_range_succ_iff] using
    exists_isBoundedMultiple_sum v Finset.nonempty_range_add_one
      (by simpa using Nat.lt_two_pow_self) fun k : ℕ ↦ φ ((taylor α P).coeff k * d ^ k)

variable [IsAlgClosed K] {v}

theorem isBoundedMultiple_taylor_eval
    (far : ∀ y ∈ smallRoots g (φ '' S), IsBoundedMultiple v n (φ d) (φ d + φ α - y)) (k : ℕ) :
    IsBoundedMultiple v (g * (n + 2)) (φ ((taylor α P).coeff k * d ^ k)) (φ (P.eval (d + α))) := by
  classical
  replace small := (image_polynomialMap_smallPolyValues φ).le ⟨P, small, rfl⟩
  choose u hu eq using fun y : (P.map φ).roots ↦ far y ⟨_, small, mem_roots'.1 Multiset.coe_mem⟩
  let Q := ∏ y, (1 - C (u y) * (1 - X))
  have factor (y) : C (φ d) * X + C (φ α) - C y.1 =
      (1 - C (u y) * (1 - X)) * (C (φ d) + C (φ α) - C y.1) := by
    have : C (φ d) = C (u y) * (C (φ d) + C (φ α) - C y.1) := by simpa using congrArg C (eq y)
    linear_combination (X - 1) * this
  have expansion :
      ((taylor α P).map φ).comp (C (φ d) * X) = Q * C ((P.map φ).eval (φ (d + α))) := by
    rw [map_taylor, (IsAlgClosed.splits (P.map φ)).eq_prod_roots, ← Multiset.map_univ,
      Finset.prod_map_val]
    simp [Q, taylor_apply, prod_comp, factor, eval_prod, Finset.prod_mul_distrib, mul_left_comm]
  have bounded : Q ∈ smallPolyValues (g * (n + 2)) (insert X (C '' {x | v x ≤ 1})) := by
    refine smallPolyValues_mono ?_ le_rfl <| prod_mem_smallPolyValues_mul fun y _ ↦
      sub_mem_smallPolyValues_succ one_mem_smallPolyValues <| mul_mem_smallPolyValues_add
        (polynomial_C_mem_smallPolyValues (hu y)) (one_sub_mem_smallPolyValues_one (mem_insert ..))
    grw [Finset.card_univ, Multiset.card_coe, card_roots',
      natDegree_le_of_mem_smallPolyValues small]
  exact ⟨_, polynomial_coeff_mem_smallPolyValues bounded k,
    by simpa [-map_taylor, -map_add] using congr(($expansion).coeff k)⟩

end Taylor

theorem exists_forall_isBoundedMultiple_add_sub [IsAlgClosed K] {Y : Set K} (finite : Y.Finite)
    (α ρ : K) : ∃ ζ ∈ smallRoots (Y.ncard + 3) ∅, v ζ = 1 ∧
      ∀ y ∈ Y, IsBoundedMultiple v (Y.ncard + 6) (ρ * ζ) (ρ * ζ + α - y) := by
  obtain ⟨m, hm, unit⟩ : ∃ m ∈ Icc Y.ncard (Y.ncard + 1), IsBoundedMultiple v 2 1 (m + 1) := by
    obtain unit | unit := isBoundedMultiple_sub_or v (Y.ncard + 1 + 1) (Y.ncard + 1)
    · exact ⟨Y.ncard + 1, by simpa using unit⟩
    · exact ⟨Y.ncard, by simpa using unit⟩
  have : NeZero ((m + 1 : ℕ) : K) := ⟨by simpa using unit.ne_zero⟩
  obtain ⟨ζ, primitive⟩ : ∃ ζ : K, IsPrimitiveRoot ζ (m + 1) := HasEnoughRootsOfUnity.prim
  have size : v ζ = 1 := by simpa using congr(v $primitive.pow_eq_one)
  have equation : X ^ (m + 1) - 1 ∈ smallPolyValues (Y.ncard + 3) (insert X (C '' (∅ : Set K))) :=
    smallPolyValues_mono (by grind) le_rfl <| sub_mem_smallPolyValues_succ
      (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl (mem_insert ..)) _)
      one_mem_smallPolyValues
  have root (k : ℕ) : ζ ^ k ∈ smallRoots (Y.ncard + 3) (∅ : Set K) :=
    ⟨_, equation, X_pow_sub_C_ne_zero m.succ_pos 1,
      by simp [pow_right_comm ζ k, primitive.pow_eq_one]⟩
  by_contra! all_fail
  have fails (k : ℕ) : ∃ y ∈ Y,
      ¬ IsBoundedMultiple v (Y.ncard + 6) (ρ * ζ ^ k) (ρ * ζ ^ k + α - y) :=
    all_fail (ζ ^ k) (root k) (by simp [size])
  choose y mem near using fails
  obtain ⟨j, hj, l, hl, ne, same⟩ : ∃ j ∈ Iic m, ∃ l ∈ Iic m, j ≠ l ∧ y j = y l :=
    exists_ne_map_eq_of_ncard_lt_of_maps_to (by simpa [Nat.lt_succ_iff] using hm.1)
      (fun k _ ↦ mem k) finite
  wlog lt : j < l generalizing j l
  · exact this l hl j hj ne.symm same.symm (by omega)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have others : ∏ k ∈ (Finset.range m).erase i, (1 - ζ ^ (k + 1)) ∈ boundedElements v m :=
    smallPolyValues_mono (by grind) le_rfl <|
      prod_mem_smallPolyValues_mul fun k _ ↦ one_sub_mem_smallPolyValues_one (by simp [size])
  have factor : IsBoundedMultiple v m (m + 1) (1 - ζ ^ (i + 1)) := ⟨_, others,
    by rw [← primitive.prod_one_sub_pow_eq_order, Finset.prod_erase_mul _ _ (by grind)]⟩
  obtain ⟨u, hu, inverse : 1 = u * (1 - ζ ^ (i + 1))⟩ := unit.trans factor
  let distance (k : ℕ) := ρ * ζ ^ k + α - y k
  have apart : IsBoundedMultiple v (2 + m) (ρ * ζ ^ j) (distance j - distance (j + i + 1)) :=
    ⟨u, hu, by linear_combination ρ * ζ ^ j * inverse + u * same⟩
  have turn : IsBoundedMultiple v 1 (ρ * ζ ^ (j + i + 1)) (ρ * ζ ^ j) := .of_le (by simp [size])
  obtain far | far := isBoundedMultiple_sub_or v (distance j) (distance (j + i + 1))
  · have bounded : IsBoundedMultiple v (2 + m + 2) (ρ * ζ ^ j) (distance j) := apart.trans far
    exact near j (bounded.mono (by grind))
  · have bounded : IsBoundedMultiple v (1 + (2 + m + 2)) (ρ * ζ ^ (j + i + 1))
        (distance (j + i + 1)) := turn.trans (apart.trans far)
    exact near (j + i + 1) (bounded.mono (by grind))

end Size
