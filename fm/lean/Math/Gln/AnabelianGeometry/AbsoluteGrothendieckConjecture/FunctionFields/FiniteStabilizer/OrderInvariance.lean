import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def vanishesToOrder₂ (V : Place k F) (n : ℤ) (z : F) : Prop := z = 0 ∨ n ≤ ord V z

def hasValueAt₄ (V : Place k F) (z : F) (c : k) : Prop := vanishesToOrder₂ V 1 (z - algebraMap k F c)

theorem vanishesToOrder_add {V : Place k F} {n : ℤ} {a b : F} (ha : vanishesToOrder₂ V n a) (hb : vanishesToOrder₂ V n b) : vanishesToOrder₂ V n (a + b) :=
  ord_add_ge V ha hb

theorem vanishesToOrder_neg {V : Place k F} {n : ℤ} {a : F} (ha : vanishesToOrder₂ V n a) : vanishesToOrder₂ V n (-a) := by
  rcases ha with h | h
  · left; rw [h, neg_zero]
  · right; rwa [ord_neg]

theorem vanishesToOrder_sub {V : Place k F} {n : ℤ} {a b : F} (ha : vanishesToOrder₂ V n a) (hb : vanishesToOrder₂ V n b) : vanishesToOrder₂ V n (a - b) := by
  rw [sub_eq_add_neg]; exact vanishesToOrder_add ha (vanishesToOrder_neg hb)

theorem vanishesToOrder_mul {V : Place k F} {m n : ℤ} {a b : F} (ha : vanishesToOrder₂ V m a) (hb : vanishesToOrder₂ V n b) : vanishesToOrder₂ V (m + n) (a * b) := by
  rcases ha with h | h
  · left; rw [h, zero_mul]
  rcases hb with h' | h'
  · left; rw [h', mul_zero]
  by_cases ha0 : a = 0
  · left; rw [ha0, zero_mul]
  by_cases hb0 : b = 0
  · left; rw [hb0, mul_zero]
  right; rw [ord_mul V ha0 hb0]; omega

theorem vanishesToOrder_mono {V : Place k F} {m n : ℤ} {a : F} (h : vanishesToOrder₂ V n a) (hmn : m ≤ n) : vanishesToOrder₂ V m a := by
  rcases h with h | h
  · left; exact h
  · right; omega

theorem G_zero_iff (V : Place k F) (a : F) : vanishesToOrder₂ V 0 a ↔ a ∈ V.1 := by
  rw [mem_iff_ord]
  constructor
  · rintro (h | h)
    · rw [h, ord_zero]
    · exact h
  · intro h; right; exact h

theorem vanishesToOrder_zero_const (V : Place k F) (c : k) : vanishesToOrder₂ V 0 (algebraMap k F c) := by
  right; rw [ord_const]

theorem exists_hasValueAt (V : Place k F) {z : F} (hz : z ∈ V.1) : ∃ c : k, hasValueAt₄ V z c := by
  obtain ⟨c, hc⟩ := exists_value_thm V hz
  exact ⟨c, (val_lt_one_iff V _).mp hc⟩

theorem hasValueAt_iff_valuation_lt_one (V : Place k F) (z : F) (c : k) : hasValueAt₄ V z c ↔ V.1.valuation (z - algebraMap k F c) < 1 :=
  (val_lt_one_iff V _).symm

theorem eq_zero_of_vanishesToOrder_one_const {V : Place k F} {c : k} (h : vanishesToOrder₂ V 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((algebraMap k F).injective (by rw [h, map_zero]))
  · rw [ord_const] at h; omega

theorem hasValueAt_unique {V : Place k F} {z : F} {c d : k} (hc : hasValueAt₄ V z c) (hd : hasValueAt₄ V z d) : c = d := by
  have h := vanishesToOrder_sub hd hc
  have h2 : z - algebraMap k F d - (z - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (eq_zero_of_vanishesToOrder_one_const h)

theorem hasValueAt_const (V : Place k F) (c : k) : hasValueAt₄ V (algebraMap k F c) c := by
  left; rw [sub_self]

theorem hasValueAt_one (V : Place k F) : hasValueAt₄ V 1 1 := by
  have := hasValueAt_const V (1 : k); rwa [map_one] at this

theorem mem_of_hasValueAt {V : Place k F} {z : F} {c : k} (h : hasValueAt₄ V z c) : z ∈ V.1 := by
  have h1 : z = (z - algebraMap k F c) + algebraMap k F c := by ring
  rw [← G_zero_iff, h1]
  exact vanishesToOrder_add (vanishesToOrder_mono h (by norm_num)) (vanishesToOrder_zero_const V c)

theorem hasValueAt_mul₂ {V : Place k F} {a b : F} {c d : k} (ha : hasValueAt₄ V a c) (hb : hasValueAt₄ V b d) :
    hasValueAt₄ V (a * b) (c * d) := by
  have h1 : a * b - algebraMap k F (c * d) =
      a * (b - algebraMap k F d) + algebraMap k F d * (a - algebraMap k F c) := by
    rw [map_mul]; ring
  unfold hasValueAt₄
  rw [h1]
  have ha0 := (G_zero_iff V a).mpr (mem_of_hasValueAt ha)
  have e1 := vanishesToOrder_mul ha0 hb
  have e2 := vanishesToOrder_mul (vanishesToOrder_zero_const V d) ha
  rw [zero_add] at e1 e2
  exact vanishesToOrder_add e1 e2

theorem hasValueAt_add₂ {V : Place k F} {a b : F} {c d : k} (ha : hasValueAt₄ V a c) (hb : hasValueAt₄ V b d) :
    hasValueAt₄ V (a + b) (c + d) := by
  have h1 : a + b - algebraMap k F (c + d) = (a - algebraMap k F c) + (b - algebraMap k F d) := by
    rw [map_add]; ring
  unfold hasValueAt₄; rw [h1]; exact vanishesToOrder_add ha hb

theorem hasValueAt_pow₂ {V : Place k F} {a : F} {c : k} (ha : hasValueAt₄ V a c) (n : ℕ) : hasValueAt₄ V (a ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using hasValueAt_one V
  | succ n ih => rw [pow_succ, pow_succ]; exact hasValueAt_mul₂ ih ha

theorem hasValueAt_sum {V : Place k F} {ι : Type} (s : Finset ι) (a : ι → F) (c : ι → k)
    (h : ∀ i ∈ s, hasValueAt₄ V (a i) (c i)) : hasValueAt₄ V (∑ i ∈ s, a i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasValueAt_const V (0 : k)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact hasValueAt_add₂ (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ord_eq_zero_of_hasValueAt_ne_zero {V : Place k F} {u : F} {c : k} (h : hasValueAt₄ V u c) (hc : c ≠ 0) : u ≠ 0 ∧ ord V u = 0 := by
  have hm := mem_of_hasValueAt h
  have hne : ¬ vanishesToOrder₂ V 1 u := fun hu => by
    have h2 := vanishesToOrder_sub hu h
    have h3 : u - (u - algebraMap k F c) = algebraMap k F c := by ring
    rw [h3] at h2
    exact hc (eq_zero_of_vanishesToOrder_one_const h2)
  have hu0 : u ≠ 0 := fun h0 => hne (Or.inl h0)
  refine ⟨hu0, ?_⟩
  rw [mem_iff_ord] at hm
  have : ¬ 1 ≤ ord V u := fun h1 => hne (Or.inr h1)
  omega

theorem value_ne_zero_of_ord_eq_zero {V : Place k F} {u : F} {c : k} (h : hasValueAt₄ V u c) (hu0 : u ≠ 0) (hu : ord V u = 0) :
    c ≠ 0 := by
  intro hc
  rw [hc] at h
  unfold hasValueAt₄ at h
  rw [map_zero, sub_zero] at h
  rcases h with h | h
  · exact hu0 h
  · omega

theorem ord_iso {W W' : Place k F} (δ : F ≃+* F) (h : ∀ z : F, z ∈ W.1 ↔ δ z ∈ W'.1) (z : F) :
    ord W' (δ z) = ord W z := by
  obtain ⟨u, hu0, hu1⟩ := exists_ord_eq W 1
  have key : ∀ z : F, z ≠ 0 → ord W' (δ z) = ord W z * ord W' (δ u) := by
    intro z hz
    set n := ord W z
    have hun : u ^ n ≠ 0 := zpow_ne_zero _ hu0
    set r := z / u ^ n with hr
    have hr0 : r ≠ 0 := div_ne_zero hz hun
    have hor : ord W r = 0 := by rw [hr, ord_div W hz hun, ord_zpow, hu1]; ring
    have h1 : δ r ∈ W'.1 := (h r).mp (by rw [mem_iff_ord, hor])
    have h2 : δ r⁻¹ ∈ W'.1 := (h r⁻¹).mp (by rw [mem_iff_ord, ord_inv, hor]; norm_num)
    rw [mem_iff_ord] at h1 h2
    rw [map_inv₀, ord_inv] at h2
    have h3 : ord W' (δ r) = 0 := by omega
    have hz' : z = r * u ^ n := by rw [hr, div_mul_cancel₀ _ hun]
    have hr0' : δ r ≠ 0 := (map_ne_zero δ).mpr hr0
    have hun' : δ (u ^ n) ≠ 0 := (map_ne_zero δ).mpr hun
    rw [hz', map_mul, ord_mul W' hr0' hun', h3, map_zpow₀, ord_zpow]
    ring
  obtain ⟨w', hw0, hw1⟩ := exists_ord_eq W' 1
  have hw := key (δ.symm w') (by simpa using hw0)
  rw [RingEquiv.apply_symm_apply, hw1] at hw
  have hu' : 0 ≤ ord W' (δ u) := by rw [← mem_iff_ord, ← h, mem_iff_ord, hu1]; norm_num
  have hdu : ord W' (δ u) = 1 := by
    exact Int.eq_one_of_mul_eq_one_left hu' hw.symm
  by_cases hz : z = 0
  · rw [hz, map_zero, ord_zero, ord_zero]
  rw [key z hz, hdu, mul_one]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
