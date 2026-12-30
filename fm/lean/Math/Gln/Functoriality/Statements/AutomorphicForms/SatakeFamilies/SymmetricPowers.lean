import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SymPowerRangeIdentities

theorem rangeShift (n : ℕ) : Multiset.range (n + 1) = 0 ::ₘ (Multiset.range n).map Nat.succ := by
  simp only [Multiset.range, Multiset.map_coe, Multiset.cons_coe]
  rw [List.range_succ_eq_map]

theorem reflect (f : ℕ → ℂ) (k : ℕ) :
    (Multiset.range (k + 1)).map (fun j => f (k - j)) = (Multiset.range (k + 1)).map f := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [rangeShift (k + 1), Multiset.map_cons, Multiset.map_map]
    have e : (Multiset.range (k + 1)).map ((fun j => f (k + 1 - j)) ∘ Nat.succ) =
        (Multiset.range (k + 1)).map (fun j => f (k - j)) := by
      apply Multiset.map_congr rfl
      intro j _
      simp
    rw [e, ih, Multiset.range_succ (k + 1), Multiset.map_cons]
    simp

def symPowerPair (x y : ℂ) (k : ℕ) : Multiset ℂ := (Multiset.range (k + 1)).map fun j => x ^ (k - j) * y ^ j

theorem symPowerPair_symm (x y : ℂ) (k : ℕ) : symPowerPair x y k = symPowerPair y x k := by
  unfold symPowerPair
  rw [← reflect (fun j => x ^ (k - j) * y ^ j) k]
  apply Multiset.map_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Multiset.mem_range.mp hj)
  rw [Nat.sub_sub_self hj', mul_comm]

theorem symPowerPair_succ (x y : ℂ) (k : ℕ) : symPowerPair x y (k + 1) =
    y ^ (k + 1) ::ₘ (Multiset.range (k + 1)).map fun j => x ^ (k + 1 - j) * y ^ j := by
  unfold symPowerPair
  rw [Multiset.range_succ (k + 1), Multiset.map_cons]
  simp

theorem symPowerPair_clebschGordan (x y : ℂ) (k : ℕ) : pairs (· * ·) {x, y} (symPowerPair x y (k + 1)) =
    symPowerPair x y (k + 2) + (symPowerPair x y k).map (x * y * ·) := by
  have e1 : (symPowerPair x y (k + 1)).map (x * ·) = (Multiset.range (k + 2)).map fun j => x ^ (k + 2 - j) * y ^ j := by
    unfold symPowerPair
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro j hj
    have hj' : j ≤ k + 1 := Nat.lt_succ_iff.mp (Multiset.mem_range.mp hj)
    have : k + 2 - j = k + 1 - j + 1 := by omega
    simp only [Function.comp, this, pow_succ]
    ring
  have e2 : (symPowerPair x y (k + 1)).map (y * ·) = y ^ (k + 2) ::ₘ (symPowerPair x y k).map (x * y * ·) := by
    rw [symPowerPair_succ, Multiset.map_cons]
    congr 1
    · ring
    · unfold symPowerPair
      rw [Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro j hj
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Multiset.mem_range.mp hj)
      have : k + 1 - j = k - j + 1 := by omega
      simp only [Function.comp, this, pow_succ]
      ring
  have e3 : pairs (· * ·) {x, y} (symPowerPair x y (k + 1)) = (symPowerPair x y (k + 1)).map (x * ·) + (symPowerPair x y (k + 1)).map (y * ·) := by
    simp [pairs, Multiset.insert_eq_cons]
  rw [e3, e1, e2, symPowerPair_succ x y (k + 1), Multiset.add_cons, Multiset.cons_add]

theorem symPowerPair_add_two (x y : ℂ) (k : ℕ) : symPowerPair x y (k + 2) =
    x ^ (k + 2) ::ₘ y ^ (k + 2) ::ₘ (symPowerPair x y k).map (x * y * ·) := by
  rw [symPowerPair_succ, rangeShift (k + 1), Multiset.map_cons, Multiset.map_map, Multiset.cons_swap]
  have e : (Multiset.range (k + 1)).map ((fun j => x ^ (k + 1 + 1 - j) * y ^ j) ∘ Nat.succ) = (symPowerPair x y k).map (x * y * ·) := by
    unfold symPowerPair
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Multiset.mem_range.mp hj)
    have : k + 1 + 1 - (j + 1) = k - j + 1 := by omega
    simp only [Function.comp, Nat.succ_eq_add_one, this, pow_succ]
    ring
  rw [e]
  simp

theorem adj1 {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ({x / y, 1, y / x} : Multiset ℂ) = (symPowerPair x y 2).map ((x * y)⁻¹ * ·) := by
  have h0 : symPowerPair x y 0 = {1} := by simp [symPowerPair]
  have e := symPowerPair_add_two x y 0
  rw [h0] at e
  simp only [Nat.zero_add] at e
  rw [e]
  have e1 : (x * y)⁻¹ * x ^ 2 = x / y := by field_simp
  have e2 : (x * y)⁻¹ * y ^ 2 = y / x := by field_simp
  have e3 : (x * y)⁻¹ * (x * y * 1) = 1 := by field_simp
  simp only [Multiset.map_cons, Multiset.map_singleton, e1, e2, e3]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

theorem adj2 {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (({x, y} : Multiset ℂ).map (·⁻¹)).map (x * y * ·) = {x, y} := by
  have e1 : x * y * x⁻¹ = y := by field_simp
  have e2 : x * y * y⁻¹ = x := by field_simp
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, e1, e2]
  simp only [← Multiset.singleton_add]
  abel

theorem symPowerPair_two_mul_of_pow_eq {x y : ℂ} (n : ℕ) (h : x ^ (n + 1) = y ^ (n + 1)) :
    symPowerPair x y (2 * (n + 1)) = {(x * y) ^ (n + 1)} + ({(x * y) ^ (n + 1)} + (symPowerPair x y (2 * (n + 1) - 2)).map (x * y * ·)) := by
  have e : 2 * (n + 1) = 2 * n + 2 := by ring
  have e1 : x ^ (2 * n + 2) = (x * y) ^ (n + 1) := by
    rw [mul_pow, ← h, ← pow_add]
    congr 1
    ring
  have e2 : y ^ (2 * n + 2) = (x * y) ^ (n + 1) := by
    rw [mul_pow, h, ← pow_add]
    congr 1
    ring
  rw [e, Nat.add_sub_cancel, symPowerPair_add_two, e1, e2]
  simp only [Multiset.singleton_add]

theorem hom_two {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (pairs (· / ·) {x, y} {x, y}).erase 1 = {x / y, 1, y / x} := by
  have e : pairs (· / ·) {x, y} {x, y} = 1 ::ₘ {x / y, 1, y / x} := by
    simp [pairs, Multiset.insert_eq_cons, hx, hy, div_self]
    simp only [← Multiset.singleton_add]
    abel
  rw [e, Multiset.erase_cons_head]

end TransferCuspidality.SymPowerRangeIdentities
namespace TransferCuspidality
open SymPowerRangeIdentities

theorem loc3 : All RankTwoSatakeIdentities := fun F _ _ =>
  { s0 := fun α β => by
      funext v
      simp [sym, triv]
    s1 := fun α β => by
      funext v
      simp only [sym, TransferCuspidality.two, Multiset.range_succ, Multiset.range_zero]
      simp [Multiset.insert_eq_cons]
      simp only [← Multiset.singleton_add]
      abel
    cg := fun α β k => by
      funext v
      exact symPowerPair_clebschGordan (α v) (β v) k
    rank := fun α β k => Eventually.of_forall fun v => by simp [sym]
    adj := fun α β h => by
      have hn : ∀ v, 0 ∉ TransferCuspidality.two α β v → α v ≠ 0 ∧ β v ≠ 0 := fun v hv =>
        ⟨fun e => hv (by simp [TransferCuspidality.two, e]), fun e => hv (by simp [TransferCuspidality.two, e])⟩
      refine ⟨h.mono fun v hv => ?_, h.mono fun v hv => ?_, h.mono fun v hv => ?_⟩
      · obtain ⟨hx, hy⟩ := hn v hv
        exact (hom_two hx hy).trans (adj1 hx hy)
      · obtain ⟨hx, hy⟩ := hn v hv
        exact adj2 hx hy
      · obtain ⟨hx, hy⟩ := hn v hv
        exact hom_two hx hy
    bdd := fun α β N hN h => by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      exact h.mono fun v hv => symPowerPair_two_mul_of_pow_eq n hv
    two := fun a hR => by
      have hc : ∀ v, ∃ x y : ℂ, (a v).card = 2 → a v = {x, y} := by
        intro v
        by_cases h : (a v).card = 2
        · obtain ⟨x, y, e⟩ := Multiset.card_eq_two.mp h
          exact ⟨x, y, fun _ => e⟩
        · exact ⟨0, 0, fun h' => absurd h' h⟩
      choose α β h using hc
      exact ⟨α, β, hR.mono fun v hv => h v hv⟩
    swap := fun x y x' y' k h => by
      have hp : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
        have hx : x ∈ ({x', y'} : Multiset ℂ) := by
          rw [← h]
          simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · left
          refine ⟨rfl, ?_⟩
          simpa [Multiset.insert_eq_cons] using h
        · right
          refine ⟨rfl, ?_⟩
          rw [Multiset.pair_comm x' x] at h
          simpa [Multiset.insert_eq_cons] using h
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact symPowerPair_symm x y k }
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SymPowerLocalIdentities

def ee (k : ℕ) (s : Multiset ℂ) : Multiset ℂ := (s.powersetCard k).map Multiset.prod

theorem exteriorPower_zero (s : Multiset ℂ) : ee 0 s = {1} := by simp [ee]
theorem ee_succ_zero (k : ℕ) : ee (k + 1) 0 = 0 := rfl
theorem ee_succ_cons (k : ℕ) (c : ℂ) (s : Multiset ℂ) : ee (k + 1) (c ::ₘ s) = ee (k + 1) s + (ee k s).map (c * ·) := by
  simp [ee, Multiset.powersetCard_cons, Multiset.map_map]

theorem exteriorPower_one (s : Multiset ℂ) : ee 1 s = s := by
  induction s using Multiset.induction_on with
  | empty => exact ee_succ_zero 0
  | cons c s ih =>
    rw [ee_succ_cons, ih, exteriorPower_zero]
    simp only [Multiset.map_singleton, mul_one]
    rw [add_comm]
    rfl

theorem exteriorSquare_cons (c : ℂ) (s : Multiset ℂ) : ee 2 (c ::ₘ s) = ee 2 s + s.map (c * ·) := by
  rw [ee_succ_cons, exteriorPower_one]

theorem exteriorCube_cons (c : ℂ) (s : Multiset ℂ) : ee 3 (c ::ₘ s) = ee 3 s + (ee 2 s).map (c * ·) := by
  rw [ee_succ_cons]

theorem pairs_nil (f : ℂ → ℂ → ℂ) (t : Multiset ℂ) : pairs f 0 t = 0 := by simp [pairs]

theorem pairs_cons (f : ℂ → ℂ → ℂ) (c : ℂ) (s t : Multiset ℂ) :
    pairs f (c ::ₘ s) t = t.map (f c) + pairs f s t := by simp [pairs]

theorem pairs_swap (a b : Multiset ℂ) : pairs (· * ·) a b = pairs (· * ·) b a := by
  unfold pairs
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

theorem pairs_mapL (c : ℂ) (s t : Multiset ℂ) :
    pairs (· * ·) (s.map (c * ·)) t = (pairs (· * ·) s t).map (c * ·) := by
  induction s using Multiset.induction_on with
  | empty => simp [pairs_nil]
  | cons d s ih =>
    rw [Multiset.map_cons, pairs_cons, pairs_cons, ih, Multiset.map_add, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp [mul_assoc]

theorem pairs_map_mul_right (c : ℂ) (s t : Multiset ℂ) :
    pairs (· * ·) s (t.map (c * ·)) = (pairs (· * ·) s t).map (c * ·) := by
  rw [pairs_swap, pairs_mapL, pairs_swap]

theorem pairs_add_left₂ (f : ℂ → ℂ → ℂ) (u w t : Multiset ℂ) : pairs f (u + w) t = pairs f u t + pairs f w t := by
  simp [pairs]

theorem exteriorSquare_add (s t : Multiset ℂ) : ee 2 (s + t) = ee 2 s + ee 2 t + pairs (· * ·) s t := by
  induction s using Multiset.induction_on with
  | empty =>
    have h2 : ee 2 0 = 0 := ee_succ_zero 1
    simp [pairs_nil, h2]
  | cons c s ih =>
    rw [Multiset.cons_add, exteriorSquare_cons, exteriorSquare_cons, ih, pairs_cons, Multiset.map_add]
    abel

theorem exteriorCube_add (s t : Multiset ℂ) : ee 3 (s + t) = ee 3 s + ee 3 t + pairs (· * ·) (ee 2 s) t + pairs (· * ·) s (ee 2 t) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h2 : ee 2 0 = 0 := ee_succ_zero 1
    have h3 : ee 3 0 = 0 := ee_succ_zero 2
    simp [pairs_nil, h2, h3]
  | cons c s ih =>
    rw [Multiset.cons_add, exteriorCube_cons, exteriorCube_cons, ih, exteriorSquare_add, exteriorSquare_cons, pairs_cons, pairs_add_left₂, pairs_mapL,
      Multiset.map_add, Multiset.map_add]
    abel

theorem ee_map_mul_left (k : ℕ) (c : ℂ) (s : Multiset ℂ) : ee k (s.map (c * ·)) = (ee k s).map (c ^ k * ·) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [exteriorPower_zero]
    | succ k => simp [ee_succ_zero]
  | cons d s ih =>
    cases k with
    | zero => simp [exteriorPower_zero]
    | succ k =>
      rw [Multiset.map_cons, ee_succ_cons, ee_succ_cons, ih, ih, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro z _
      simp only [Function.comp, pow_succ]
      ring

theorem exteriorSquare_zero : ee 2 0 = 0 := ee_succ_zero 1
theorem exteriorCube_zero : ee 3 0 = 0 := ee_succ_zero 2

theorem exteriorSquare_pair (x y : ℂ) : ee 2 {x, y} = {x * y} := by
  have hy : ({y} : Multiset ℂ) = y ::ₘ 0 := rfl
  simp only [Multiset.insert_eq_cons, hy, exteriorSquare_cons, exteriorSquare_zero, Multiset.map_cons, Multiset.map_zero, zero_add,
    add_zero]
  rfl

theorem exteriorSquare_triple (x y z : ℂ) : ee 2 {x, y, z} = {x * y, x * z, y * z} := by
  have hz : ({z} : Multiset ℂ) = z ::ₘ 0 := rfl
  simp only [Multiset.insert_eq_cons, hz, exteriorSquare_cons, exteriorSquare_zero, Multiset.map_cons, Multiset.map_zero, zero_add]
  simp only [← Multiset.singleton_add, add_zero]
  abel

theorem exteriorCube_triple (x y z : ℂ) : ee 3 {x, y, z} = {x * y * z} := by
  have hz : ({z} : Multiset ℂ) = z ::ₘ 0 := rfl
  simp only [Multiset.insert_eq_cons, hz, exteriorCube_cons, exteriorSquare_cons, exteriorSquare_zero, exteriorCube_zero, Multiset.map_cons, Multiset.map_zero,
    zero_add, add_zero]
  simp [mul_assoc]

theorem exteriorSquare_quadruple (p q r s : ℂ) : ee 2 {p, q, r, s} = {p * q, p * r, p * s, q * r, q * s, r * s} := by
  have hs : ({s} : Multiset ℂ) = s ::ₘ 0 := rfl
  simp only [Multiset.insert_eq_cons, hs, exteriorSquare_cons, exteriorSquare_zero, Multiset.map_cons, Multiset.map_zero, zero_add]
  simp only [← Multiset.singleton_add, add_zero]
  abel

theorem exteriorSquare_of_card_two {s : Multiset ℂ} (h : s.card = 2) : ee 2 s = {s.prod} := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h
  rw [exteriorSquare_pair]
  simp [Multiset.insert_eq_cons]

theorem exteriorCube_of_card_three {s : Multiset ℂ} (h : s.card = 3) : ee 3 s = {s.prod} := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp h
  rw [exteriorCube_triple]
  simp [Multiset.insert_eq_cons, mul_assoc]

theorem exteriorSquare_of_card_three {s : Multiset ℂ} (h : s.card = 3) (h0 : (0 : ℂ) ∉ s) : ee 2 s = s.map (s.prod / ·) := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp h
  have hx : x ≠ 0 := fun e => h0 (by simp [e])
  have hy : y ≠ 0 := fun e => h0 (by simp [e])
  have hz : z ≠ 0 := fun e => h0 (by simp [e])
  have e1 : x * (y * z) / x = y * z := by field_simp
  have e2 : x * (y * z) / y = x * z := by field_simp
  have e3 : x * (y * z) / z = x * y := by field_simp
  rw [exteriorSquare_triple]
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_cons,
    Multiset.map_singleton, e1, e2, e3]
  simp only [← Multiset.singleton_add]
  abel

theorem pairs_quot (P : ℂ) (s t : Multiset ℂ) :
    pairs (· * ·) (s.map (P / ·)) t = (pairs (· / ·) t s).map (P * ·) := by
  have e : pairs (· / ·) t s = pairs (fun x y => y / x) s t := by
    unfold pairs
    rw [Multiset.bind_map_comm]
  rw [e]
  clear e
  induction s using Multiset.induction_on with
  | empty => simp [pairs_nil]
  | cons d s ih =>
    rw [Multiset.map_cons, pairs_cons, pairs_cons, ih, Multiset.map_add, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp only [Function.comp]
    ring

theorem pairs_exteriorSquare_of_card_three {s : Multiset ℂ} (t : Multiset ℂ) (h : s.card = 3) (h0 : (0 : ℂ) ∉ s) :
    pairs (· * ·) (ee 2 s) t = (pairs (· / ·) t s).map (s.prod * ·) := by
  rw [exteriorSquare_of_card_three h h0, pairs_quot]

theorem split2 (α β : ℂ) (s : Multiset ℂ) :
    pairs (· * ·) {α, β} s = s.map (α * ·) + s.map (β * ·) := by
  simp [pairs, Multiset.insert_eq_cons]

theorem nonzero2 {α β : ℂ} {s : Multiset ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (h0 : (0 : ℂ) ∉ s) :
    (0 : ℂ) ∉ pairs (· * ·) {α, β} s := by
  rw [split2]
  intro h
  simp only [Multiset.mem_add, Multiset.mem_map] at h
  rcases h with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
  · rcases mul_eq_zero.mp e with e | e
    · exact hα e
    · exact h0 (e ▸ hc)
  · rcases mul_eq_zero.mp e with e | e
    · exact hβ e
    · exact h0 (e ▸ hc)

theorem wedge2 {a1 a2 b1 b2 : ℂ} (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) (h3 : b1 ≠ 0) (h4 : b2 ≠ 0) :
    ee 2 (pairs (· * ·) {a1, a2} {b1, b2}) =
      ((pairs (· / ·) {a1, a2} {a1, a2}).erase 1 + (pairs (· / ·) {b1, b2} {b1, b2}).erase 1).map
        (({a1, a2} : Multiset ℂ).prod * ({b1, b2} : Multiset ℂ).prod * ·) := by
  have hp : pairs (· * ·) {a1, a2} {b1, b2} = {a1 * b1, a1 * b2, a2 * b1, a2 * b2} := by
    rw [split2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    simp only [← Multiset.singleton_add]
    abel
  have q1 : ({a1, a2} : Multiset ℂ).prod = a1 * a2 := by simp [Multiset.insert_eq_cons]
  have q2 : ({b1, b2} : Multiset ℂ).prod = b1 * b2 := by simp [Multiset.insert_eq_cons]
  have e1 : a1 * a2 * (b1 * b2) * (a1 / a2) = a1 * b1 * (a1 * b2) := by field_simp
  have e2 : a1 * a2 * (b1 * b2) * (a2 / a1) = a2 * b1 * (a2 * b2) := by field_simp
  have e3 : a1 * a2 * (b1 * b2) * (b1 / b2) = a1 * b1 * (a2 * b1) := by field_simp
  have e4 : a1 * a2 * (b1 * b2) * (b2 / b1) = a1 * b2 * (a2 * b2) := by field_simp
  have e5 : a1 * a2 * (b1 * b2) * 1 = a1 * b1 * (a2 * b2) := by ring
  have e6 : a1 * b2 * (a2 * b1) = a1 * b1 * (a2 * b2) := by ring
  rw [hp, exteriorSquare_quadruple, SymPowerRangeIdentities.hom_two h1 h2, SymPowerRangeIdentities.hom_two h3 h4, q1, q2]
  simp only [Multiset.map_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, e1, e2, e3, e4, e5, e6]
  simp only [← Multiset.singleton_add]
  abel

theorem wedge3 {α β : ℂ} {s : Multiset ℂ} (hs : s.card = 3) (h0 : (0 : ℂ) ∉ s) :
    ee 3 (pairs (· * ·) {α, β} s) =
      ((Multiset.range 4).map fun j => α ^ (3 - j) * β ^ j).map (s.prod * ·) +
      (pairs (· * ·) {α, β} ((pairs (· / ·) s s).erase 1)).map (α * β * s.prod * ·) := by
  have hH : (1 : ℂ) ∈ pairs (· / ·) s s := by
    obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
    have hc0 : c ≠ 0 := fun e => h0 (e ▸ hc)
    exact Multiset.mem_bind.mpr ⟨c, hc, Multiset.mem_map.mpr ⟨c, hc, div_self hc0⟩⟩
  obtain ⟨R, hR1, hR2⟩ : ∃ R, pairs (· / ·) s s = 1 ::ₘ R ∧ (pairs (· / ·) s s).erase 1 = R :=
    ⟨_, (Multiset.cons_erase hH).symm, rfl⟩
  rw [split2 α β s, exteriorCube_add, ee_map_mul_left, ee_map_mul_left, ee_map_mul_left, ee_map_mul_left, pairs_mapL, pairs_map_mul_right, pairs_mapL, pairs_map_mul_right,
    pairs_swap s (ee 2 s), pairs_exteriorSquare_of_card_three s hs h0, exteriorCube_of_card_three hs, split2 α β ((pairs (· / ·) s s).erase 1), hR2, hR1]
  generalize s.prod = p
  have hA : (((1 ::ₘ R).map (p * ·)).map (β * ·)).map (α ^ 2 * ·) = α ^ 2 * β * p ::ₘ R.map (α ^ 2 * β * p * ·) := by
    simp only [Multiset.map_cons, Multiset.map_map]
    congr 1
    · ring
    · apply Multiset.map_congr rfl
      intro z _
      simp only [Function.comp]
      ring
  have hB : (((1 ::ₘ R).map (p * ·)).map (β ^ 2 * ·)).map (α * ·) = α * β ^ 2 * p ::ₘ R.map (α * β ^ 2 * p * ·) := by
    simp only [Multiset.map_cons, Multiset.map_map]
    congr 1
    · ring
    · apply Multiset.map_congr rfl
      intro z _
      simp only [Function.comp]
      ring
  have hC : ((Multiset.range 4).map fun j => α ^ (3 - j) * β ^ j).map (p * ·) =
      {α ^ 3 * p, α ^ 2 * β * p, α * β ^ 2 * p, β ^ 3 * p} := by
    have r : Multiset.range 4 = {0, 1, 2, 3} := by decide
    have e0 : p * (α ^ (3 - 0) * β ^ 0) = α ^ 3 * p := by norm_num; ring
    have e1 : p * (α ^ (3 - 1) * β ^ 1) = α ^ 2 * β * p := by norm_num; ring
    have e2 : p * (α ^ (3 - 2) * β ^ 2) = α * β ^ 2 * p := by norm_num; ring
    have e3 : p * (α ^ (3 - 3) * β ^ 3) = β ^ 3 * p := by norm_num; ring
    rw [r]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, e0, e1, e2, e3]
  have hD : (R.map (α * ·) + R.map (β * ·)).map (α * β * p * ·) =
      R.map (α ^ 2 * β * p * ·) + R.map (α * β ^ 2 * p * ·) := by
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    · apply Multiset.map_congr rfl
      intro z _
      simp only [Function.comp]
      ring
    · apply Multiset.map_congr rfl
      intro z _
      simp only [Function.comp]
      ring
  have hE : ∀ c : ℂ, ({p} : Multiset ℂ).map (c * ·) = {c * p} := fun c => Multiset.map_singleton _ _
  rw [hA, hB, hC, hD, hE, hE]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

end TransferCuspidality.SymPowerLocalIdentities
namespace TransferCuspidality
open SymPowerLocalIdentities

theorem exteriorPowersOfSplitTensor₂ : ExteriorPowersOfSplitTensor := by
  refine ⟨?_, ?_⟩
  · intro a a' x y ha ha' hx hy h0 h0' h
    obtain ⟨a1, a2, rfl⟩ := Multiset.card_eq_two.mp ha
    obtain ⟨b1, b2, rfl⟩ := Multiset.card_eq_two.mp ha'
    have h1 : a1 ≠ 0 := fun e => h0 (by simp [e])
    have h2 : a2 ≠ 0 := fun e => h0 (by simp [e])
    have h3 : b1 ≠ 0 := fun e => h0' (by simp [e])
    have h4 : b2 ≠ 0 := fun e => h0' (by simp [e])
    rw [← wedge2 h1 h2 h3 h4, h, exteriorSquare_add, exteriorSquare_of_card_two hx, exteriorSquare_of_card_two hy, add_assoc]
  · intro α β a' x y ha hx hy hα hβ h0 h
    have hn := nonzero2 hα hβ h0
    rw [h] at hn
    have hx0 : (0 : ℂ) ∉ x := fun e => hn (Multiset.mem_add.mpr (Or.inl e))
    have hy0 : (0 : ℂ) ∉ y := fun e => hn (Multiset.mem_add.mpr (Or.inr e))
    rw [← wedge3 ha h0, h, exteriorCube_add, exteriorCube_of_card_three hx, exteriorCube_of_card_three hy, pairs_exteriorSquare_of_card_three y hx hx0, pairs_swap x, pairs_exteriorSquare_of_card_three x hy hy0,
      add_assoc]

end TransferCuspidality
end
end
