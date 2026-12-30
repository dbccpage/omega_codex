import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part21

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.W
open Polynomial Classical
variable {F : Type} [Field F] {V : ValuationSubring F} {b c x y u w : F} {P Q R : (affineCurveOfCoefficients b c).Point}
theorem valuation_le_one_of_mem (h : x ∈ V) : V.valuation x ≤ 1 := (V.valuation_le_one_iff x).2 h
theorem mem_of_valuation_le_one_self (h : V.valuation x ≤ 1) : x ∈ V := (V.valuation_le_one_iff x).1 h
theorem one_lt_valuation_of_notMem (h : x ∉ V) : 1 < V.valuation x := not_le.1 (mt mem_of_valuation_le_one_self h)
theorem valuation_mul_lt_one_of_mem₉ (h : x ∈ V) (g : V.valuation y < 1) : V.valuation (x * y) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_le_one_of_mem h)).trans_lt g
theorem mem_valuationSubring_of_sq_mem (h : x ^ 2 ∈ V) : x ∈ V := mem_of_valuation_le_one_self ((pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 (map_pow V.valuation x 2 ▸ valuation_le_one_of_mem h))
theorem mem_of_valuation_sub_lt_one₂ (h : y ∈ V) (g : V.valuation (x - y) < 1) : x ∈ V := by simpa using add_mem (mem_of_valuation_le_one_self g.le) h
variable (hb : b ∈ V) (hc : c ∈ V)
include hb hc
theorem y_mem_of_x_mem_valuationSubring (h : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x) (m : x ∈ V) : y ∈ V := mem_valuationSubring_of_sq_mem (h ▸ add_mem (add_mem (pow_mem m 3) (mul_mem hb (pow_mem m 2))) (mul_mem hc m))
theorem valuation_y_sq_eq_x_cube (h : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x) (m : x ∉ V) : V.valuation y ^ 2 = V.valuation x ^ 3 := by
  have o : x ≠ 0 := fun o => m (o ▸ zero_mem _)
  have i : V.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (one_lt_valuation_of_notMem m)
  rw [← map_pow, ← map_pow, show y ^ 2 = x ^ 3 * (1 + (b + c * x⁻¹) * x⁻¹) by rw [h]; field_simp; ring, map_mul, V.valuation.map_one_add_of_lt (valuation_mul_lt_one_of_mem₉ (add_mem hb (mul_mem hc (mem_of_valuation_le_one_self i.le))) i), mul_one]
variable (V) in
omit hb hc in
def inKernelOfReduction (Q : (affineCurveOfCoefficients b c).Point) : Prop := ∀ X Y, pointCoordinateRelation Q X Y → X ∉ V
theorem add_coordinates_valuation_sub_lt_one (n : inKernelOfReduction V Q) (r : pointCoordinateRelation R u w) (m : u ∈ V) : ∃ X Y, pointCoordinateRelation (Q + R) X Y ∧ V.valuation (X - u) < 1 ∧ V.valuation (Y - w) < 1 := by
  obtain rfl | ⟨x, y, q⟩ := eq_zero_or_exists_pointCoordinateRelation Q
  · exact ⟨u, w, by rwa [zero_add], by simp, by simp⟩
  replace n := n x y q
  have g := one_lt_valuation_of_notMem n
  have m' := y_mem_of_x_mem_valuationSubring hb hc r.eq m
  obtain ⟨l, Z, z, s, r1, r2, -⟩ := r.add q fun o => n (((eq_neg_of_add_eq_zero_left o ▸ r :).inj q.neg).1 ▸ m)
  have vx : V.valuation (u - x) = V.valuation x := V.valuation.map_sub_eq_of_lt_right ((valuation_le_one_of_mem m).trans_lt g)
  have g2 : 1 < V.valuation x ^ 2 := one_lt_pow₀ g two_ne_zero
  have vl : V.valuation l < V.valuation x := lt_of_mul_lt_mul_right' (a := V.valuation x) (by
    rw [← sq, ← vx, ← map_mul, r1, vx]
    refine V.valuation.map_sub_lt ((valuation_le_one_of_mem m').trans_lt g2) (lt_of_pow_lt_pow_left₀ 2 zero_le ?_)
    rw [valuation_y_sq_eq_x_cube hb hc q.eq n, ← pow_mul]
    exact pow_lt_pow_right₀ g (by norm_num))
  have vz : V.valuation (Z - u) < 1 := lt_of_mul_lt_mul_right' (a := V.valuation x) (by
    rw [one_mul, ← vx, ← map_mul, vx, show (Z - u) * (u - x) = 2 * w * l - (3 * u ^ 2 + 2 * b * u + c) by rw [z]; linear_combination l * r1 - r2]
    refine V.valuation.map_sub_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_le_one_of_mem (mul_mem (ofNat_mem V 2) m'))).trans_lt vl) ((valuation_le_one_of_mem ?_).trans_lt g)
    exact add_mem (add_mem (mul_mem (ofNat_mem V 3) (pow_mem m 2)) (mul_mem (mul_mem (ofNat_mem V 2) hb) m)) hc)
  have mz := mem_of_valuation_sub_lt_one₂ m vz
  have ml : l ∉ V := fun o => n ((show l ^ 2 - b - u - Z = x by rw [z]; ring) ▸ sub_mem (sub_mem (sub_mem (pow_mem o 2) hb) m) mz)
  refine ⟨Z, _, add_comm R Q ▸ s, vz, lt_of_mul_lt_mul_right' (a := V.valuation l) ?_⟩
  rw [one_mul, ← map_mul, show (-(l * (Z - u) + w) - w) * l = -(Z ^ 2 + Z * u + u ^ 2 + b * (Z + u) + c) by rw [z]; linear_combination l * r1 - r2]
  exact (valuation_le_one_of_mem (neg_mem (add_mem (add_mem (add_mem (add_mem (pow_mem mz 2) (mul_mem mz m)) (pow_mem m 2)) (mul_mem hb (add_mem mz m))) hc))).trans_lt (one_lt_valuation_of_notMem ml)
theorem inKernelOfReduction_nsmul (h : inKernelOfReduction V Q) (n : ℕ) : inKernelOfReduction V (n • Q) := by
  induction n with
  | zero => exact fun X Y o => (o.ne (zero_nsmul _)).elim
  | succ n i =>
    intro X Y o m
    obtain ⟨A, B, a, l, -⟩ := add_coordinates_valuation_sub_lt_one hb hc (Q := -Q) (fun X Y o => h X _ (neg_neg Q ▸ o.neg)) o m
    exact i A B (by rwa [succ_nsmul, neg_add_cancel_comm_assoc] at a) (mem_of_valuation_sub_lt_one₂ m l)
omit hc in
theorem inKernelOfReduction_add_neg (h : pointCoordinateRelation P x y) (r : pointCoordinateRelation R u w) (m : u ∈ V) (k : V.valuation (2 * w) < 1 → ¬ V.valuation (3 * u ^ 2 + 2 * b * u + c) < 1) (a : V.valuation (x - u) < 1) (a' : V.valuation (y - w) < 1) : inKernelOfReduction V (P + -R) := fun X Y o mX => by
  obtain ⟨l, Z, z, s, r1, r2, -⟩ := h.add r.neg o.ne
  obtain rfl := (o.inj s).1
  have mx := mem_of_valuation_sub_lt_one₂ m a
  have ml : l ∈ V := mem_valuationSubring_of_sq_mem ((show X + b + x + u = l ^ 2 by rw [z]; ring) ▸ add_mem (add_mem (add_mem mX hb) mx) m)
  refine k ((show l * (x - u) - (y - w) = 2 * w by linear_combination r1) ▸ V.valuation.map_sub_lt (valuation_mul_lt_one_of_mem₉ ml a) a')
    ((show l * (y - w) - (x + u + u + b) * (x - u) = 3 * u ^ 2 + 2 * b * u + c by linear_combination r2) ▸ V.valuation.map_sub_lt (valuation_mul_lt_one_of_mem₉ ml a') (valuation_mul_lt_one_of_mem₉ (add_mem (add_mem (add_mem mx m) m) hb) a))
omit hb hc
variable {k : Type} [Field k] [Algebra k F] (D : Derivation k F F) (q : F) {m n : ℤ}
variable (V) in
def hasOrderAndLogDerivLeadingTerm (m : ℤ) (a : F) : Prop := V.valuation a = V.valuation q ^ m ∧ V.valuation (D a - m * q * a) < V.valuation q * V.valuation a
variable {D q} (g : 1 < V.valuation q)
include g
theorem hasOrderAndLogDerivLeadingTerm.pos (h : hasOrderAndLogDerivLeadingTerm V D q m x) : 0 < V.valuation x := h.1 ▸ zpow_pos (zero_lt_one.trans g) _
theorem hasOrderAndLogDerivLeadingTerm.mul (h : hasOrderAndLogDerivLeadingTerm V D q m x) (h' : hasOrderAndLogDerivLeadingTerm V D q n y) : hasOrderAndLogDerivLeadingTerm V D q (m + n) (x * y) := ⟨by rw [map_mul, h.1, h'.1, zpow_add₀ (zero_lt_one.trans g).ne'], by
  rw [show D (x * y) - (m + n : ℤ) * q * (x * y) = (D x - m * q * x) * y + x * (D y - n * q * y) by rw [D.leibniz]; push_cast; simp only [smul_eq_mul]; ring, map_mul]
  refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h.2 (h'.pos g)
  · rw [mul_left_comm]; exact mul_lt_mul_of_pos_left h'.2 (h.pos g)⟩
theorem hasOrderAndLogDerivLeadingTerm.inv (h : hasOrderAndLogDerivLeadingTerm V D q m x) : hasOrderAndLogDerivLeadingTerm V D q (-m) x⁻¹ := ⟨by rw [map_inv₀, h.1, zpow_neg], by
  have o : x ≠ 0 := fun o => (h.pos g).ne' (by simp [o])
  refine lt_of_mul_lt_mul_right' (a := V.valuation (x * x)) ?_
  rw [mul_assoc (V.valuation q), ← map_mul, ← map_mul V.valuation x⁻¹, inv_mul_cancel_left₀ o, ← Valuation.map_neg]
  convert h.2 using 2
  rw [D.leibniz_inv]; push_cast; simp only [smul_eq_mul]; field_simp; ring⟩
theorem hasOrderAndLogDerivLeadingTerm.add (h : hasOrderAndLogDerivLeadingTerm V D q m x) (h' : hasOrderAndLogDerivLeadingTerm V D q n y) (l : n < m) : hasOrderAndLogDerivLeadingTerm V D q m (x + y) := by
  have a : V.valuation y < V.valuation x := by rw [h.1, h'.1]; exact zpow_lt_zpow_right₀ g l
  have e := V.valuation.map_add_eq_of_lt_left a
  replace a := mul_lt_mul_of_pos_left a (zero_lt_one.trans g)
  refine ⟨e.trans h.1, ?_⟩
  rw [e, show D (x + y) - m * q * (x + y) = D x - m * q * x + (D y - n * q * y) + (n - m : ℤ) * (q * y) by rw [map_add]; push_cast; ring]
  refine V.valuation.map_add_lt (V.valuation.map_add_lt h.2 (h'.2.trans a)) ?_
  rw [map_mul, map_mul]
  exact (mul_le_of_le_one_left' (valuation_le_one_of_mem (intCast_mem V _))).trans_lt a
omit g
variable (hk : ∀ a, algebraMap k F a ∈ V)
include hk
theorem valuation_algebraMap_eq_one_of_ne_zero₂ {a : k} (h : a ≠ 0) : V.valuation (algebraMap k F a) = 1 := (valuation_le_one_of_mem (hk a)).eq_of_not_lt fun o => by
  have := valuation_mul_lt_one_of_mem₉ (hk a⁻¹) o
  rw [← map_mul, inv_mul_cancel₀ h, map_one, map_one] at this
  exact this.false
theorem eq_of_valuation_sub_algebraMap_lt_one₂ {a a' : k} (h : V.valuation (x - algebraMap k F a) < 1) (h' : V.valuation (x - algebraMap k F a') < 1) : a = a' := by_contra fun o =>
  (valuation_algebraMap_eq_one_of_ne_zero₂ hk (sub_ne_zero.2 o)).not_lt (by simpa using V.valuation.map_sub_lt h' h)
include g in
theorem exists_hasOrderAndLogDerivLeadingTerm_adjoin {b c : k} (e : y ^ 2 = x ^ 3 + algebraMap k F b * x ^ 2 + algebraMap k F c * x) (gx : hasOrderAndLogDerivLeadingTerm V D q 2 x) (gy : hasOrderAndLogDerivLeadingTerm V D q 3 y) {a : F} (m : a ∈ IntermediateField.adjoin k {x, y}) (o : a ≠ 0) : ∃ m, hasOrderAndLogDerivLeadingTerm V D q m a := by
  have g0 : ∀ a ≠ 0, hasOrderAndLogDerivLeadingTerm V D q 0 (algebraMap k F a) := fun a o => ⟨by simp [valuation_algebraMap_eq_one_of_ne_zero₂ hk o], by simpa [valuation_algebraMap_eq_one_of_ne_zero₂ hk o] using zero_lt_one.trans g⟩
  have pl : ∀ A : k[X], A = 0 ∨ ∃ n : ℕ, hasOrderAndLogDerivLeadingTerm V D q (2 * n) (aeval x A) ∧ (A.coeff 0 = 0 → 0 < n) := fun A => by
    induction A using recOnHorner with
    | M0 => exact .inl rfl
    | MC A a z o i =>
      refine .inr ?_
      obtain rfl | ⟨n, i, j⟩ := i
      · exact ⟨0, by simpa using g0 a o, by simpa using o⟩
      · exact ⟨n, by simpa using i.add g (g0 a o) (by have := j z; omega), fun _ => j z⟩
    | MX A o i =>
      obtain ⟨n, i, -⟩ := i.resolve_left o
      exact .inr ⟨n + 1, by simpa [mul_add] using i.mul g gx, fun _ => n.succ_pos⟩
  have al : ∀ a ∈ Algebra.adjoin k {x, y}, a ≠ 0 → ∃ m, hasOrderAndLogDerivLeadingTerm V D q m a := fun a m o => by
    obtain ⟨A, B, rfl⟩ : ∃ A B : k[X], a = aeval x A + aeval x B * y := by
      clear o
      induction m using Algebra.adjoin_induction with
      | mem z m => exact m.elim (fun o => ⟨X, 0, by simpa using o⟩) fun o => ⟨0, 1, by simpa using o⟩
      | algebraMap z => exact ⟨C z, 0, by simp⟩
      | add _ _ _ _ s t =>
        obtain ⟨A, B, rfl⟩ := s
        obtain ⟨A', B', rfl⟩ := t
        exact ⟨A + A', B + B', by simp only [map_add]; ring⟩
      | mul _ _ _ _ s t =>
        obtain ⟨A, B, rfl⟩ := s
        obtain ⟨A', B', rfl⟩ := t
        exact ⟨A * A' + B * B' * (X ^ 3 + C b * X ^ 2 + C c * X), A * B' + B * A', by simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, ← e]; ring⟩
    obtain rfl | ⟨n, i, -⟩ := pl A <;> obtain rfl | ⟨n', j, -⟩ := pl B
    · simp at o
    · exact ⟨_, by simpa using j.mul g gy⟩
    · exact ⟨_, by simpa using i⟩
    · exact (lt_or_gt_of_ne (by omega : (2 * n' + 3 : ℤ) ≠ 2 * n)).elim (fun l => ⟨_, i.add g (j.mul g gy) l⟩) fun l => ⟨_, add_comm (aeval x B * y) _ ▸ (j.mul g gy).add g i l⟩
  obtain ⟨r, r1, s, s1, rfl⟩ := (IntermediateField.mem_adjoin_iff_div ..).1 m
  obtain ⟨_, i⟩ := al r r1 (div_ne_zero_iff.1 o).1
  obtain ⟨_, j⟩ := al s s1 (div_ne_zero_iff.1 o).2
  exact ⟨_, div_eq_mul_inv r s ▸ i.mul g (j.inv g)⟩
theorem sub_mem_of_solutions_with_pole [CharZero k] {b c : k} (e : y ^ 2 = x ^ 3 + algebraMap k F b * x ^ 2 + algebraMap k F c * x) (d : D x = 2 * y) (n : x ∉ V) {X Y B C : F} (hB : B ∈ V) (hC : C ∈ V)
    (E : Y ^ 2 = X ^ 3 + B * X ^ 2 + C * X) (d' : D X = 2 * Y) (N : X ∉ V) (m : X ∈ IntermediateField.adjoin k {x, y}) : X - x ∈ V := by
  have iv : ∀ i : ℤ, i ≠ 0 → V.valuation (i : F) = 1 := fun i o => by simpa using valuation_algebraMap_eq_one_of_ne_zero₂ hk (Int.cast_ne_zero.2 o)
  have v2 : V.valuation 2 = 1 := by simpa using iv 2 two_ne_zero
  have t2 : (2 : F) ≠ 0 := fun o => by simp [o] at v2
  have x0 : x ≠ 0 := fun o => n (o ▸ zero_mem _)
  obtain ⟨q, rfl⟩ : ∃ q, y = q * x := ⟨y / x, (div_mul_cancel₀ _ x0).symm⟩
  have sz : ∀ {X Y : F}, X ∉ V → V.valuation Y ^ 2 = V.valuation X ^ 3 → V.valuation Y = V.valuation q * V.valuation X → V.valuation X = V.valuation q ^ 2 := fun N a b => by
    rw [b, mul_pow, pow_succ' _ 2] at a
    exact (mul_right_cancel₀ (pow_ne_zero 2 (zero_lt_one.trans (one_lt_valuation_of_notMem N)).ne') a).symm
  have vx := sz n (valuation_y_sq_eq_x_cube (hk b) (hk c) e n) (map_mul ..)
  have g : 1 < V.valuation q := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [← vx, one_pow]; exact one_lt_valuation_of_notMem n)
  have g0 := zero_lt_one.trans g
  have q0 : q ≠ 0 := fun o => g0.ne' (by simp [o])
  have j : V.valuation q⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ g
  have sm : ∀ (i : ℕ) a, V.valuation (a * q ^ i) < V.valuation q ^ i ↔ V.valuation a < 1 := fun i a => by
    rw [map_mul, map_pow]; exact mul_lt_iff_lt_one_left (pow_pos g0 i)
  have un : ∀ (i : ℕ) a, V.valuation a = V.valuation q ^ i → ∃ r, V.valuation r = 1 ∧ a = r * q ^ i := fun i a h =>
    ⟨a / q ^ i, by rw [map_div₀, map_pow, h, div_self (pow_pos g0 i).ne'], (div_mul_cancel₀ _ (pow_ne_zero i q0)).symm⟩
  have one : ∀ {B C r t : F}, B ∈ V → C ∈ V → V.valuation r = 1 → V.valuation (t - r) < 1 → (t * q ^ 3) ^ 2 = (r * q ^ 2) ^ 3 + B * (r * q ^ 2) ^ 2 + C * (r * q ^ 2) → V.valuation (r - 1) < 1 := fun {B C r t} hB hC a l h => by
    have mr := mem_of_valuation_le_one_self a.le
    have := V.valuation.map_sub_lt (valuation_mul_lt_one_of_mem₉ (add_mem (mem_of_valuation_sub_lt_one₂ mr l) mr) l) (valuation_mul_lt_one_of_mem₉ (add_mem (mul_mem (mul_mem hB (pow_mem mr 2)) (mem_of_valuation_le_one_self j.le)) (mul_mem (mul_mem hC mr) (pow_mem (mem_of_valuation_le_one_self j.le) 3))) j)
    rwa [show (t + r) * (t - r) - (B * r ^ 2 * q⁻¹ + C * r * q⁻¹ ^ 3) * q⁻¹ = r * (r * (r - 1)) from mul_left_cancel₀ (pow_ne_zero 6 q0) (by linear_combination (norm := (field_simp; ring)) h), map_mul, map_mul, a, one_mul, one_mul] at this
  have all := fun a => exists_hasOrderAndLogDerivLeadingTerm_adjoin (a := a) g hk e ⟨by simpa using vx, by rw [d]; simpa [mul_assoc, vx] using mul_pos g0 (pow_pos g0 2)⟩ ⟨by rw [map_mul, vx, ← pow_succ']; rfl, by
    have := congrArg D e
    rw [sq, D.leibniz] at this
    simp only [pow_succ, pow_zero, one_mul, map_add, D.leibniz x, D.leibniz (x * x), D.leibniz (algebraMap k F _), smul_eq_mul, D.map_algebraMap, d] at this
    rw [show D (q * x) - (3 : ℤ) * q * (q * x) = -(algebraMap k F b * x + algebraMap k F (2 * c)) from mul_left_cancel₀ (mul_ne_zero t2 (mul_ne_zero q0 x0)) (by
      rw [map_mul (algebraMap k F), map_ofNat]; push_cast; linear_combination this - 6 * q * e), Valuation.map_neg, map_mul V.valuation q]
    refine lt_of_le_of_lt (V.valuation.map_add_le (by rw [map_mul]; exact mul_le_of_le_one_left' (valuation_le_one_of_mem (hk b))) ((valuation_le_one_of_mem (hk _)).trans (one_lt_valuation_of_notMem n).le)) ?_
    rw [← mul_assoc]
    exact lt_mul_of_one_lt_left (zero_lt_one.trans (one_lt_valuation_of_notMem n)) (one_lt_mul'' g g)⟩
  obtain ⟨i, i1, i2⟩ := all X m fun o => N (o ▸ zero_mem _)
  have vX := sz N (valuation_y_sq_eq_x_cube hB hC E N) (by
    have i0 : i ≠ 0 := fun o => (one_lt_valuation_of_notMem N).ne' (by simpa [o] using i1)
    have := V.valuation.map_eq_of_sub_lt (x := i * q * X) (y := D X) (by rwa [map_mul, map_mul, iv i i0, one_mul])
    rwa [d', map_mul, map_mul, map_mul, iv i i0, v2, one_mul, one_mul] at this)
  obtain rfl : i = 2 := zpow_right_injective₀ g0 g.ne' (i1.symm.trans vX)
  by_contra A
  obtain ⟨i, j1, j2⟩ := all (X - x) (sub_mem m (IntermediateField.subset_adjoin _ _ (.inl rfl))) fun o => A (o ▸ zero_mem _)
  rw [map_sub D, d, d'] at j2
  rw [d', vX, ← pow_succ'] at i2
  clear all d d' m
  obtain ⟨r, r1, rfl⟩ := un 2 X vX
  obtain ⟨s, s1, rfl⟩ := un 2 x vx
  obtain ⟨t, rfl⟩ : ∃ t, Y = t * q ^ 3 := ⟨Y / q ^ 3, (div_mul_cancel₀ _ (pow_ne_zero 3 q0)).symm⟩
  rw [show 2 * (t * q ^ 3) - (2 : ℤ) * q * (r * q ^ 2) = 2 * (t - r) * q ^ 3 by push_cast; ring, sm, map_mul, v2, one_mul] at i2
  have e1 := one hB hC r1 i2 E
  have e0 := one (t := s) (hk b) (hk c) s1 (by simp) (by rw [← e]; ring)
  obtain rfl : i = 1 := by
    have a := (one_lt_zpow_iff_right₀ g).1 (j1 ▸ one_lt_valuation_of_notMem A)
    have := (sm 2 _).2 (V.valuation.map_sub_lt e1 e0)
    rw [sub_sub_sub_cancel_right, sub_mul, j1, ← zpow_natCast, zpow_lt_zpow_iff_right₀ g] at this
    omega
  obtain ⟨α, a1, a2⟩ := un 1 _ (by simpa using j1)
  rw [j1, a2, zpow_one, ← sq, show 2 * (t * q ^ 3) - 2 * (q * (s * q ^ 2)) - (1 : ℤ) * q * (α * q ^ 1) = (2 * (t - s) * q - α) * q ^ 2 by push_cast; ring, sm] at j2
  have mr := mem_of_valuation_le_one_self r1.le
  have ms := mem_of_valuation_le_one_self s1.le
  have ma := mem_of_valuation_le_one_self a1.le
  have m2 := ofNat_mem V 2
  have mj := pow_mem (mem_of_valuation_le_one_self j.le) 2
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (valuation_mul_lt_one_of_mem₉ (add_mem (mem_of_valuation_sub_lt_one₂ mr i2) ms) j2) (valuation_mul_lt_one_of_mem₉ ma (V.valuation.map_add_lt (V.valuation.map_add_lt e1 i2) e0)))
    (valuation_mul_lt_one_of_mem₉ (mul_mem m2 ma) (V.valuation.map_add_lt (valuation_mul_lt_one_of_mem₉ (add_mem (add_mem mr (one_mem _)) ms) e1) (valuation_mul_lt_one_of_mem₉ (add_mem ms m2) e0))))
    (valuation_mul_lt_one_of_mem₉ (mul_mem m2 (sub_mem (add_mem (mul_mem hB (pow_mem mr 2)) (mul_mem (mul_mem hC mr) mj)) (add_mem (mul_mem (hk b) (pow_mem ms 2)) (mul_mem (mul_mem (hk c) ms) mj)))) j)
  refine this.ne ((congrArg _ (mul_left_cancel₀ (pow_ne_zero 5 q0) ?_)).trans (show V.valuation (2 * (2 * α)) = 1 by rw [map_mul, map_mul, v2, a1, one_mul, one_mul]))
  linear_combination (norm := (field_simp; ring)) 2 * E - 2 * e + 2 * q ^ 4 * (r ^ 2 + r * s + s ^ 2) * a2
end ProPGrothendieck.CurveTowers.U.W
