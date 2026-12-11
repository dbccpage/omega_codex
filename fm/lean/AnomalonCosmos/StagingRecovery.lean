import AnomalonCosmos.U1.«19L57G1».Core

/-!
# One Way of Seeing — recovery: the two moves over abstract comparison data

Comparison data: stagings `Staging S` (sectors `S`, scalars `Int`) with the
addition `vadd`, the two-sector comparison, and a capacity map
`cap : Staging S → Int`; the ordered target `Int` is declared. The two moves are
Props over this data. Everything derived here from the law uses the ordering of
`Int` only; no continuity enters.

Slices: S4 (the capacity bound as integer inequalities), S7 (upper half implies the
law; the law implies the bit clause and `S² ≤ 8`; the law implies reciprocity; the
polarized pairing is additive and integer-homogeneous).
-/

namespace OmegaCodex.Recovery

open OmegaCodex.Core

/-! ## S4: integer inequalities of the capacity bound -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem sq_sum_le_twice (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    have hsub : a - b = a + -b := Int.sub_eq_add_neg
    rw [hsub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- One witnessed bit is never read as two: `(2 E_I)² + (2 E_II)² ≤ 4` with
`2 E_I = e00 + e10` and `2 E_II = e01 − e11`. -/
def BitClause (e00 e01 e10 e11 : Int) : Prop :=
  (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4

instance (e00 e01 e10 e11 : Int) : Decidable (BitClause e00 e01 e10 e11) :=
  inferInstanceAs (Decidable ((e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4))

/-- S4. The bit clause gives `S² ≤ 8`. -/
theorem chsh_sq_le_eight_of_bitClause (e00 e01 e10 e11 : Int)
    (h : BitClause e00 e01 e10 e11) :
    (e00 + e01 + e10 - e11) * (e00 + e01 + e10 - e11) ≤ 8 := by
  have hs := sq_sum_le_twice (e00 + e10) (e01 - e11)
  have heq : e00 + e01 + e10 - e11 = (e00 + e10) + (e01 - e11) := by omega
  rw [heq]
  unfold BitClause at h
  omega

theorem counting_table_violates_bitClause : ¬ BitClause 1 1 1 (-1) := by decide

theorem all_agree_table_meets_bitClause : BitClause 1 1 1 1 := by decide

theorem counting_table_capacity_eight :
    ((1 + 1) * (1 + 1) + (1 - (-1)) * (1 - (-1)) : Int) = 8 ∧
      (1 + 1 + 1 - (-1) : Int) = 4 := by
  decide

/-- S4. The correlators of the counting account (S2) violate the bit clause. -/
theorem counting_account_violates_bitClause :
    ¬ BitClause (pairing fplus e1) (pairing fminus e1) (pairing fplus e2) (pairing fminus e2) := by
  decide

/-! ## S7: the two moves over abstract comparison data -/

def CapacityConservation {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, cap (vadd u v) + cap (vsub u v) = 2 * (cap u + cap v)

def UpperHalf {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, cap (vadd u v) + cap (vsub u v) ≤ 2 * (cap u + cap v)

def Doubling {S : Type} (cap : Staging S → Int) : Prop := ∀ u, cap (vsmul 2 u) = 4 * cap u

def Nonneg {S : Type} (cap : Staging S → Int) : Prop := ∀ u, 0 ≤ cap u

/-- Independence with cleared denominators: no rational multiple `a / b` of `v` lowers
the capacity of `u`; the factor 4 is carried on both sides. -/
def Independent {S : Type} (cap : Staging S → Int) (u v : Staging S) : Prop :=
  ∀ a b : Int, 0 < b → b * (b * (4 * cap u)) ≤ 4 * cap (vadd (vsmul b u) (vsmul a v))

def Reciprocity {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, Independent cap u v → Independent cap v u

/-- Four times the polarized pairing. -/
def pol {S : Type} (cap : Staging S → Int) (u v : Staging S) : Int :=
  cap (vadd u v) - cap (vsub u v)

/-- S7. The upper half of the law and doubling give the full law. -/
theorem law_of_upper_half {S : Type} {cap : Staging S → Int}
    (hU : UpperHalf cap) (hD : Doubling cap) : CapacityConservation cap := by
  intro u v
  have h1 := hU u v
  have h2 := hU (vadd u v) (vsub u v)
  rw [vadd_vsub_self, vsub_vadd_vsub, hD u, hD v] at h2
  omega

theorem cap_vzero {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap) :
    cap vzero = 0 := by
  have h := hL vzero vzero
  rw [vadd_vzero, vsub_vzero] at h
  omega

theorem cap_vneg {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (v : Staging S) : cap (vneg v) = cap v := by
  have h := hL vzero v
  rw [vzero_vadd, vzero_vsub, cap_vzero hL] at h
  omega

theorem cap_double {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w : Staging S) : cap (vsmul 2 w) = 4 * cap w := by
  have h := hL w w
  rw [vadd_self, vsub_self, cap_vzero hL] at h
  omega

theorem pol_symm {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (u v : Staging S) : pol cap u v = pol cap v u := by
  unfold pol
  rw [vadd_comm u v, vsub_eq_neg_vsub u v, cap_vneg hL]

theorem pol_double_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w z : Staging S) : pol cap w (vsmul 2 z) = 2 * pol cap w z := by
  have h1 := hL (vadd w z) z
  have h2 := hL (vsub w z) z
  rw [vadd_vadd_right, vsub_vadd_right] at h1
  rw [vadd_vsub_right, vsub_vsub_right] at h2
  unfold pol
  omega

theorem pol_add_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x y z : Staging S) : pol cap (vadd x y) z = pol cap x z + pol cap y z := by
  have h1 := hL (vadd x z) (vadd y z)
  have h2 := hL (vsub x z) (vsub y z)
  rw [vadd_vadd_vadd, vsub_vadd_vadd] at h1
  rw [vadd_vsub_vsub, vsub_vsub_vsub] at h2
  have h3 := pol_double_right hL (vadd x y) z
  unfold pol at h3 ⊢
  omega

theorem pol_add_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x y z : Staging S) : pol cap x (vadd y z) = pol cap x y + pol cap x z := by
  rw [pol_symm hL x (vadd y z), pol_add_left hL y z x, pol_symm hL y x, pol_symm hL z x]

theorem pol_vzero_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (z : Staging S) : pol cap vzero z = 0 := by
  unfold pol
  rw [vzero_vadd, vzero_vsub, cap_vneg hL]
  omega

theorem pol_vneg_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x z : Staging S) : pol cap (vneg x) z = - pol cap x z := by
  have h := pol_add_left hL x (vneg x) z
  rw [vadd_vneg_self, pol_vzero_left hL] at h
  omega

theorem pol_smul_nat {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x z : Staging S) :
    ∀ n : Nat, pol cap (vsmul (n : Int) x) z = (n : Int) * pol cap x z
  | 0 => by
      rw [vsmul_zero_cast, pol_vzero_left hL]
      have h0 : ((0 : Nat) : Int) = 0 := by omega
      rw [h0, Int.zero_mul]
  | n + 1 => by
      rw [vsmul_succ, pol_add_left hL, pol_smul_nat hL x z n]
      have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]

/-- S7. Integer homogeneity of the polarized pairing, without continuity. -/
theorem pol_smul_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (x z : Staging S) : pol cap (vsmul t x) z = t * pol cap x z := by
  rcases Int.natAbs_eq t with h | h
  · rw [h, pol_smul_nat hL]
  · rw [h, vsmul_neg, pol_vneg_left hL, pol_smul_nat hL, Int.neg_mul]

theorem pol_smul_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (x z : Staging S) : pol cap x (vsmul t z) = t * pol cap x z := by
  rw [pol_symm hL x (vsmul t z), pol_smul_left hL t z x, pol_symm hL z x]

theorem pol_self {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w : Staging S) : pol cap w w = 4 * cap w := by
  unfold pol
  rw [vadd_self, vsub_self, cap_double hL, cap_vzero hL]
  omega

theorem cap_smul_sq {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (u : Staging S) : 4 * cap (vsmul t u) = t * (t * (4 * cap u)) := by
  have h := pol_self hL (vsmul t u)
  rw [pol_smul_left hL, pol_smul_right hL, pol_self hL] at h
  exact h.symm

/-- S7. Expansion of the capacity of a rational combination. -/
theorem cap_expand {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (a b : Int) (u v : Staging S) :
    4 * cap (vadd (vsmul b u) (vsmul a v)) =
      b * (b * (4 * cap u)) + b * (a * pol cap u v) +
        (a * (b * pol cap u v) + a * (a * (4 * cap v))) := by
  have h := pol_self hL (vadd (vsmul b u) (vsmul a v))
  rw [pol_add_left hL, pol_add_right hL, pol_add_right hL,
    pol_smul_left hL, pol_smul_left hL, pol_smul_left hL, pol_smul_left hL,
    pol_smul_right hL, pol_smul_right hL, pol_smul_right hL, pol_smul_right hL,
    pol_self hL, pol_self hL, pol_symm hL v u] at h
  exact h.symm

theorem le_mul_of_nonneg_of_one_le (m p : Int) (hm : 0 ≤ m) (hp : 1 ≤ p) : m ≤ m * p := by
  have h := Int.mul_nonneg hm (show 0 ≤ p - 1 by omega)
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one] at h
  omega

theorem mul_le_neg_of_nonneg_of_le_neg_one (m p : Int) (hm : 0 ≤ m) (hp : p ≤ -1) :
    m * p ≤ -m := by
  have h := Int.mul_nonneg hm (show 0 ≤ -p - 1 by omega)
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_neg, Int.mul_one] at h
  omega

/-- S7. Under the law and nonnegativity, independence forces a zero polarized pairing. -/
theorem pol_eq_zero_of_independent {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S)
    (h : Independent cap u v) : pol cap u v = 0 := by
  have hc : 0 ≤ cap v := hN v
  have hm : 0 ≤ 2 * cap v + 1 := by omega
  have hb : 0 < 2 * cap v + 1 := by omega
  have e1 := cap_expand hL 1 (2 * cap v + 1) u v
  have e2 := cap_expand hL (-1) (2 * cap v + 1) u v
  have h1 := h 1 (2 * cap v + 1) hb
  have h2 := h (-1) (2 * cap v + 1) hb
  simp only [Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] at e1 e2
  if hp1 : 1 ≤ pol cap u v then
    have hk := le_mul_of_nonneg_of_one_le (2 * cap v + 1) (pol cap u v) hm hp1
    omega
  else if hp2 : pol cap u v ≤ -1 then
    have hk := mul_le_neg_of_nonneg_of_le_neg_one (2 * cap v + 1) (pol cap u v) hm hp2
    omega
  else
    omega

theorem independent_of_pol_zero {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S)
    (hp : pol cap u v = 0) : Independent cap u v := by
  intro a b hb
  have e := cap_expand hL a b u v
  rw [hp] at e
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add] at e
  have hv : 0 ≤ a * (a * (4 * cap v)) := by
    rw [← Int.mul_assoc]
    exact Int.mul_nonneg (int_sq_nonneg a) (by have := hN v; omega)
  omega

theorem independent_iff_pol_zero {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S) :
    Independent cap u v ↔ pol cap u v = 0 :=
  ⟨pol_eq_zero_of_independent hL hN u v, independent_of_pol_zero hL hN u v⟩

/-- S7. The law implies reciprocity. -/
theorem reciprocity_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) : Reciprocity cap := by
  intro u v h
  apply independent_of_pol_zero hL hN
  rw [pol_symm hL]
  exact pol_eq_zero_of_independent hL hN u v h

/-- S7. The law implies the bit clause for additive probes bounded by the capacity. -/
theorem bit_clause_of_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (u v : Staging S) (hu : cap u ≤ 1) (hv : cap v ≤ 1) :
    BitClause (f u) (g u) (f v) (g v) := by
  unfold BitClause
  have h1 := hfb (vadd u v)
  have h2 := hgb (vsub u v)
  rw [hf] at h1
  rw [hg] at h2
  have h3 := hL u v
  omega

/-- S7. The law implies `S² ≤ 8` for additive probes bounded by the capacity. -/
theorem chsh_sq_le_eight_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (u v : Staging S) (hu : cap u ≤ 1) (hv : cap v ≤ 1) :
    (f u + g u + f v - g v) * (f u + g u + f v - g v) ≤ 8 :=
  chsh_sq_le_eight_of_bitClause (f u) (g u) (f v) (g v)
    (bit_clause_of_law hL f g hf hg hfb hgb u v hu hv)

/-! ### Cleared denominators: the scalar transfer of `S² ≤ 8`

`chsh_sq_le_eight_of_law` takes integer probes and capacities, so on its domain
`S² ≤ 8` already forces `|S| ≤ 2`. For rational probes `f/d` and capacities `cap/d²`
the bound is the scaled statement below: bit numerator `≤ 4 d²` gives
`S_num² ≤ 8 d²`. -/

/-- S4, scaled. A bit-clause numerator bounded by `4 D` gives `S_num² ≤ 8 D`. -/
theorem chsh_sq_le_eight_scaled_of_bitClause (e00 e01 e10 e11 D : Int)
    (h : (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4 * D) :
    (e00 + e01 + e10 - e11) * (e00 + e01 + e10 - e11) ≤ 8 * D := by
  have hs := sq_sum_le_twice (e00 + e10) (e01 - e11)
  have heq : e00 + e01 + e10 - e11 = (e00 + e10) + (e01 - e11) := by omega
  rw [heq]
  omega

/-- S7, scaled. For probe numerators `f, g` over denominator `d` and capacity
numerators over `d²`, the law gives the bit-clause numerator `≤ 4 d²`. -/
theorem bit_clause_scaled_of_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (d : Int) (u v : Staging S) (hu : cap u ≤ d * d) (hv : cap v ≤ d * d) :
    (f u + f v) * (f u + f v) + (g u - g v) * (g u - g v) ≤ 4 * (d * d) := by
  have h1 := hfb (vadd u v)
  have h2 := hgb (vsub u v)
  rw [hf] at h1
  rw [hg] at h2
  have h3 := hL u v
  omega

/-- S7, scaled. The law implies `S_num² ≤ 8 d²` for probe numerators over `d`. -/
theorem chsh_sq_le_eight_scaled_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (d : Int) (u v : Staging S) (hu : cap u ≤ d * d) (hv : cap v ≤ d * d) :
    (f u + g u + f v - g v) * (f u + g u + f v - g v) ≤ 8 * (d * d) :=
  chsh_sq_le_eight_scaled_of_bitClause (f u) (g u) (f v) (g v) (d * d)
    (bit_clause_scaled_of_law hL f g hf hg hfb hgb d u v hu hv)

end OmegaCodex.Recovery
