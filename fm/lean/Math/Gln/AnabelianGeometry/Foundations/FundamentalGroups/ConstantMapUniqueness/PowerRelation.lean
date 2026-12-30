import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace ConstantPowerLemmas

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C]

theorem kMul {x y : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) (hy : y ∈ HE.kSet (K := C) p) :
    x * y ∈ HE.kSet (K := C) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  have it : ∀ {z : HE.Cl C} {n : ℕ}, z ^ (p ^ n) = z → ∀ k : ℕ, z ^ (p ^ (n * k)) = z := by
    intro z n h k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
  refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, it hxn m, Nat.mul_comm, it hym n]

theorem kPow {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) (i : ℕ) : x ^ i ∈ HE.kSet (K := C) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hn, by rw [← pow_mul, Nat.mul_comm, pow_mul, hxn]⟩

theorem kOne : (1 : HE.Cl C) ∈ HE.kSet (K := C) p := ⟨1, le_rfl, by simp⟩

theorem kSubG [CharP (HE.Cl C) p] {x y : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p)
    (hy : y ∈ HE.kSet (K := C) p) : x - y ∈ HE.kSet (K := C) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  have it : ∀ {z : HE.Cl C} {n : ℕ}, z ^ (p ^ n) = z → ∀ k : ℕ, z ^ (p ^ (n * k)) = z := by
    intro z n h k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
  refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, it hxn m, Nat.mul_comm, it hym n]

theorem kMap {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) (g : HE.GK C) : g x ∈ HE.kSet (K := C) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, hxn]⟩

theorem kV (V : ValuationSubring (HE.Cl C)) {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) :
    V.valuation x ≤ 1 := by
  obtain ⟨n, hn, hxn⟩ := hx
  by_contra h
  have h1 : 1 < V.valuation x := lt_of_not_ge h
  have hx0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
  have hp1 : 1 ≤ p ^ n - 1 := by
    have := Nat.one_lt_pow (by omega : n ≠ 0) (Fact.out : p.Prime).one_lt
    omega
  have e : V.valuation x ^ (p ^ n - 1) * V.valuation x = V.valuation x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p ^ n), ← map_pow, hxn]
  have e2 : V.valuation x ^ (p ^ n - 1) = 1 := by
    have := congrArg (· * (V.valuation x)⁻¹) e
    simpa [mul_assoc, mul_inv_cancel₀ hx0] using this
  have := one_lt_pow' h1 (by omega : p ^ n - 1 ≠ 0)
  rw [e2] at this
  exact lt_irrefl _ this

theorem kMem (V : ValuationSubring (HE.Cl C)) {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) : x ∈ V :=
  (V.valuation_le_one_iff x).1 (kV V hx)

theorem kUnit (V : ValuationSubring (HE.Cl C)) {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p)
    (h0 : x ≠ 0) : V.valuation x = 1 := by
  refine le_antisymm (kV V hx) ?_
  have h1 := kV V (ConstantMapPowerRelations.invMem hx)
  rw [map_inv₀] at h1
  have hx0 : V.valuation x ≠ 0 := by simpa using h0
  by_contra h
  have hlt : V.valuation x < 1 := lt_of_not_ge h
  have : 1 < (V.valuation x)⁻¹ := one_lt_inv₀ (zero_lt_iff.mpr hx0) |>.mpr hlt
  exact absurd h1 (not_le.mpr this)

end ConstantPowerLemmas
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantPowerLemmas

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C]

theorem notInvMem (V : ValuationSubring (HE.Cl C)) {y : HE.Cl C} (hy : V.valuation y < 1)
    (h0 : y ≠ 0) : y⁻¹ ∉ V := by
  intro h
  rw [← V.valuation_le_one_iff, map_inv₀] at h
  have hx0 : V.valuation y ≠ 0 := by simpa using h0
  have : 1 < (V.valuation y)⁻¹ := (one_lt_inv₀ (zero_lt_iff.mpr hx0)).mpr hy
  exact absurd h (not_le.mpr this)

theorem inertTop {g : HE.GK C} (hg : HE.InertAt g ⊤) : g = 1 := by
  ext a
  by_contra h
  have h0 : g a - a ≠ 0 := sub_ne_zero.mpr h
  exact notInvMem ⊤ (hg.2 a (ValuationSubring.mem_top _)) h0 (ValuationSubring.mem_top _)

theorem inertK [CharP (HE.Cl C) p] {g : HE.GK C} {V : ValuationSubring (HE.Cl C)} (hg : HE.InertAt g V)
    {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) : g x = x := by
  by_contra h
  have h0 : g x - x ≠ 0 := sub_ne_zero.mpr h
  have hd := kSubG (kMap hx g) hx
  have h1 := kUnit V hd h0
  have h2 := hg.2 x (kMem V hx)
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem powValOne {V : ValuationSubring (HE.Cl C)} {w : HE.Cl C} {n : ℕ} (hn : 0 < n)
    (h : V.valuation w ^ n = 1) : V.valuation w = 1 := by
  rcases lt_trichotomy (V.valuation w) 1 with h1 | h1 | h1
  · have := pow_lt_one' h1 (by omega : n ≠ 0)
    rw [h] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := one_lt_pow' h1 (by omega : n ≠ 0)
    rw [h] at this; exact absurd this (lt_irrefl _)

theorem inertia_fixes_root_of_unit [CharP (HE.Cl C) p] {g : HE.GK C} {V : ValuationSubring (HE.Cl C)} (hg : HE.InertAt g V)
    {h : HE.Cl C} (hv : V.valuation h = 1) (hgh : g h = h) {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    {w : HE.Cl C} (hw : w ^ n = h) : g w = w := by
  have hh0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hw0 : w ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hw; exact hh0 hw.symm
  have hwv : V.valuation w = 1 := powValOne hn (by rw [← map_pow, hw, hv])
  have hwm : w ∈ V := (V.valuation_le_one_iff w).1 hwv.le
  set ρ := g w / w with hρ
  have hρn : ρ ^ n = 1 := by
    rw [hρ, div_pow, ← map_pow, hw, hgh, div_self hh0]
  have hρk : ρ ∈ HE.kSet (K := C) p := ConstantMapPowerRelations.memOfRoot hn hpn hρn
  have e : g w - w = (ρ - 1) * w := by rw [hρ, sub_mul, div_mul_cancel₀ _ hw0, one_mul]
  have h2 := hg.2 w hwm
  rw [e, map_mul, hwv, mul_one] at h2
  by_contra hne
  have h0 : ρ - 1 ≠ 0 := by
    intro h0
    apply hne
    have : ρ = 1 := sub_eq_zero.mp h0
    rw [hρ, div_eq_one_iff_eq hw0] at this
    exact this
  rw [kUnit V (kSubG hρk kOne) h0] at h2
  exact lt_irrefl _ h2

end ConstantPowerLemmas
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantPowerLemmas

variable {p : ℕ} [Fact p.Prime] {C D : Type} [Field C] [Field D]

theorem jZero {j : HE.Cl C → HE.Cl D}
    (hm : ∀ x ∈ HE.kSet (K := C) p, ∀ y ∈ HE.kSet (K := C) p, j (x + y) = j x + j y ∧ j (x * y) = j x * j y) :
    j 0 = 0 := by
  have h := (hm 0 ConstantMapPowerRelations.zeroMem 0 ConstantMapPowerRelations.zeroMem).1
  simp only [add_zero] at h
  have := congrArg (fun t => t - j 0) h
  simpa using this.symm

theorem jOne {j : HE.Cl C → HE.Cl D} (hb : Set.BijOn j (HE.kSet (K := C) p) (HE.kSet (K := D) p))
    (hm : ∀ x ∈ HE.kSet (K := C) p, ∀ y ∈ HE.kSet (K := C) p, j (x + y) = j x + j y ∧ j (x * y) = j x * j y) :
    j 1 = 1 := by
  have h := (hm 1 kOne 1 kOne).2
  rw [mul_one] at h
  have h0 : j 1 ≠ 0 := by
    intro h0
    have := hb.injOn kOne ConstantMapPowerRelations.zeroMem (h0.trans (jZero hm).symm)
    exact one_ne_zero this
  have := congrArg (· * (j 1)⁻¹) h
  simp only [mul_assoc, mul_inv_cancel₀ h0, mul_one] at this
  exact this.symm

theorem constIso {j : HE.Cl C → HE.Cl D} (hb : Set.BijOn j (HE.kSet (K := C) p) (HE.kSet (K := D) p))
    (hm : ∀ x ∈ HE.kSet (K := C) p, ∀ y ∈ HE.kSet (K := C) p, j (x + y) = j x + j y ∧ j (x * y) = j x * j y) :
    HE.ConstIso p j := ⟨hb, jOne hb hm, hm⟩

theorem jPow {j : HE.Cl C → HE.Cl D} (hj : HE.ConstIso p j) {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p)
    (i : ℕ) : j (x ^ i) = j x ^ i := by
  induction i with
  | zero => simpa using hj.2.1
  | succ i ih => rw [pow_succ, (hj.2.2 _ (kPow hx i) _ hx).2, ih, pow_succ]

theorem kZpow {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p) (z : ℤ) : x ^ z ∈ HE.kSet (K := C) p := by
  cases z with
  | ofNat n => simpa using kPow hx n
  | negSucc n => simpa using ConstantMapPowerRelations.invMem (kPow hx (n + 1))

theorem jZpow {j : HE.Cl C → HE.Cl D} (hj : HE.ConstIso p j) {x : HE.Cl C} (hx : x ∈ HE.kSet (K := C) p)
    (z : ℤ) : j (x ^ z) = j x ^ z := by
  cases z with
  | ofNat n => simpa using jPow hj hx n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ConstantMapPowerRelations.jInv hj (kPow hx (n + 1)), jPow hj hx]

theorem powGlue {j1 j2 : HE.Cl C → HE.Cl D} (h1 : HE.ConstIso p j1) (h2 : HE.ConstIso p j2) (A B : ℤ)
    (hyp : ∀ r : ℕ, r.Prime → r ≠ p → ∀ k : ℕ, ∃ et ∈ HE.kSet (K := C) p,
      (∀ x ∈ HE.kSet (K := C) p, x ^ (r ^ k) = 1 → ∃ i : ℕ, x = et ^ i) ∧ j1 et ^ A = j2 et ^ B) :
    ∀ x ∈ HE.kSet (K := C) p, x ≠ 0 → j1 x ^ A = j2 x ^ B := by
  have Pmul : ∀ x ∈ HE.kSet (K := C) p, ∀ y ∈ HE.kSet (K := C) p, j1 x ^ A = j2 x ^ B →
      j1 y ^ A = j2 y ^ B → j1 (x * y) ^ A = j2 (x * y) ^ B := by
    intro x hx y hy ex ey
    rw [(h1.2.2 x hx y hy).2, (h2.2.2 x hx y hy).2, mul_zpow, mul_zpow, ex, ey]
  have Pz : ∀ x ∈ HE.kSet (K := C) p, j1 x ^ A = j2 x ^ B → ∀ z : ℤ,
      j1 (x ^ z) ^ A = j2 (x ^ z) ^ B := by
    intro x hx ex z
    rw [jZpow h1 hx, jZpow h2 hx, ← zpow_mul, ← zpow_mul, mul_comm z A, mul_comm z B, zpow_mul,
      zpow_mul, ex]
  have Q : ∀ n : ℕ, ¬ p ∣ n → ∀ x ∈ HE.kSet (K := C) p, x ^ n = 1 → j1 x ^ A = j2 x ^ B := by
    intro n
    induction n using Nat.recOnPrimeCoprime with
    | zero => intro h; exact absurd (dvd_zero p) h
    | prime_pow r k hr =>
      intro hpn x hx hxn
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp only [pow_zero, pow_one] at hxn
        subst hxn
        rw [h1.2.1, h2.2.1, one_zpow, one_zpow]
      · have hrp : r ≠ p := by
          rintro rfl
          exact hpn (dvd_pow_self r (by omega))
        obtain ⟨et, het, hgen, hrel⟩ := hyp r hr hrp k
        obtain ⟨i, rfl⟩ := hgen x hx hxn
        have := Pz et het hrel i
        simpa using this
    | coprime a b ha hb hab iha ihb =>
      intro hpn x hx hxn
      have hpa : ¬ p ∣ a := fun h => hpn (dvd_mul_of_dvd_left h b)
      have hpb : ¬ p ∣ b := fun h => hpn (dvd_mul_of_dvd_right h a)
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, zero_pow (by positivity)] at hxn; exact zero_ne_one hxn
      have ea := iha hpa (x ^ b) (kPow hx b) (by rw [← pow_mul, mul_comm, hxn])
      have eb := ihb hpb (x ^ a) (kPow hx a) (by rw [← pow_mul, hxn])
      have hg : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
      rw [hab, Nat.cast_one] at hg
      have ex : x = (x ^ a) ^ (Nat.gcdA a b) * (x ^ b) ^ (Nat.gcdB a b) := by
        rw [← zpow_natCast, ← zpow_natCast x b, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx0, ← hg, zpow_one]
      rw [ex]
      exact Pmul _ (kZpow (kPow hx a) _) _ (kZpow (kPow hx b) _) (Pz _ (kPow hx a) eb _)
        (Pz _ (kPow hx b) ea _)
  intro x hx hx0
  obtain ⟨m, hm, hxm⟩ := hx
  have hp1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine Q (p ^ m - 1) ?_ x ⟨m, hm, hxm⟩ ?_
  · intro h
    have h2 : p ∣ p ^ m := dvd_pow_self p (by omega)
    have h3 : p ∣ p ^ m - (p ^ m - 1) := Nat.dvd_sub h2 h
    rw [Nat.sub_sub_self hp1] at h3
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp h3)
  · have e : x ^ (p ^ m - 1) * x = x * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, hxm, mul_one]
    rw [mul_comm x 1] at e
    exact mul_right_cancel₀ hx0 e

end ConstantPowerLemmas
end G
end PadicSections
