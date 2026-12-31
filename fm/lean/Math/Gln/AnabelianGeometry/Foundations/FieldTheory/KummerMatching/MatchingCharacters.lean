import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield

noncomputable section

namespace PadicSections
namespace G
namespace KummerClassLinearFactors

open Polynomial

theorem root_of_unity_mem_constants {F : Type} [Field F] {p : ℕ} (hp : p.Prime) {z : HE.Cl F} {e : ℕ} (he : 0 < e)
    (hpe : ¬ p ∣ e) (hz : z ^ e = 1) : z ∈ HE.kSet (K := F) p := by
  have hc : Nat.Coprime p e := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpe
  have hm : p ^ Nat.totient e ≡ 1 [MOD e] := Nat.ModEq.pow_totient hc
  refine ⟨Nat.totient e, Nat.totient_pos.mpr he, ?_⟩
  have h1 : 1 ≤ p ^ Nat.totient e := Nat.one_le_pow _ _ hp.pos
  obtain ⟨t, ht⟩ : e ∣ p ^ Nat.totient e - 1 := (Nat.modEq_iff_dvd' h1).mp hm.symm
  have : p ^ Nat.totient e = 1 + e * t := by omega
  rw [this, pow_add, pow_one, pow_mul, hz, one_pow, mul_one]

theorem root_of_pow {F : Type} [Field F] {p : ℕ} (hp : p.Prime) {u v : HE.Cl F}
    (hu : u ∈ HE.kSet (K := F) p) (hu0 : u ≠ 0) {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N)
    (hv : v ^ N = u) : v ∈ HE.kSet (K := F) p := by
  obtain ⟨n, hn, hun⟩ := hu
  have hq : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hu1 : u ^ (p ^ n - 1) = 1 := by
    have : u * u ^ (p ^ n - 1) = u * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), hun]
    exact mul_left_cancel₀ hu0 this
  refine root_of_unity_mem_constants hp (e := N * (p ^ n - 1)) (Nat.mul_pos hN (by omega)) ?_ ?_
  · intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact hpN h
    · have h2 : p ∣ p ^ n - (p ^ n - 1) := Nat.dvd_sub (dvd_pow_self p (by omega)) h
      rw [show p ^ n - (p ^ n - 1) = 1 by omega] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  · rw [pow_mul, hv, hu1]

theorem cX_not_mem_kSet {p : ℕ} [hp : Fact p.Prime] : HE.cX p ∉ HE.kSet (K := RatFunc (ZMod p)) p := by
  rintro ⟨n, hn, h⟩
  have hq : 2 ≤ p ^ n := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  unfold HE.cX at h
  rw [← map_pow] at h
  have h1 := (algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)).injective h
  rw [← RatFunc.algebraMap_X, ← map_pow] at h1
  have h2 := RatFunc.algebraMap_injective (K := ZMod p) h1
  have h3 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 1) h2
  simp only [Polynomial.coeff_X_pow, Polynomial.coeff_X_one] at h3
  rw [if_neg (by omega)] at h3
  exact zero_ne_one h3

def Good {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (j : HE.RatFuncZModClosure p → HE.Cl K) (x : HE.RatFuncZModGaloisGroup p) (g : HE.GK K)
    (u : HE.RatFuncZModClosure p) (u' : HE.Cl K) : Prop :=
  u ≠ 0 ∧ u' ≠ 0 ∧ x u = u ∧ g u' = u' ∧ ∀ N : ℕ, 0 < N → ¬ p ∣ N → ∀ (v : HE.RatFuncZModClosure p) (v' : HE.Cl K),
    v ^ N = u → v' ^ N = u' → j (x v / v) = g v' / v'

theorem ne_of_pow {L : Type} [Field L] {u v : L} {N : ℕ} (hN : 0 < N) (hu : u ≠ 0) (hv : v ^ N = u) :
    v ≠ 0 := by
  rintro rfl
  rw [zero_pow hN.ne'] at hv
  exact hu hv.symm


section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {j : HE.RatFuncZModClosure p → HE.Cl K} {x : HE.RatFuncZModGaloisGroup p} {g : HE.GK K}

local notation "k1" => HE.kSet (K := RatFunc (ZMod p)) p
local notation "k2" => HE.kSet (K := K) p

include hp in
theorem good_mul (hjm : ∀ a ∈ k1, ∀ b ∈ k1, j (a * b) = j a * j b)
    {u1 u2 : HE.RatFuncZModClosure p} {u1' u2' : HE.Cl K} (h1 : Good j x g u1 u1') (h2 : Good j x g u2 u2') :
    Good j x g (u1 * u2) (u1' * u2') := by
  obtain ⟨h10, h10', hx1, hg1, hk1⟩ := h1
  obtain ⟨h20, h20', hx2, hg2, hk2⟩ := h2
  refine ⟨mul_ne_zero h10 h20, mul_ne_zero h10' h20', by rw [map_mul, hx1, hx2],
    by rw [map_mul, hg1, hg2], ?_⟩
  intro N hN hpN v v' hv hv'
  obtain ⟨v1, hv1⟩ := IsAlgClosed.exists_pow_nat_eq u1 hN
  obtain ⟨v1', hv1'⟩ := IsAlgClosed.exists_pow_nat_eq u1' hN
  have hv10 := ne_of_pow hN h10 hv1
  have hv10' := ne_of_pow hN h10' hv1'
  have e2 : (v / v1) ^ N = u2 := by rw [div_pow, hv, hv1, mul_div_cancel_left₀ _ h10]
  have e2' : (v' / v1') ^ N = u2' := by rw [div_pow, hv', hv1', mul_div_cancel_left₀ _ h10']
  have r1 := hk1 N hN hpN v1 v1' hv1 hv1'
  have r2 := hk2 N hN hpN (v / v1) (v' / v1') e2 e2'
  have hxv1 : x v1 ≠ 0 := (map_ne_zero x).2 hv10
  have hgv1 : g v1' ≠ 0 := (map_ne_zero g).2 hv10'
  have split : x v / v = (x v1 / v1) * (x (v / v1) / (v / v1)) := by
    have hv0 := ne_of_pow hN (mul_ne_zero h10 h20) hv
    rw [map_div₀]
    field_simp
  have split' : g v' / v' = (g v1' / v1') * (g (v' / v1') / (v' / v1')) := by
    have hv0' := ne_of_pow hN (mul_ne_zero h10' h20') hv'
    rw [map_div₀]
    field_simp
  have m1 : x v1 / v1 ∈ k1 := root_of_unity_mem_constants hp.out hN hpN (by
    rw [div_pow, ← map_pow, hv1, hx1, div_self h10])
  have m2 : x (v / v1) / (v / v1) ∈ k1 := root_of_unity_mem_constants hp.out hN hpN (by
    rw [div_pow, ← map_pow, e2, hx2, div_self h20])
  rw [split, split', hjm _ m1 _ m2, r1, r2]

include hp in
theorem good_inv (hji : ∀ a ∈ k1, a ≠ 0 → j a⁻¹ = (j a)⁻¹) {u : HE.RatFuncZModClosure p} {u' : HE.Cl K}
    (h : Good j x g u u') : Good j x g u⁻¹ u'⁻¹ := by
  obtain ⟨h0, h0', hx, hg, hk⟩ := h
  refine ⟨inv_ne_zero h0, inv_ne_zero h0', by rw [map_inv₀, hx], by rw [map_inv₀, hg], ?_⟩
  intro N hN hpN v v' hv hv'
  have hv0 := ne_of_pow hN (inv_ne_zero h0) hv
  have e : v⁻¹ ^ N = u := by rw [inv_pow, hv, inv_inv]
  have e' : v'⁻¹ ^ N = u' := by rw [inv_pow, hv', inv_inv]
  have r := hk N hN hpN v⁻¹ v'⁻¹ e e'
  have hxv : x v ≠ 0 := (map_ne_zero x).2 hv0
  have m : x v / v ∈ k1 := root_of_unity_mem_constants hp.out hN hpN (by
    rw [div_pow, ← map_pow, hv, map_inv₀, hx, div_self (inv_ne_zero h0)])
  have q1 : x v⁻¹ / v⁻¹ = (x v / v)⁻¹ := by rw [map_inv₀, inv_div_inv, inv_div]
  have q2 : g v'⁻¹ / v'⁻¹ = (g v' / v')⁻¹ := by rw [map_inv₀, inv_div_inv, inv_div]
  rw [q1, q2, hji _ m (div_ne_zero hxv hv0)] at r
  exact inv_injective r

include hp in
theorem good_const (hjB : Set.BijOn j k1 k2) (hj0 : j 0 = 0) (hj1 : j 1 = 1)
    (hx0 : ∀ c ∈ k1, x c = c) (hg0 : ∀ c ∈ k2, g c = c) {a : HE.RatFuncZModClosure p} (ha : a ∈ k1)
    (ha0 : a ≠ 0) : Good j x g a (j a) := by
  have hz : (0 : HE.RatFuncZModClosure p) ∈ k1 := ⟨1, le_rfl, by rw [pow_one, zero_pow hp.out.ne_zero]⟩
  have hja : j a ≠ 0 := fun h => ha0 (hjB.injOn ha hz (h.trans hj0.symm))
  have hjak := hjB.mapsTo ha
  refine ⟨ha0, hja, hx0 a ha, hg0 _ hjak, ?_⟩
  intro N hN hpN v v' hv hv'
  have hvk := root_of_pow hp.out ha ha0 hN hpN hv
  have hvk' := root_of_pow hp.out hjak hja hN hpN hv'
  rw [hx0 v hvk, hg0 v' hvk', div_self (ne_of_pow hN ha0 hv), div_self (ne_of_pow hN hja hv'), hj1]

include hp in
theorem good_lin {y : HE.Cl K} (hy : y ∉ k2) (hgy : g y = y) (hjB : Set.BijOn j k1 k2)
    (hx0 : ∀ c ∈ k1, x c = c) (hg0 : ∀ c ∈ k2, g c = c)
    (hK : ∀ c ∈ k1, ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K),
        w ^ n = HE.ratFuncVariableInClosure (F := ZMod p) - c → w' ^ n = y - j c → j (x w / w) = g w' / w')
    {c : HE.RatFuncZModClosure p} (hc : c ∈ k1) : Good j x g (HE.cX p - c) (y - j c) := by
  refine ⟨sub_ne_zero.2 (fun h => cX_not_mem_kSet (by rw [h]; exact hc)),
    sub_ne_zero.2 (fun h => hy (by rw [h]; exact hjB.mapsTo hc)), ?_, ?_, ?_⟩
  · rw [map_sub, hx0 c hc]; congr 1; unfold HE.cX; exact x.commutes _
  · rw [map_sub, hgy, hg0 _ (hjB.mapsTo hc)]
  · intro N hN hpN v v' hv hv'
    exact hK c hc N hN hpN v v' hv hv'

end

end KummerClassLinearFactors
end G
end PadicSections
