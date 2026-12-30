import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.PlaceValuations

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFixesTameRoots

open HE

theorem valuation_natCast_eq_one_of_ne_zero {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] (w : ValuationSubring E)
    {n : ℕ} (hn : (n : E) ≠ 0) : w.valuation (n : E) = 1 := by
  have hp := (Fact.out : p.Prime)
  have ha : ((n : ZMod p)) ≠ 0 := by
    intro h; apply hn
    have := congrArg (ZMod.castHom (dvd_refl p) E) h
    simpa using this
  have h1 : (n : E) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) E) (ZMod.pow_card_sub_one_eq_one ha)
    simpa using this
  exact CoveringPlaceComap.valuation_eq_one_of_valuation_pow w (n := p - 1) (by have := hp.two_le; omega) hn (by rw [h1, map_one])

theorem fix_of_root {E : Type} [Field E] (w : ValuationSubring E) {y z : E} {n : ℕ}
    (hn1 : w.valuation (n : E) = 1) (hy : w.valuation y = 1) (hz : (z / y) ^ n = 1)
    (hlt : w.valuation (z - y) < 1) : z = y := by
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have hn0 : n ≠ 0 := by rintro rfl; rw [Nat.cast_zero, map_zero] at hn1; exact zero_ne_one hn1
  set ω := z / y with hω
  have hzω : z = ω * y := by rw [hω, div_mul_cancel₀ _ hy0]
  by_contra hne
  have hω1 : ω ≠ 1 := by intro h; apply hne; rw [hzω, h, one_mul]
  have hvω : w.valuation ω = 1 := by
    have hω0 : ω ≠ 0 := by intro h; rw [h, zero_pow hn0] at hz; exact zero_ne_one hz
    exact CoveringPlaceComap.valuation_eq_one_of_valuation_pow w hn0 hω0 (by rw [hz, map_one])
  have h1ω : w.valuation (ω - 1) < 1 := by
    have : ω - 1 = (z - y) / y := by rw [hzω]; field_simp
    rw [this, map_div₀, hy, div_one]; exact hlt
  have hgeom : ∑ i ∈ Finset.range n, ω ^ i = 0 := by
    have := geom_sum_mul ω n
    rw [hz, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hω1)
  have hnsum : (n : E) = ∑ i ∈ Finset.range n, (1 - ω ^ i) := by
    rw [Finset.sum_sub_distrib, hgeom, sub_zero]; simp
  have hterm : ∀ i ∈ Finset.range n, w.valuation (1 - ω ^ i) < 1 := by
    intro i _
    have : 1 - ω ^ i = -((∑ j ∈ Finset.range i, ω ^ j) * (ω - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    have hs : w.valuation (∑ j ∈ Finset.range i, ω ^ j) ≤ 1 := by
      apply Valuation.map_sum_le
      intro j _; rw [map_pow, hvω, one_pow]
    calc w.valuation (∑ j ∈ Finset.range i, ω ^ j) * w.valuation (ω - 1)
        ≤ 1 * w.valuation (ω - 1) := mul_le_mul' hs le_rfl
      _ = w.valuation (ω - 1) := one_mul _
      _ < 1 := h1ω
  have : w.valuation (n : E) < 1 := by
    rw [hnsum]; exact Valuation.map_sum_lt _ one_ne_zero hterm
  rw [hn1] at this; exact lt_irrefl _ this

theorem inert_mul {C : Type} [Field C] {g h : GK C} {w : ValuationSubring (Cl C)}
    (hg : InertAt g w) (hh : InertAt h w) : InertAt (g * h) w := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.1, hh.1]
  · rw [AlgEquiv.mul_apply]
    have hha : h a ∈ w := (hh.1 a).2 ha
    have : g (h a) - a = (g (h a) - h a) + (h a - a) := by ring
    rw [this]
    exact Valuation.map_add_lt _ (hg.2 _ hha) (hh.2 _ ha)

theorem inert_pow {C : Type} [Field C] {g : GK C} {w : ValuationSubring (Cl C)}
    (hg : InertAt g w) : ∀ n : ℕ, InertAt (g ^ n) w
  | 0 => ⟨fun a => by simp, fun a _ => by simp⟩
  | n + 1 => by rw [pow_succ]; exact inert_mul (inert_pow hg n) hg

theorem inert_fix {C : Type} [Field C] {g : GK C} {w : ValuationSubring (Cl C)}
    (hg : InertAt g w) {y : Cl C} {n : ℕ} (hn1 : w.valuation (n : Cl C) = 1)
    (hy : w.valuation y = 1) (hz : (g y / y) ^ n = 1) : g y = y :=
  fix_of_root w hn1 hy hz (hg.2 y (by rw [← w.valuation_le_one_iff, hy]))

theorem inert_const {C : Type} [Field C] (p : ℕ) [Fact p.Prime] [CharP (Cl C) p] {g : GK C}
    {w : ValuationSubring (Cl C)} (hg : InertAt g w) {c : Cl C} (hc : c ∈ kSet (K := C) p) :
    g c = c := by
  obtain ⟨n, hn, hcn⟩ := hc
  have hp := (Fact.out : p.Prime)
  by_cases hc0 : c = 0
  · rw [hc0, map_zero]
  have hpn : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hm : c ^ (p ^ n - 1) = 1 := by
    have : c ^ (p ^ n - 1) * c = c * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hcn, mul_one]
    rw [mul_comm] at this
    exact mul_left_cancel₀ hc0 this
  have hvc : w.valuation c = 1 :=
    CoveringPlaceComap.valuation_eq_one_of_valuation_pow w (n := p ^ n - 1) (by omega) hc0 (by rw [hm, map_one])
  have hcast : ((p ^ n - 1 : ℕ) : Cl C) = -1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]; simp
  refine inert_fix hg (n := p ^ n - 1) (by rw [hcast, Valuation.map_neg, map_one]) hvc ?_
  rw [div_pow, ← map_pow, hm, map_one, div_one]

end InertiaFixesTameRoots
end G
end PadicSections
