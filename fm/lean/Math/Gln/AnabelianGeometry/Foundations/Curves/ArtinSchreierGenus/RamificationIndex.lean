import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.IntegralDenominator
noncomputable section
open Classical
namespace PadicSections.G.RamificationDivides
open PadicSections.B

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]

theorem ram_dvd {p : ℕ} (hp : p.Prime) (V : HPlace k F) (W : HPlace k L)
    (hW : W.1.comap (algebraMap F L) = V.1) (f : F) (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (t : F)
    (hft : V.1.valuation (f * t ^ n) = 1) (t' : L) (ht' : IsUnif W t') (e : ℕ)
    (he : W.1.valuation (algebraMap F L t) = W.1.valuation t' ^ e) (he0 : 0 < e)
    (z : L) (m : ℤ) (hm : W.1.valuation z = W.1.valuation t' ^ m)
    (hz : z ^ p - z = algebraMap F L f) :
    (p : ℤ) * m = -((e : ℤ) * n) ∧ p ∣ e := by
  have h0 : W.1.valuation t' ≠ 0 := Voc_unif_ne_zero W ht'
  have h1 : W.1.valuation t' < 1 := ht'.1
  have hanti := zpow_right_strictAnti₀ (zero_lt_iff.2 h0) h1
  have hf1 : W.1.valuation (algebraMap F L (f * t ^ n)) = 1 :=
    (PadicSections.G.IntegralClosureFractions.cmp_eq V.1 W.1 hW _).2 hft
  have hf : W.1.valuation (algebraMap F L f) = W.1.valuation t' ^ (-((e : ℤ) * n)) := by
    rw [map_mul, map_pow, map_mul, map_pow, he, ← pow_mul] at hf1
    rw [eq_inv_of_mul_eq_one_left hf1, zpow_neg,
      show ((e : ℤ) * n) = ((e * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hm0 : m < 0 := by
    by_contra hc
    push Not at hc
    have hz1 : W.1.valuation z ≤ 1 := by
      rw [hm, ← zpow_zero (W.1.valuation t')]; exact hanti.antitone hc
    have hzp : W.1.valuation (z ^ p - z) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hz1) hz1)
    rw [hz, hf] at hzp
    have : W.1.valuation t' ^ (0 : ℤ) < W.1.valuation t' ^ (-((e : ℤ) * n)) :=
      hanti (by have : (0 : ℤ) < (e : ℤ) * n := by positivity
                omega)
    rw [zpow_zero] at this
    exact absurd hzp (not_le.2 this)
  have hpz : W.1.valuation (z ^ p) = W.1.valuation t' ^ ((p : ℤ) * m) := by
    rw [map_pow, hm, ← zpow_natCast, ← zpow_mul, mul_comm]
  have hlt : W.1.valuation z < W.1.valuation (z ^ p) := by
    rw [hpz, hm]; apply hanti
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  have hsub : W.1.valuation (z ^ p - z) = W.1.valuation (z ^ p) := Valuation.map_sub_eq_of_lt_left _ hlt
  rw [hz, hf, hpz] at hsub
  have heq : (p : ℤ) * m = -((e : ℤ) * n) := (hanti.injective hsub).symm
  refine ⟨heq, ?_⟩
  have hd : (p : ℤ) ∣ ((e * n : ℕ) : ℤ) := ⟨-m, by push_cast; linarith⟩
  rw [Int.natCast_dvd_natCast] at hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · exact h
  · exact absurd h hpn

end PadicSections.G.RamificationDivides
