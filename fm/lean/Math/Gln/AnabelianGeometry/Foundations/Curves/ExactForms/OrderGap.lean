import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.SeriesAndLogarithmicForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem mul_le_add_sub_one_of_lt {p : ℕ} (hp : 0 < p) {a e : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p)
    (h : (p : ℤ) * a ≤ e * (p : ℤ) + (j : ℤ)) : (p : ℤ) * a ≤ e * (p : ℤ) + ((j : ℤ) - 1) := by
  by_contra hc
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hj : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hjp' : (j : ℤ) < p := by exact_mod_cast hjp
  have heq : (p : ℤ) * (a - e) = j := by rw [mul_sub]; linarith
  rcases le_or_gt (a - e) 0 with hd | hd
  · nlinarith
  · nlinarith

theorem valuation_pthPower_mul_pow_pred_le {k F : Type} [Field k] [Field F] [Algebra k F] (hD : ValueZPowUniformizerOn k F)
    (V : HPlace k F) {t : F} (ht : IsUnif V t) {p : ℕ} (hp : 0 < p) (G : F) (a : ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjp : j < p)
    (hx : V.1.valuation (G ^ p * t ^ j) ≤ V.1.valuation t ^ ((p : ℤ) * a)) :
    V.1.valuation (G ^ p * t ^ (j - 1)) ≤ V.1.valuation t ^ ((p : ℤ) * a) := by
  by_cases hG : G = 0
  · simp [hG, zero_pow hp.ne']
  obtain ⟨e, he⟩ := hD V t ht G hG
  have hne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 hne
  have h1 := ht.1
  rw [map_mul, map_pow, map_pow, he, ← zpow_natCast (V.1.valuation t ^ e), ← zpow_mul,
    ← zpow_natCast (V.1.valuation t) j, ← zpow_add₀ hne] at hx
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 hx
  rw [map_mul, map_pow, map_pow, he, ← zpow_natCast (V.1.valuation t ^ e), ← zpow_mul,
    ← zpow_natCast (V.1.valuation t) (j - 1), ← zpow_add₀ hne]
  apply zpow_le_zpow_right_of_le_one₀ h0 h1.le
  push_cast [Nat.cast_sub hj1]
  exact mul_le_add_sub_one_of_lt hp hj1 hjp h2

theorem differential_pth_power_mul_pow {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (c t : F) (j : ℕ) :
    dd (k := k) (c ^ p * t ^ j) = (((j : F) * c) ^ p * t ^ (j - 1)) • dd (k := k) t := by
  have hfr : (j : F) ^ p = (j : F) := by
    have := map_natCast (frobenius F p) j
    rwa [frobenius_def] at this
  have hc : dd (k := k) (c ^ p) = 0 := differential_pow_char₃ c
  show KaehlerDifferential.D k F (c ^ p * t ^ j) = _
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  change _ + t ^ j • dd (k := k) (c ^ p) = _
  rw [hc, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul, mul_pow, hfr]
  congr 1
  ring

theorem exact_form_valuation_gap_holds (p : ℕ) : ExactFormValuationGap p := by
  intro k F _ _ _ hS V t g ht a h hdg hh
  obtain ⟨hac, hch, hp, -, hfun⟩ := hS
  have := hac
  have := hch
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hFr := PadicSections.K.frobenius_uniformizerPowersSpan_holds p k F hp hfun V t ht
  have hM := PadicSections.K.frobeniusTermOrderGe_holds p k F hp hfun V t ht
  have hD := PadicSections.K.valueZPowUniformizer_holds p k F hp hfun
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} p (PadicSections.K.frobeniusTermOrderGe_holds p) (PadicSections.K.infiniteOrderEqZero_holds p)
  have hDt := dUniformizerNeZeroImplication_holds.{0} p (PadicSections.K.frobenius_uniformizerPowersSpan_holds p) hDU k F hp hfun V t ht
  have hne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  obtain ⟨c, hc⟩ := hFr g
  let G : Fin p → F := fun j => ((j : ℕ) : F) * c j
  have hdg2 : dd (k := k) g = (∑ j : Fin p, G j ^ p * t ^ ((j : ℕ) - 1)) • dd (k := k) t := by
    show KaehlerDifferential.D k F g = _
    rw [hc, map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => differential_pth_power_mul_pow (c j) t j
  have hhe : h = ∑ j : Fin p, G j ^ p * t ^ ((j : ℕ) - 1) := smul_differential_left_cancel hDt (hdg.symm.trans hdg2)
  have hth : t * h = ∑ j : Fin p, G j ^ p * t ^ (j : ℕ) := by
    rw [hhe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · simp [G, h0, zero_pow hp.ne_zero]
    · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel h0]
  have hvth : V.1.valuation (t * h) ≤ V.1.valuation t ^ ((p : ℤ) * a) := by
    rw [map_mul]
    calc _ ≤ V.1.valuation t * V.1.valuation t ^ ((p : ℤ) * a - 1) := by gcongr
      _ = _ := by rw [← zpow_one_add₀ hne]; congr 1; ring
  have hterms := hM G ((p : ℤ) * a) (hth ▸ hvth)
  rw [hhe]
  apply Valuation.map_sum_le
  intro j _
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · simp [G, h0, zero_pow hp.ne_zero]
  · exact valuation_pthPower_mul_pow_pred_le hD V ht hp.pos (G j) a h0 j.2 (hterms j)

end G
end PadicSections
