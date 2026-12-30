import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.ValuationSubrings

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringLocalisation

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem int_mem (w : ValuationSubring K) (a : 𝓞 K) : (a : K) ∈ w := by
  have h1 : IsIntegral ℤ (a : K) := RingOfIntegers.isIntegral_coe a
  have h2 : IsIntegral w (a : K) := h1.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := K)).mp h2
  rw [← hy]
  exact y.2

private def phi (w : ValuationSubring K) : 𝓞 K →+* w :=
  (algebraMap (𝓞 K) K).codRestrict w (fun a => int_mem w a)

private def pr (w : ValuationSubring K) : Ideal (𝓞 K) :=
  (IsLocalRing.maximalIdeal w).comap (phi w)

omit [NumberField K] in
private theorem mem_centerIdeal_iff_valuation_lt_one₂ (w : ValuationSubring K) (a : 𝓞 K) :
    a ∈ pr w ↔ w.valuation (a : K) < 1 := by
  unfold pr
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

private theorem val_one (w : ValuationSubring K) (a : 𝓞 K) (ha : a ∉ pr w) :
    w.valuation (a : K) = 1 := by
  rw [mem_centerIdeal_iff_valuation_lt_one₂] at ha
  exact le_antisymm ((w.valuation_le_one_iff _).mpr (int_mem w a)) (not_lt.mp ha)

private theorem centerIdeal_ne_bot (w : ValuationSubring K) (hw : w ≠ ⊤) : pr w ≠ ⊥ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb' : b ∉ pr w := by
    rw [h, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  rw [← w.valuation_le_one_iff, map_div₀]
  have e1 : w.valuation (algebraMap (𝓞 K) K b) = 1 := val_one w b hb'
  rw [e1, div_one, w.valuation_le_one_iff]
  exact int_mem w a

private def hv (w : ValuationSubring K) (hw : w ≠ ⊤) : HeightOneSpectrum (𝓞 K) where
  asIdeal := pr w
  isPrime := by unfold pr; infer_instance
  ne_bot := centerIdeal_ne_bot w hw

private theorem le_w (w : ValuationSubring K) (hw : w ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime K (hv w hw) ≤ w := by
  rintro x ⟨a, s, hs, rfl⟩
  have e1 : w.valuation (algebraMap (𝓞 K) K s) = 1 := val_one w s hs
  rw [← w.valuation_le_one_iff, map_mul, map_inv₀, e1, inv_one, mul_one, w.valuation_le_one_iff]
  exact int_mem w a

private theorem fin_at (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (HeightOneSpectrum.valuationSubringAtPrime K v)) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  show Finite (_ ⧸ IsLocalRing.maximalIdeal _)
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (HeightOneSpectrum.valuationSubringAtPrime K v)).toEquiv

theorem fin_res (w : ValuationSubring K) (hw : w ≠ ⊤) : Finite (IsLocalRing.ResidueField w) := by
  have h := ValuationSubring.eq_of_le_of_ne_top (hle := le_w w hw) (hTop := hw)
  rw [← h]
  exact fin_at _

end ValuationSubringLocalisation

theorem nrm_holds₄ : Nf0Nrm := by
  intro K _ _ u hu
  have hb : HE.below u ≠ ⊤ := comap_algebraMap_ne_top₂ hu
  have := ValuationSubringLocalisation.fin_res (HE.below u) hb
  show 2 ≤ Nat.card (IsLocalRing.ResidueField (HE.below u))
  exact Finite.one_lt_card

end G
end PadicSections
