import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.PBasisJets
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.DiscreteOfBound
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.ValueGroupCosets
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.WeakApproximation
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Approximation
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Separation

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z PadicSections.H

theorem thetaSetProper_lemma1 (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (hF : IsFunField k F) : AllPlacesDiscrete k F := by
  have hDA := placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p) (finiteOverTranscendentalUnconditional_holds.{0} p)
    (valueCosetsBoundUnconditional_holds.{0} p) (discreteOfCosetBoundUnconditional_holds.{0} p)
  exact fun W => hDA k F Fact.out hF W

theorem thetaSetProper_lemma2 {k F : Type} [Field k] [Field F] [Algebra k F] (hd : AllPlacesDiscrete k F)
    (S : Finset (HPlace k F)) : ∃ t : F, ∀ V ∈ S, IsUnif V t := by
  classical
  have hd' := hd
  choose π hπ _ using hd'
  have hA := placeWeakApproximation_of_placeSeparation placeSeparation_holds
  have hex : ∀ V : HPlace k F, ∃ h : F, V.1.valuation (h - 1) < 1 ∧ ∀ W ∈ S, W ≠ V →
      ∀ i : S, ∀ t : F, IsUnif W t → W.1.valuation (h * π i) ≤ W.1.valuation t ^ 2 :=
    fun V => hA k F hd S V S (fun i => π i) 2
  choose h hh1 hh2 using hex
  refine ⟨∑ i ∈ S, h i * π i, fun V hV => ?_⟩
  have hπV := hπ V
  have hne : V.1.valuation (π V) ≠ 0 := valuation_uniformizer_ne_zero₅ V hπV
  have hpos : 0 < V.1.valuation (π V) := zero_lt_iff.2 hne
  have hsq : V.1.valuation (π V) ^ 2 < V.1.valuation (π V) := by
    rw [pow_two]; exact mul_lt_of_lt_one_right hpos hπV.1
  have key : V.1.valuation (∑ i ∈ S, h i * π i - π V) < V.1.valuation (π V) := by
    rw [← Finset.add_sum_erase S _ hV]
    have e : h V * π V + ∑ i ∈ S.erase V, h i * π i - π V =
        π V * (h V - 1) + ∑ i ∈ S.erase V, h i * π i := by ring
    rw [e]
    refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact mul_lt_of_lt_one_right hpos (hh1 V)
    · refine lt_of_le_of_lt (Valuation.map_sum_le _ fun i hi => ?_) hsq
      obtain ⟨hiV, hiS⟩ := Finset.mem_erase.1 hi
      exact hh2 i V hV (Ne.symm hiV) ⟨i, hiS⟩ (π V) hπV
  have hval : V.1.valuation (∑ i ∈ S, h i * π i) = V.1.valuation (π V) := by
    have e2 : ∑ i ∈ S, h i * π i = π V + (∑ i ∈ S, h i * π i - π V) := by ring
    rw [e2]; exact Valuation.map_add_eq_of_lt_left _ key
  exact ⟨hval ▸ hπV.1, fun a ha => hval ▸ hπV.2 a ha⟩

theorem hT_holds : ExistsSeparatingUniformizer := by
  intro k F _ _ _ _ p _ _ _ g hF _ hg1 B hB
  obtain ⟨t, ht⟩ := thetaSetProper_lemma2 (thetaSetProper_lemma1 k F p hF) B.support
  have hB0 : ∃ V, B V ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : B = 0 := Finsupp.ext hc
    have hd := hB.2.2.2.1
    rw [h0] at hd
    simp [HDiv.deg] at hd
    omega
  obtain ⟨V0, hV0⟩ := hB0
  refine ⟨t, dd_ne_of_isUnif hF (ht V0 (Finsupp.mem_support_iff.2 hV0)), fun V hV => ⟨0, ?_⟩⟩
  simpa using ht V (Finsupp.mem_support_iff.2 hV)

end G
end PadicSections
