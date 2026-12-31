import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.LFunctionRationality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.TwoByTwoEigenvalues

noncomputable section

namespace PadicSections
namespace G
namespace PlaceBelowFiniteField

theorem below_ne_top {K : Type} [Field K] (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    HE.below w ≠ ⊤ := by
  intro h
  apply hw
  refine valuationSubring_eq_top_of_algebraMap_mem w fun y => ?_
  have : y ∈ HE.below w := by rw [h]; exact ValuationSubring.mem_top _
  exact this

theorem mem_of_pow_eq_self {K : Type} [Field K] (V : ValuationSubring K) (x : K) (n : ℕ)
    (hn : 2 ≤ n) (h : x ^ n = x) : x ∈ V := by
  by_cases h0 : x = 0
  · rw [h0]; exact V.zero_mem
  rcases V.mem_or_inv_mem x with hx | hx
  · exact hx
  have e1 : x * x ^ (n - 2) = 1 := by
    apply mul_right_cancel₀ h0
    have : x * x ^ (n - 2) * x = x ^ (n - 2 + 2) := by ring
    rw [this, Nat.sub_add_cancel hn, h, one_mul]
  have e : x = (x⁻¹) ^ (n - 2) := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left e1
  rw [e]
  exact V.pow_mem hx _

theorem card_ne_zero_of_frob {K : Type} [Field K] (w : ValuationSubring (HE.Cl K)) (g : HE.GK K)
    (hg : HE.FrobAt g w) : Nat.card (IsLocalRing.ResidueField (HE.below w)) ≠ 0 := by
  intro hQ
  have h := hg.2 0 w.zero_mem
  rw [hQ, pow_zero, map_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at h
  exact lt_irrefl _ h

theorem one_le_residueDegree_below {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : HE.FrobAt g w) :
    1 ≤ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w) := by
  have hQ := card_ne_zero_of_frob w g hg
  haveI : Finite (IsLocalRing.ResidueField (HE.below w)) := Nat.finite_of_card_ne_zero hQ
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have hmem : ∀ c : ka, algebraMap ka K c ∈ HE.below w := by
    intro c
    haveI := Fintype.ofFinite ka
    refine mem_of_pow_eq_self _ _ (Nat.card ka) hq ?_
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  let f0 : ka →+* HE.below w := (algebraMap ka K).codRestrict (HE.below w).toSubring hmem
  let f : ka →+* IsLocalRing.ResidueField (HE.below w) := (IsLocalRing.residue (HE.below w)).comp f0
  have hle : Nat.card ka ≤ Nat.card (IsLocalRing.ResidueField (HE.below w)) :=
    Nat.card_le_card_of_injective f f.injective
  unfold EigenvalueRatioUnit.placeDegreeLog
  exact Nat.log_pos hq hle

theorem tau_eq_of_below {K E : Type} [Field K] [Field E] [TopologicalSpace E]
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (hW : HE.Unram W)
    (w w' : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) (hb : HE.below w' = HE.below w)
    (g g' : HE.GK K) (hg : HE.FrobAt g w) (hg' : HE.FrobAt g' w') :
    HE.tau W g' = HE.tau W g := by
  obtain ⟨σ, hσ⟩ := InfinitelyManyPlacesLemmas.conj w w' hb.symm
  have hfa : HE.FrobAt (σ⁻¹ * g' * σ) w := frobAt_conj_of_frobAt_act σ g' w (by rw [hσ]; exact hg')
  have hin := inertAt_mul_inv_of_valuation_sub_pow_lt_one hfa.1 hg.1 _ hfa.2 hg.2
  have h1 : W ((σ⁻¹ * g' * σ) * g⁻¹) = 1 := hW.2 w hw _ hin
  have h2 : W g = W (σ⁻¹ * g' * σ) := by
    rw [map_mul W _ g⁻¹, map_inv, mul_inv_eq_one] at h1
    exact h1.symm
  unfold HE.tau
  rw [h2, map_mul, map_mul, map_inv]
  exact (TwoByTwoEigenvalues.tau_conj (W σ) (W g')).symm

end PlaceBelowFiniteField
end G
end PadicSections
