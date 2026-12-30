import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.UnitIdealStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.FunctionWithOnePole

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem maximalIdeal_le_place_of_separation (hSep : RegularFunctionsSeparatePlaces) : MaximalIdealCentredAtPlace := by
  classical
  intro k F _ _ _ _ hF S hS0 m hm
  obtain ⟨-, -, -, -, hInf, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨B, hB⟩ := (LocalSubring.ofPrime (regularOffSubalgebra S).toSubring m).exists_le_valuationSubring
  obtain ⟨hLB, hloc⟩ := hB
  have hAB : ∀ x ∈ (regularOffSubalgebra S).toSubring, x ∈ B := fun x hx => hLB (LocalSubring.le_ofPrime (regularOffSubalgebra S).toSubring m hx)
  have hnu : ∀ r ∈ m, ¬ IsUnit (⟨(r : F), LocalSubring.le_ofPrime (regularOffSubalgebra S).toSubring m r.2⟩ :
      (LocalSubring.ofPrime (regularOffSubalgebra S).toSubring m).toSubring) := by
    intro r hr hu
    have e : (LocalSubring.ofPrimeEquiv (regularOffSubalgebra S).toSubring m) (algebraMap (regularOffSubalgebra S).toSubring (Localization.AtPrime m) r) =
        ⟨(r : F), LocalSubring.le_ofPrime (regularOffSubalgebra S).toSubring m r.2⟩ := by
      rw [AlgEquiv.commutes]; rfl
    rw [← e] at hu
    have hu2 := (MulEquiv.isUnit_map (LocalSubring.ofPrimeEquiv (regularOffSubalgebra S).toSubring m).toMulEquiv).1 hu
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m r).1 hu2) hr
  have hlt : ∀ r ∈ m, B.valuation (r : F) < 1 := by
    intro r hr
    have hle : B.valuation (r : F) ≤ 1 := (B.valuation_le_one_iff _).2 (hAB _ r.2)
    refine lt_of_le_of_ne hle fun h1 => hnu r hr ?_
    have hr0 : (r : F) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : (r : F)⁻¹ ∈ B := by
      rw [← B.valuation_le_one_iff, map_inv₀, h1, inv_one]
    apply isUnit_of_map_unit (Subring.inclusion hLB)
    exact IsUnit.of_mul_eq_one (⟨(r : F)⁻¹, hinv⟩ : B.toLocalSubring.toSubring)
      (Subtype.ext (mul_inv_cancel₀ hr0))
  obtain ⟨V0, hV0⟩ : ∃ V0, S V0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hS0 (Finsupp.ext h)
  obtain ⟨P1, hP1⟩ := Infinite.exists_notMem_finset S.support
  obtain ⟨P2, hP2⟩ := Infinite.exists_notMem_finset (insert P1 S.support)
  have hP1' : S P1 = 0 := Finsupp.notMem_support_iff.1 hP1
  have hP2' : S P2 = 0 := Finsupp.notMem_support_iff.1 fun h => hP2 (Finset.mem_insert_of_mem h)
  have h12 : P1 ≠ P2 := fun h => hP2 (h ▸ Finset.mem_insert_self _ _)
  have hBtop : B ≠ ⊤ := by
    intro hT
    have hbot : m = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      rw [Ideal.mem_bot]
      by_contra hr0
      have hr0' : (r : F) ≠ 0 := fun h => hr0 (Subtype.ext h)
      have h1 := hlt r hr
      have h2 : B.valuation (r : F)⁻¹ ≤ 1 :=
        (B.valuation_le_one_iff _).2 (hT ▸ ValuationSubring.mem_top _)
      rw [map_inv₀] at h2
      have hpos : 0 < B.valuation (r : F) := by
        rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hr0'
      have h3 : (1 : _) < (B.valuation (r : F))⁻¹ := (one_lt_inv₀ hpos).2 h1
      exact absurd h2 (not_le.2 h3)
    have hfield : IsField (regularOffSubalgebra S).toSubring := Ring.isField_iff_maximal_bot.2 (hbot ▸ hm)
    obtain ⟨y, hyR, hy2, hy1⟩ := hSep k F hF S V0 hV0 P1 P2 hP1' hP2' h12
    have hy0 : (⟨y, hyR⟩ : (regularOffSubalgebra S).toSubring) ≠ 0 := by
      intro h
      have : y = 0 := congrArg Subtype.val h
      apply hy1; rw [this, map_zero]; exact zero_lt_one
    obtain ⟨z, hz⟩ := hfield.mul_inv_cancel hy0
    have hzF : y * (z : F) = 1 := congrArg Subtype.val hz
    have hz2 : P2.1.valuation (z : F) ≤ 1 := (P2.1.valuation_le_one_iff _).2 (z.2 P2 hP2')
    have h4 : P2.1.valuation (y * (z : F)) < 1 := by
      rw [map_mul]
      have h5 : P2.1.valuation y * P2.1.valuation (z : F) ≤ P2.1.valuation y * 1 := by gcongr
      rw [mul_one] at h5
      exact lt_of_le_of_lt h5 hy2
    rw [hzF, map_one] at h4
    exact lt_irrefl _ h4
  let Bp : HPlace k F := ⟨B, fun c => hAB _ ((regularOffSubalgebra S).algebraMap_mem c), hBtop⟩
  refine ⟨Bp, ?_, fun r hr => hlt r hr⟩
  by_contra hSB
  obtain ⟨f, hf, hfV⟩ := absPowerPole_exists k F hF Bp
  have hfR : f ∈ regularOffSubalgebra S := fun V hV => by
    by_contra h
    apply hSB
    rw [← hfV V h]
    exact hV
  exact hf (hAB f hfR)

end G
end PadicSections
