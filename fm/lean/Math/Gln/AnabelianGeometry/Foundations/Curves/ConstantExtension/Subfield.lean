import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Ramification.Tame
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Invariance
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLifting.Main
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.ValuationSubrings

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

theorem valuation_map_eq_of_comap_valuation_eq {A B : Type} [Field A] [Field B] (f : A →+* B) (w : ValuationSubring B)
    {a b : A} (h : (w.comap f).valuation a = (w.comap f).valuation b) :
    w.valuation (f a) = w.valuation (f b) := by
  by_cases hb : b = 0
  · rw [hb, map_zero, Valuation.zero_iff] at h
    rw [h, hb]
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, map_zero, eq_comm, Valuation.zero_iff] at h
    exact hb h
  have hvb' : (w.comap f).valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : (w.comap f).valuation (a / b) = 1 := by rw [map_div₀, h, div_self hvb']
  have h2 : (w.comap f).valuation (b / a) = 1 := by rw [map_div₀, h, div_self hvb']
  have m1 : a / b ∈ w.comap f := ((w.comap f).valuation_le_one_iff _).1 (le_of_eq h1)
  have m2 : b / a ∈ w.comap f := ((w.comap f).valuation_le_one_iff _).1 (le_of_eq h2)
  have n1 := (w.valuation_le_one_iff _).2 (show f (a / b) ∈ w from m1)
  have n2 := (w.valuation_le_one_iff _).2 (show f (b / a) ∈ w from m2)
  rw [map_div₀, map_div₀] at n1 n2
  have hvb : w.valuation (f b) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero f).2 hb)
  have hva : w.valuation (f a) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero f).2 ha)
  apply le_antisymm
  · calc w.valuation (f a) = w.valuation (f a) / w.valuation (f b) * w.valuation (f b) :=
          (div_mul_cancel₀ _ hvb).symm
      _ ≤ 1 * w.valuation (f b) := by gcongr
      _ = w.valuation (f b) := one_mul _
  · calc w.valuation (f b) = w.valuation (f b) / w.valuation (f a) * w.valuation (f a) :=
          (div_mul_cancel₀ _ hva).symm
      _ ≤ 1 * w.valuation (f a) := by gcongr
      _ = w.valuation (f a) := one_mul _

theorem constant_mem_valuationSubring {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
    (w : ValuationSubring (HE.Cl K)) (c : kF (K := K) p) : (c : HE.Cl K) ∈ w := by
  by_cases h0 : (c : HE.Cl K) = 0
  · rw [h0]; exact w.zero_mem
  · rw [← w.valuation_le_one_iff, HE.valuation_of_mem_kSet p w ((CcHypTwoB.mem_closureConstants (K := K) p).1 c.2) h0]

theorem mem_tower_of_mem_adjoinOverConstants {K : Type} [Field K] (p : ℕ) (X : Cv K) {x : HE.Cl K}
    (hx : x ∈ AdjoinOverConstants p X ∅) : x ∈ ConstantFieldCompositum₄ p X := by
  have hle : (AdjoinOverConstants p X ∅).toSubfield ≤ ConstantFieldCompositum₄ p X := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.2
    rintro y (⟨c, rfl⟩ | hy | hy)
    · exact Subfield.closure_mono Set.subset_union_right c.2
    · exact absurd hy (Set.notMem_empty _)
    · exact Subfield.subset_closure (Or.inl hy)
  exact hle hx
