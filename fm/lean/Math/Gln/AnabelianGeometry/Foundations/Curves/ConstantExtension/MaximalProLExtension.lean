import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

theorem exists_constant_pow_card_pow_eq_self (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (c : closureConstantSubfield ka K) : ∃ n : ℕ, 1 ≤ n ∧ (c : AlgebraicClosure K) ^ (Nat.card ka ^ n) = c := by
  have := charP_algebraicClosure_ringChar (ka := ka) (K := K)
  have h : closureConstantSubfield ka K ≤ cSub ka (AlgebraicClosure K) := Subfield.closure_le.2 (fun x hx => hx)
  exact h c.2

theorem constant_mem_valuationSubring_extension (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)) (W : ValuationSubring E)
    (c : closureConstantSubfield ka K) :
    letI := constantExtensionAlgebra ka K
    algebraMap (ConstantFieldCompositum₃ ka K) E (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c) ∈ W := by
  letI := constantExtensionAlgebra ka K
  obtain ⟨n, hn, hc⟩ := exists_constant_pow_card_pow_eq_self ka K c
  refine mem_valSub W (N := Nat.card ka ^ n) ?_ ?_
  · have h1 := one_lt_card ka
    calc 2 ≤ Nat.card ka := h1
      _ ≤ Nat.card ka ^ n := Nat.le_self_pow (by omega) _
  · apply Subtype.ext
    rw [IntermediateField.coe_pow]
    exact hc

theorem constExtPlaces_over (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (S : Finset (HPlace ka K)) (E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K))
    (W : ValuationSubring E) :
    letI := constantExtensionAlgebra ka K
    hcOverS E S W ↔ twOverSet (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (constantExtensionPlacesOver ka K S) E W := by
  letI := constantExtensionAlgebra ka K
  have ht : algebraMap K E = (algebraMap (ConstantFieldCompositum₃ ka K) E).comp (algebraMap K (ConstantFieldCompositum₃ ka K)) :=
    IsScalarTower.algebraMap_eq _ _ _
  constructor
  · rintro ⟨V₀, hV₀, hW⟩
    have hne : W.comap (algebraMap (ConstantFieldCompositum₃ ka K) E) ≠ ⊤ := by
      intro h
      apply V₀.2.2
      rw [← hW, ht, ← ValuationSubring.comap_comap, h]
      rfl
    refine ⟨⟨W.comap (algebraMap (ConstantFieldCompositum₃ ka K) E), fun c => constant_mem_valuationSubring_extension ka K E W c, hne⟩,
      ⟨V₀, hV₀, ?_⟩, rfl⟩
    show (W.comap (algebraMap (ConstantFieldCompositum₃ ka K) E)).comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V₀.1
    rw [ValuationSubring.comap_comap, ← ht, hW]
  · rintro ⟨V, ⟨V₀, hV₀, hV⟩, hW⟩
    refine ⟨V₀, hV₀, ?_⟩
    rw [ht, ← ValuationSubring.comap_comap, hW, hV]

end G
end PadicSections

end

namespace PadicSections
namespace G

open B

theorem constExtPlaces_unram (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (S : Finset (HPlace ka K)) (E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)) :
    letI := constantExtensionAlgebra ka K
    hcUnramOff ka K S E ↔ twUnramOff (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) (constantExtensionPlacesOver ka K S) E := by
  letI := constantExtensionAlgebra ka K
  constructor
  · intro h W hW _ hn
    exact h W hW (fun ho => hn ((constExtPlaces_over ka K S E W).1 ho))
  · intro h W hW hn
    exact h W hW (constant_mem_valuationSubring_extension ka K E W) (fun ho => hn ((constExtPlaces_over ka K S E W).2 ho))

theorem hcProL_eq (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (HPlace ka K)) :
    letI := constantExtensionAlgebra ka K
    hcProL ka K l S = twT (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) l (constantExtensionPlacesOver ka K S) := by
  letI := constantExtensionAlgebra ka K
  unfold hcProL twT
  apply le_antisymm
  · exact iSup_le fun E => le_iSup_of_le (ι := {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧ (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧
        twUnramOff (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) (constantExtensionPlacesOver ka K S) E})
      ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, (constExtPlaces_unram ka K S E.1).1 E.2.2.2.2⟩ le_rfl
  · exact iSup_le fun E => le_iSup_of_le (ι := {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧ (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧
        hcUnramOff ka K S E})
      ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, (constExtPlaces_unram ka K S E.1).2 E.2.2.2.2⟩ le_rfl

end G
end PadicSections
