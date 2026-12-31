import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.AbstractCase
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.Statements
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

def ConstantExtensionFrobeniusData : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  (∃ x0 : B.HPlace ka K, x0.deg = 1) →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    IsAlgClosed (ClosureConstantField (K := K) p) ∧ CharP (ClosureConstantField (K := K) p) p ∧
    (∀ x : ClosureConstantField (K := K) p, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) ∧
    IsFunField (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) ∧
    ∃ (g d : ℕ) (s : ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) (x0 : HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
      IsGenus (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) g ∧ 1 ≤ d ∧
      (∀ c : ClosureConstantField (K := K) p, s.σ (algebraMap _ (constantExtensionSubfield p K) c) = algebraMap _ (constantExtensionSubfield p K) (c ^ (p ^ d))) ∧
      (∀ x : constantExtensionSubfield p K, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) ∧
      HPlace.push s x0 = x0 ∧ x0.deg = 1

theorem cFP1L2_of_gen (hG : AbstractArtinSchreierFiniteTorsion) (hW : HR.WeilSchmidtFrobenius) (hS : ConstantExtensionFrobeniusData) : ArtinSchreierClassesFiniteTorsion := by
  intro p hp ka K _ _ _ _ _ hK hx
  let := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hac, hch, halg, hF, g, d, s, x0, hg, hd, hs, horb, hx0, hdeg1⟩ := hS p hp ka K hK hx
  have := hac; have := hch
  obtain ⟨P, hmon, hdeg, -, hWc, -⟩ := hW p hp _ _ halg hF g hg d hd s hs horb
  exact hG p _ _ g d s P x0 ⟨hp, hac, hch, halg, hF, hg, hd, hs, horb, hmon, hdeg, hWc, hx0, hdeg1⟩

theorem cFP1L2_of (hTL3 : AbelianisedLayerKummer.SingleFunctionFieldTorsion) (hZt : StableRankEqUnitRootCount) (hV : P1V) (hW : HR.WeilSchmidtFrobenius) (hS : ConstantExtensionFrobeniusData) : ArtinSchreierClassesFiniteTorsion :=
  cFP1L2_of_gen (artinSchreierClasses_of_unitRoots_of_section hTL3 hZt hV) hW hS

end FunctionFieldLFunctionRoots
end G
end PadicSections
