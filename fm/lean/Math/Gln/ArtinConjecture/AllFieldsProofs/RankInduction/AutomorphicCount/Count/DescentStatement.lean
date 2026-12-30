import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeMultiplicity.DescentOfConstituents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP Split)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange

def Down3cG : Prop := LocalGlobalInputs₂ → AbstractAscent → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ)
    (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
    (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (c : Finset (Pl E)) (a : EmbeddingWeights E n) (MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅))
    (MH : Rp (FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ MH.Y) (a₀ : ℂ) (m : ℕ) (s : Matrix (Fin m) (Fin m) ℂ),
    UnitaryLift.Unr E → 1 ≤ n → IdAll Z c MG MH I a₀ → UnitsSideCuspidalDecomposition Z a MH I m s → SimpleTraceFormula.LocalJacquetLanglandsTransfer →
    (∀ w ∈ Z.SB, Algebra.IsCentral (Fv E w) (LocalisedAlgebra 𝔅 w)) →
    (∀ w ∈ Z.SB, Module.finrank (Fv E w) (LocalisedAlgebra 𝔅 w) = (2 * n + 1) ^ 2) →
    ∀ (Pi : Cusp E (Fin (2 * n + 1))) (r : ℕ) (N : Fin r → Submodule ℂ MG.Y), (∀ i, IsIrreducibleSubrepresentation MG (N i)) → iSupIndep N →
    (∀ i, ScOn Z c MG (N i)) → (∀ i, TyA Z MG (N i)) → (∀ i, IsSphericalAtNonsplitPlaces Z MG (N i)) → (∀ i, IsBaseChangeOfConstituent Z a MG (N i) Pi) →
    s.trace ≠ 0 → ‖a₀‖ * r ≤ ‖s.trace‖

end ArtinAllFieldsProofs.EligibleFormCount.Count
