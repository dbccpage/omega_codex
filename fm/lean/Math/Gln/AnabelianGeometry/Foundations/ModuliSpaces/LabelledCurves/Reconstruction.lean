import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Main
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.PairStatements
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.Sequences

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR

def CurveReconstructionCoreAt (c : ℕ → ℕ → Prop) : Prop :=
  ForAllCurveSystems c fun _ l g _ _ _ Β X ph _ y => A0 Β X ph l → MonicRootNormClause Β y l → ExistsReducingCurve Β X ph l g

theorem curveReconstructionCoreAt_eq_core : CurveReconstructionCoreAt IsPrimeWithSmallestOtherPrime = CurveReconstructionCore := rfl

def CGAt (c : ℕ → ℕ → Prop) : Prop := CurveSequenceGaloisGroups.ForAllReconstructionData fun p l _ _ D _ => c p l → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
  ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t

theorem curve_reconstruction_at_smallest_other_prime_eq : CGAt IsPrimeWithSmallestOtherPrime = CGp := rfl

def ModCAtOf : Prop := ∀ c : ℕ → ℕ → Prop,
  (∀ (k : Type) [Field k] (g n : ℕ) (X : Cu k (n + 1)), C9 k g n X) → E7 → E9 → TowerPairFirstStatement → TowerPairSecondStatement → FrobeniusPointOfConstantElements → CGAt c →
    CurveSequenceGaloisGroups.NonconstantElementDichotomy → CurveReconstructionCoreAt c

def CurveReconstructionAt (c : ℕ → ℕ → Prop) : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → c p l → 2 * g + 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], IsFunField ka K →
  ∀ (Β : BadPlacesBaseData p K) (X : ValuationSubring K → Cu (kF (K := K) p) n) (ph : ∀ v, (X v).A ≃+* (X v).A),
    Β.IsValidBase l → Loc Β X ph g → A0 Β X ph l → Mod Β X ph l → ExistsReducingCurve Β X ph l g

def CurveReconstructionAtOfParts : Prop := ∀ c : ℕ → ℕ → Prop, C1All → CurveReconstructionCoreAt c → RootClauseOfModularity → CurveReconstructionAt c

def CurveReconstructionOfAt : Prop := CurveReconstructionAt IsPrimeWithSmallestOtherPrime → CurveReconstructionFromReductions

def NewtonPolygonImplicationAllPairs : Prop := LocalFieldExtensionStatement → CGAt fun _ _ => True

def CurveReconstructionOfNewtonPolygon : Prop := LocalFieldExtensionStatement → CurveReconstructionAt fun _ _ => True

theorem curveReconstructionOfNewtonPolygon_of_parts (hE : ModCAtOf) (hM : CurveReconstructionAtOfParts) (hCG : NewtonPolygonImplicationAllPairs) (h1 : C1All)
    (hC9 : ∀ (k : Type) [Field k] (g n : ℕ) (X : Cu k (n + 1)), C9 k g n X) (h7 : E7) (h9 : E9) (h10 : TowerPairFirstStatement)
    (h14 : TowerPairSecondStatement) (h15 : FrobeniusPointOfConstantElements) (hR : CurveSequenceGaloisGroups.NonconstantElementDichotomy) (hF : RootClauseOfModularity) : CurveReconstructionOfNewtonPolygon := fun hNP =>
  hM _ h1 (hE _ hC9 h7 h9 h10 h14 h15 (hCG hNP) hR) hF

end LabelledCurveModuli
end G
end PadicSections
