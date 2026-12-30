import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.FieldMaps
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Limit
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootsOfUnityDegrees.ExponentOne
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Descent
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.InverseLimit
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteExponent.Main

noncomputable section

namespace PadicSections
namespace G

def InfinitelyManyPrimesDvdCardSubOne : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D →
      {r : ℕ | r.Prime ∧ r ≠ l ∧ ∃ b, 1 ≤ b ∧ r ∣ HE.Qb l D b - 1}.Infinite

def PrimePowersDvdDegrees : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D →
      ∀ k : ℕ, ∃ b : ℕ, l ^ k ∣ (HE.abOf p l D b : ℕ)

def ProRWitnessOverFields : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1 → ¬ HE.PlacesMeetInOnePlace p l D e1 t m →
    InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m) →
    HasProRCharWitness MD

def DegreeCompCongrOverFields : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1 → ¬ HE.PlacesMeetInOnePlace p l D e1 t m →
    InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m) →
    ∀ th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p)), Continuous th →
      HasProfinitePowInCorrespondence MD th → DegreeCompCongrModuli (HE.abOf p l D) MD th

theorem blockT_of (hPR : InfinitelyManyPrimesDvdCardSubOne) (hAb : PrimePowersDvdDegrees) (h3 : ProRWitnessOverFields) (h6 : DegreeCompCongrOverFields) (hKa : SylowEquivariantHomOfInputs)
    (hOmA : NormalizerHomOfSylowHom) : BlockT := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg hM
  obtain ⟨-, ⟨-, h01, -, -, h0⟩, -⟩ := id hCo
  have hPRi := hPR p l hl hpl ka K hK D hR
  have hA : HasNormalizerHom MD := hasNormalizerHom_of hKa hOmA _ _ MD _ h01
    hPRi (fun r hr => hr.1) h0
    (h3 p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg hM)
  exact existsDegreeCompatibleHom_of_degreeCompCongrModuli l hl _ (hAb p l hl hpl ka K hK D hR) continuousHomOfFiniteLevels_holds degreeScaledSectionOfHom_holds exponentOneAtPrimePowers_holds
    finiteLevelDescent_holds normalizerFiniteLevelsOfHom_holds MD h01 hA
    (h6 p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg hM)

end G
end PadicSections

end
