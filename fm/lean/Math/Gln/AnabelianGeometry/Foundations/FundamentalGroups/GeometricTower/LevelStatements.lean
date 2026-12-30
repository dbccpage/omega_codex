import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.Constants
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def MapsOntoLevelConstants {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (proLGeometricGroup ka K l))
    (k : Type) [Field k] [Algebra k (geometricLevelField H)] : Prop :=
  ∀ x : geometricLevelField H, x ∈ Set.range (algebraMap k (geometricLevelField H)) ↔ IsProLTowerConstant (x : proL ka K l)

def TowerConstantsCharacterization : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (H : Subgroup (proLGeometricGroup ka K l)) (x : geometricLevelField H), x ∈ towerConstantSubfield (geometricLevelField H) ↔ IsProLTowerConstant (x : proL ka K l)

def LevelConstantsAgree : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (H : Subgroup (proLGeometricGroup ka K l)), proLLayerConstants (geometricLevelField H) = towerConstantSubfield (geometricLevelField H)

def LevelConstantFieldAlgClosed : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (H : Subgroup (proLGeometricGroup ka K l)) (k : Type) [Field k] [Algebra k (geometricLevelField H)], MapsOntoLevelConstants H k →
    IsAlgClosed k ∧ V.IsAlgebraicOverFiniteField k ∧ ringChar k = ringChar ka ∧
      ∀ (W : ValuationSubring (geometricLevelField H)) (c : k), algebraMap k (geometricLevelField H) c ∈ W

def GeometricLevelIsFunctionField : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∀ H : Subgroup (proLGeometricGroup ka K l), IsKrullOpenSubgroup H →
      ∀ (k : Type) [Field k] [Algebra k (geometricLevelField H)], MapsOntoLevelConstants H k → IsFunField k (geometricLevelField H)

def LevelValuationRestriction : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∀ H : Subgroup (proLGeometricGroup ka K l), IsKrullOpenSubgroup H →
      (∀ V : ValuationSubring (proL ka K l), valuationSubringRestrict (geometricLevelField H) V = ⊤ ↔ V = ⊤) ∧
      ∀ W : ValuationSubring (geometricLevelField H), ∃ V : ValuationSubring (proL ka K l), valuationSubringRestrict (geometricLevelField H) V = W

def LevelValuationTransitive : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∀ H : Subgroup (proLGeometricGroup ka K l), IsKrullOpenSubgroup H →
      ∀ V W : ValuationSubring (proL ka K l), valuationSubringRestrict (geometricLevelField H) V = valuationSubringRestrict (geometricLevelField H) W →
        ∃ g ∈ H, valuationSubringGaloisImage g V = W

def LevelKummerStep : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), l.Prime →
    (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (proLGeometricGroup ka K l), IsKrullOpenSubgroup H →
      ∀ (y : proL ka K l) (h : geometricLevelField H), y ^ l = (h : proL ka K l) →
        (¬ ∃ c : geometricLevelField H, c ^ l = h) →
        IsKrullOpenSubgroup (stabilizerInSubgroup H y) ∧
        geometricLevelField (stabilizerInSubgroup H y) = IntermediateField.adjoin (ConstantFieldCompositum₃ ka K) ((geometricLevelField H : Set (proL ka K l)) ∪ {y}) ∧
        ∀ z : proL ka K l, IsPrimitiveRoot z l → ∃ ta ∈ H, ta y = z * y

structure GeometricLevelProperties : Prop where
  const : TowerConstantsCharacterization
  cst : LevelConstantsAgree
  kk : LevelConstantFieldAlgClosed
  fn : GeometricLevelIsFunctionField
  res : LevelValuationRestriction
  trans : LevelValuationTransitive
  step : LevelKummerStep

end G
end PadicSections

end
