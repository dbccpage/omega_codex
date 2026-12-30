import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.RootsInTower
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂

def IsInnerOnSecondGradedPiece {K : Type} [Field K] (p : ℕ) {n : ℕ} (X : MarkedExtension K n) : Prop := ∀ e : X.E, Geo p (X.π e) → ∃ f : X.π.ker, ∀ x : X.π.ker,
  ((MulAut.conjNormal e x * (f * x * f⁻¹)⁻¹ : X.π.ker) : X.E) ∈ (lowerCentralSeries X.π.ker 2).topologicalClosure
def InnerOfInnerOnSecondGradedPiece : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n), H1 p l X F Q → IsInnerOnSecondGradedPiece p X → GeometricActsInnerOnKernel p X
def FourCuspsSectionsConstant : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n) (S : Set (ValuationSubring K)), S.Finite → InertiaInnerOutside X.π S → H1 p l X F Q → ∃ m : X.E → Fin n → Fin n → ℤ_[l],
  (∀ e i j, m e i j = m e j i) ∧ ((∀ e, Geo p (X.π e) → ∀ v : Fin 4 → Fin n, Function.Injective v →
    m e (v 0) (v 1) + m e (v 2) (v 3) = m e (v 0) (v 2) + m e (v 1) (v 3)) → IsInnerOnSecondGradedPiece p X) ∧
  ∀ v : Fin 4 → Fin n, Function.Injective v → ((∀ e, Geo p (X.π e) → m e (v 0) (v 1) + m e (v 2) (v 3) = m e (v 0) (v 2) + m e (v 1) (v 3)) ↔
    ∀ (X' : MarkedExtension K 3) q s, Fil X X' (v ∘ Fin.castSucc) (v 3) q s → ∀ g, Geo p g → ∀ y ∈ X'.π.ker, s g * y = y * s g)
def HRe : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n) (τ : Equiv.Perm (Fin n)), (H1 p l X F Q → H1 p l { X with c := X.c ∘ τ } F Q) ∧
  ((∀ i : Fin n, i.1 < 3 → τ i = i) → (∃ a al, IsLineModelWithGoodReduction l { X with c := X.c ∘ τ } u a al) → ∃ a al, IsLineModelWithGoodReduction l X u a al)
def HUp : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K (n + 1)) (X' : MarkedExtension K n) q s a al r μ, 3 ≤ n → H1 p l X F Q → H1 p l X' F Q →
  Fil X X' Fin.castSucc (Fin.last n) q s → IsLineModelWithGoodReduction l X' u a al → IsTowerActionOfSection l X' al s r → FixesPlaceOverPoint l a r μ → KeepsFibrePlaceOffCusps l a u (r F) μ → ∃ al', IsLineModelWithGoodReduction l X u (Fin.snoc a (some μ)) al'
def HIn : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K (n + 4)) (S : Set (ValuationSubring K)), S.Finite → InertiaInnerOutside X.π S → H1 p l X F Q →
  (∃ (X' : MarkedExtension K 3) (q : _) (s : _), Fil X X' (Fin.castLE (by omega)) ⟨3, by omega⟩ q s ∧ ∃ g, Geo p g ∧ ∃ y ∈ X'.π.ker, s g * y ≠ y * s g) →
    ∃ a al, IsLineModelWithGoodReduction l X u a al ∧ IsNonisotrivial p a
def SecondGradedPieceFirstReduction : Prop := TripodProfiniteGroupLemma → WeightedCharacterStatement → InnerOfInnerOnSecondGradedPiece
def SecondGradedPieceSecondReduction : Prop := HFl → HKq → HBs → TripodConstantOrPoint → FourCuspsSectionsConstant
def SecondGradedPieceThirdReduction : Prop := FourCuspsSectionsConstant → InnerOfInnerOnSecondGradedPiece → FirstTripodSectionsConstant
def HUpOf : Prop := HTr → HMq → MarkedExtensionRigidity → HUp
def HInOf : Prop := HFl → HKq → HBs → TripodConstantOrPoint → HUp → PointAtOnePlaceIsPoint → HIn
def ExtensionInnerOrCurveReductionAlt : Prop := HBs → FirstTripodSectionsConstant → HRe → HIn → ExtensionInnerOrCurveOffFinite

end PuncturedLineSections
end G
end PadicSections
