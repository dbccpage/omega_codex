import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.ConstantCurve
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.TowerAction
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.MapWithoutInertia

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂

noncomputable section

def SectionLawAnyRamification : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → IsNonisotrivial p a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s → ∃ P : TowerPlaceOfMarkedLine l a, ∀ (g : HE.GK K) (y : MarkedLineTower l a), s g y ∈ P.1 ↔ y ∈ P.1
def ArbitraryRamificationNonisotrivialCase : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → IsNonisotrivial p a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s →
  ∀ (u : ValuationSubring (HE.Cl K)) (F : HE.GK K) (d : ℕ) (x : HE.Cl K), HE.Fr p F u d → KeepsFibrePlaceOffCusps l a u (s F) x → ∃ μ : HE.Cl K, FixesPlaceOverPoint l a s μ ∧ KeepsFibrePlaceOffCusps l a u (s F) μ
def ExtensionInnerOrCurve : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n), H1 p l X F Q →
  GeometricActsInnerOnKernel p X ∨ ∃ (a : Fin n → Option (HE.Cl K)) (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker), IsLineModelWithGoodReduction l X u a al
def DegreeOnePlaceLawAnyRamification : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => (∀ (g : HE.GK K) (x : HE.Cl K), x ^ Q = x → g x = x) → ∀ (n : ℕ) (X : MarkedExtension K n), H1 p l X F Q →
  ∃ (a : Fin n → Option (HE.Cl K)) (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker), IsLineModelWithGoodReduction l X u a al
def ProTwoExtensionIsCurve : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => l = 2 → ∀ X : MarkedExtension K 1, N1 p l X F Q → IsCurveModelOfGenus l X 1
def ProTwoCurveAnyRamifReduction : Prop := NAc → NFx → DegreeOnePlaceLawAnyRamification → ProTwoExtensionIsCurve

end

end PuncturedLineSections
end G
end PadicSections
