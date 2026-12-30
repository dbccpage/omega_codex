import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.FunctionFieldData

noncomputable section

namespace PadicSections
namespace K

open H

variable {F : Type} [Field F] [Algebra TOm F]

def OcticAffinePlacesExist (C : KCurve TOm F H.tf) : Prop := ∀ q ∈ testPts TOm, ∃ V, C.IsFirstChartPoint V q.1 q.2

def KPtUniq (C : KCurve TOm F H.tf) : Prop :=
  ∀ q ∈ testPts TOm, ∀ V W : B.HPlace TOm F, C.IsFirstChartPoint V q.1 q.2 → C.IsFirstChartPoint W q.1 q.2 → V = W

def OcticUniquePlacesAtInfinity (C : KCurve TOm F H.tf) : Prop := ∀ w : TOm, w ^ 2 = 1 →
  (∃ V, C.IsSecondChartPoint 3 V 0 w) ∧ ∀ V W : B.HPlace TOm F, C.IsSecondChartPoint 3 V 0 w → C.IsSecondChartPoint 3 W 0 w → V = W

def KCover (C : KCurve TOm F H.tf) : Prop := ∀ V : B.HPlace TOm F,
  (∃ q ∈ testPts TOm, C.IsFirstChartPoint V q.1 q.2) ∨ ∃ w : TOm, w ^ 2 = 1 ∧ C.IsSecondChartPoint 3 V 0 w

def OcticCoordinateUniformizers (C : KCurve TOm F H.tf) : Prop :=
  (∀ q ∈ testPts TOm, ∀ V, C.IsFirstChartPoint V q.1 q.2 → q.2 ≠ 0 →
    B.IsUnif V (C.x - algebraMap TOm F q.1)) ∧
  (∀ q ∈ testPts TOm, ∀ V, C.IsFirstChartPoint V q.1 q.2 → q.2 = 0 → B.IsUnif V C.y) ∧
  (∀ w : TOm, w ^ 2 = 1 → ∀ V, C.IsSecondChartPoint 3 V 0 w → B.IsUnif V C.x⁻¹)

def OcticPlaceFacts : Prop := ∀ T : OcticCurveData,
  OcticAffinePlacesExist T.C ∧ KPtUniq T.C ∧ OcticUniquePlacesAtInfinity T.C ∧ KCover T.C ∧ OcticCoordinateUniformizers T.C

end K
end PadicSections

end
