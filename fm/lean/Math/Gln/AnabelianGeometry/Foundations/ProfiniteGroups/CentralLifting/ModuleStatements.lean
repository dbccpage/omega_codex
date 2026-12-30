import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.ModuleHypotheses

noncomputable section

namespace PadicSections
namespace G

def AllLiftingCohomologyFacts (l : ℕ) : Prop :=
  l.Prime → ∀ (D D' : SdDatum l), LfSdAx D → LfSdAx D' → ∀ (e : Fin D.r ≃ Fin D'.r)
    (al : D.E ⧸ LfJ D.de ≃ₜ* D'.E ⧸ LfJ D'.de) (w : Fin D.r → D'.E ⧸ LfJ D'.de)
    (hc : ∀ i, al '' LfZ (QuotientGroup.mk (D.c i) : D.E ⧸ LfJ D.de) =
      (fun y => w i * y * (w i)⁻¹) '' LfZ (QuotientGroup.mk (D'.c (e i)) : D'.E ⧸ LfJ D'.de)),
    LiftingCohomologyFacts l (LiftingProblemOfData D D' e al w hc)

def AllGradedPieceFacts (l : ℕ) : Prop :=
  l.Prime → ∀ D : SdDatum l, LfSdAx D → GradedPieceFacts D.de D.c

end G
end PadicSections

end
