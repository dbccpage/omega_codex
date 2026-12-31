import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RigidLayers.AutomorphismGroupStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def LfSdAx (D : SdDatum l) : Prop := freeRankFormulaByCharacters D ∧ sdRes D ∧ sdNm D ∧ characterLiftRankFormula D

def IsLiftingProblemOfData {ι : Type} (D D' : SdDatum l) (P : QuotientLiftingProblem D.E D'.E ι) : Prop :=
  P.de = D.de ∧ P.de' = D'.de ∧ (∃ e : ι ≃ Fin D.r, ∀ i, P.c i = D.c (e i)) ∧
    ∃ e' : ι ≃ Fin D'.r, ∀ i, P.c' i = D'.c (e' i)

theorem closed_normal_closure_eq_datum (D : SdDatum l) : LfJ D.de = sdJ D := rfl

end G
end PadicSections

end
