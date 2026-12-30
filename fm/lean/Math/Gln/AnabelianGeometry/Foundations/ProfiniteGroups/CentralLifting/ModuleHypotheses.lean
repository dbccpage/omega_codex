import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.DatumAxioms
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Kummer

noncomputable section

namespace PadicSections
namespace G

def LiftingProblemOfData {l : ℕ} (D D' : SdDatum l) (e : Fin D.r ≃ Fin D'.r)
    (al : D.E ⧸ LfJ D.de ≃ₜ* D'.E ⧸ LfJ D'.de) (w : Fin D.r → D'.E ⧸ LfJ D'.de)
    (hc : ∀ i, al '' LfZ (QuotientGroup.mk (D.c i) : D.E ⧸ LfJ D.de) =
      (fun y => w i * y * (w i)⁻¹) '' LfZ (QuotientGroup.mk (D'.c (e i)) : D'.E ⧸ LfJ D'.de)) :
    QuotientLiftingProblem D.E D'.E (Fin D.r) where
  de := D.de
  c := D.c
  de' := D'.de
  c' := fun i => D'.c (e i)
  al := al
  σ := Equiv.refl _
  w := w
  hcusp := hc

section
variable {E E' ι : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def LiftingProblemProjection (P : QuotientLiftingProblem E E' ι) : E →* E' ⧸ LfJ P.de' :=
  P.al.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (LfJ P.de))

structure LiftingCohomologyFacts (l : ℕ) (P : QuotientLiftingProblem E E' ι) : Prop where
  d3 : ∀ k, CuspRestrictionH1Surjective (LiftingProblemProjection P) P.c (LfM P.de' k)
  d2 : ParabolicCrossedHomValuesAugmentation (LiftingProblemProjection P) P.de P.c (LfM P.de' 0)
  d2' : ParabolicCrossedHomValuesAugmentation (QuotientGroup.mk' (LfJ P.de')) P.de' P.c' (LfM P.de' 0)
  d2l : ParabolicCrossedHomValuesAugmentation (LiftingProblemProjection P) P.de P.c (GradedPieceMod P.de' 0 l)
  d2l' : ParabolicCrossedHomValuesAugmentation (QuotientGroup.mk' (LfJ P.de')) P.de' P.c' (GradedPieceMod P.de' 0 l)

end

def GradedPieceFacts {E ι : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (de : E)
    (c : ι → E) : Prop :=
  ∀ k, KummerCrossedHomFacts (QuotientGroup.mk' (LfJ de)) de c (LfM de k)

end G
end PadicSections

end
