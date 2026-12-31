import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GeneratingSectionsStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.RatioField
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.TranscendenceBound
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicCompositum
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.QuotientFieldTranscendental

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.SectionGeneratorsGradedCount IntermediateField

theorem transcendentalOverSectionRatioField_of (hPp : MultiplicationByIntegerProperty) : TranscendentalOverSectionRatioField := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have htr2 : Algebra.trdeg K (T.fl X) < Cardinal.aleph0 :=
    lt_of_le_of_lt (hT.o5b _) Cardinal.natCast_lt_aleph0
  obtain ⟨L1, hL1, hle1, -⟩ := hc0.2.2.1 (k0 K k Ω) (T.fl X) hC.2 htr2
  have hQL : SectionRatioField K k Ω T X ≤ L1 := (PadicSections.G.DegreeQuotientField.dgQ_of hPp p K k Ω hp hU h T hT X).1.trans hle1
  by_contra hno
  push Not at hno
  have halg : ∀ x ∈ (⊤ : IntermediateField K Ω), IsAlgebraic L1 x := by
    intro x _
    have := hno x
    rw [Transcendental, not_not] at this
    exact PadicSections.G.ThetaVarieties.isAlgebraic_of_intermediateField_subset (SectionRatioField K k Ω T X) L1 (fun z hz => hQL hz) this
  have h1 := PadicSections.G.ThetaVarieties.trdeg_le_of_forall_isAlgebraic (⊤ : IntermediateField K Ω) L1 halg
  have h2 : Algebra.trdeg K (⊤ : IntermediateField K Ω) = Algebra.trdeg K Ω :=
    (IntermediateField.topEquiv (F := K) (E := Ω)).trdeg_eq
  have h3 : Algebra.trdeg K k + Algebra.trdeg k Ω = Algebra.trdeg K Ω := trdeg_add_eq K k (A := Ω)
  have h4 : Algebra.trdeg k Ω ≤ Algebra.trdeg K Ω := h3 ▸ le_add_self
  have h5 : Cardinal.aleph0 ≤ Algebra.trdeg k Ω := hU.2.2.2
  have : Cardinal.aleph0 < Cardinal.aleph0 :=
    lt_of_le_of_lt (h5.trans (h4.trans (h2 ▸ h1))) hL1.2
  exact lt_irrefl _ this

end PadicSections.G.QuotientFieldTranscendental
