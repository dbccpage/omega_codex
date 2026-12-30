import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.SubspaceDescent
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Basis

noncomputable section

namespace PadicSections
namespace G
namespace ThetaVarieties

open PadicSections.G.RationalBasisExistence

theorem curveWithFormSixthStatement_holds : CurveWithFormSixthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ _ _ C hM L X _
  obtain ⟨s, hs, hb, hsp⟩ := basis_exists C hM
  haveI : FiniteDimensional Ω (C.RiemannRochProductSpace X) := by
    haveI := ((hM.2.1).1 (C.nInf (3 * C.g))).1
    exact Submodule.finiteDimensional_of_le (UX_le_riemannRochSpace C X)
  have hU : C.RiemannRochProductSpace X ≤ Submodule.span Ω (Set.range ((↑) : s → C.F)) := by rw [hsp]; exact UX_le_riemannRochSpace C X
  obtain ⟨E, hEfg, hE⟩ := SpanDescent.descent (K := K) hb (C.RiemannRochProductSpace X) hU
  have hset : {L : IntermediateField K Ω | C.RiemannRochProductSpace X = Submodule.span Ω ((C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan L)}
      = {L | E ≤ L} := by
    ext L'
    simp only [Set.mem_setOf_eq]
    rw [Fb_eq_FbG C hM hs hb hsp L', hE]
  have hfl : C.fl X = E := by
    unfold Cv.fl
    rw [hset]
    exact le_antisymm (sInf_le (le_refl E)) (le_sInf fun _ h => h)
  rw [hfl, Fb_eq_FbG C hM hs hb hsp L, ← hE]
  exact ⟨hEfg, Iff.rfl⟩

end ThetaVarieties
end G
end PadicSections
