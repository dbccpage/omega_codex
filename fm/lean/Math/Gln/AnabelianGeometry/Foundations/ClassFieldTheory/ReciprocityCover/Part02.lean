import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Coboundary
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Stabilizer
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem characterIndexDescendsToCover_holds : CharacterIndexDescendsToCover := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et het hin he N hN w w' hw hw' hc
  have hst := unramifiedCharacterTrivialOnStabilizer_holds l p hp hlp ka K hK et het hin
  let E : IntermediateField K (Cl K) :=
    { N with algebraMap_mem' := fun a => hN.1 (constantExtensionSubfield_K a) }
  have hcE : w.comap E.val.toRingHom = w'.comap E.val.toRingHom := by
    ext z
    have := SetLike.ext_iff.1 hc ⟨(z : Cl K), z.2⟩
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap] at this ⊢
    exact this
  obtain ⟨g, hg, hgw⟩ := valuationSubringsConjugate_holds K E w w' hcE
  have hgeo : g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) := fun z hz => hg z (hN.1 hz)
  have hg1 : et g = 1 := (hN.2.2.1 g hgeo).1 (fun z hz => hg z hz)
  rw [← hgw, valuationCharacterIndex_act et hst hp (ka := ka) g hgeo w hw, hg1, one_mul]

end FunctionFieldLFunctionRoots
end G
end PadicSections
