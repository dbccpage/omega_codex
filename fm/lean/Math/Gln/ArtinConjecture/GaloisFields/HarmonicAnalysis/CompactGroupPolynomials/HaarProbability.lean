import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW

instance grpBorelA (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

example (n : ℕ) (sp : Prop) : IsTopologicalGroup (grp n sp) := inferInstance
example (n : ℕ) (sp : Prop) : T2Space (grp n sp) := inferInstance

theorem haar_exists (n : ℕ) (sp : Prop) : ∃ μ : Measure (grp n sp), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant := by
  haveI : CompactSpace (grp n sp) := ArtinGaloisProofs.A6Grp.cpt n sp
  refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, inferInstance⟩
  have := Measure.haarMeasure_self (G := grp n sp) (K₀ := ⊤)
  simpa using this

end ArtinGaloisProofs.CompactGroupHaarGrading
