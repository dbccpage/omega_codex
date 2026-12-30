import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.SpecialUnitary
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactSymplectic
set_option autoImplicit false
namespace ArtinGalois.MeanValueTheory

theorem classDeg_holds : ClassDeg := by
  intro hSU hSp n sp j f hf hcl
  by_cases h : sp
  · have e : sp = True := propext ⟨fun _ => trivial, fun _ => h⟩
    subst e
    exact ArtinGaloisProofs.ClassFunctionDegree.mem_traceSpan_of_isClass_specialUnitary n (hSU n) j f hf hcl
  · have e : sp = False := propext ⟨h, False.elim⟩
    subst e
    exact ArtinGaloisProofs.ClassFunctionDegree.mem_traceSpan_of_isClass_symplectic n (hSp n) j f hf hcl

end ArtinGalois.MeanValueTheory
