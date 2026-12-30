import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Statements
noncomputable section
open Classical
namespace PadicSections.G.LocalIntegersPadicAlgebra
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

variable {l : ℕ} [hl : Fact l.Prime]

theorem zmem (k : FinitePadicSubfield l) (x : ℤ_[l]) :
    ((algebraMap ℚ_[l] k.1).comp PadicInt.Coe.ringHom) x ∈ LocalFieldIntegerSubring k := by
  show ‖algebraMap ℚ_[l] ℂ_[l] (x : ℚ_[l])‖ ≤ 1
  have h := PadicComplex.norm_extends' l (x : ℚ_[l])
  have e : ((x : ℚ_[l]) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (x : ℚ_[l]) := rfl
  rw [e] at h
  rw [h]
  exact PadicInt.norm_le_one x

def padicIntToIntegers₄ (k : FinitePadicSubfield l) : ℤ_[l] →+* LocalFieldIntegerSubring k := RingHom.codRestrict ((algebraMap ℚ_[l] k.1).comp PadicInt.Coe.ringHom) (LocalFieldIntegerSubring k) (zmem k)

abbrev integersPadicIntAlgebra (k : FinitePadicSubfield l) : Algebra ℤ_[l] (LocalFieldIntegerSubring k) := (padicIntToIntegers₄ k).toAlgebra

end PadicSections.G.LocalIntegersPadicAlgebra
namespace PadicSections.G.LocalIntegersPadicAlgebra
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalFieldIntegersDefinitions
def IntegersFreeFiniteOverPadicInt : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l),
  letI := integersPadicIntAlgebra k; Module.Free ℤ_[l] (LocalFieldIntegerSubring k) ∧ Module.Finite ℤ_[l] (LocalFieldIntegerSubring k)
end PadicSections.G.LocalIntegersPadicAlgebra
