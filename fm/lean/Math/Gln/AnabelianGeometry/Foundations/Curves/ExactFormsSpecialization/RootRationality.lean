import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RegularFunctions
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnPlaces
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DistinctOrdersModP

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem mem_functionsOver_base_of_pow_mem {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (f : C.F) (hf : f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω)) : f ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  apply PadicSections.G.CurveMapFixed.fix_holds p K k Ω hp hU C hC f
  intro σ hσ
  have h1 := PadicSections.G.GaloisLiftValuation.lift_fix C hC (k0 K k Ω) σ hσ (f ^ p) hf
  rw [map_pow] at h1
  exact frobenius_inj C.F p (by simpa [frobenius_def] using h1)

end PadicSections.G
