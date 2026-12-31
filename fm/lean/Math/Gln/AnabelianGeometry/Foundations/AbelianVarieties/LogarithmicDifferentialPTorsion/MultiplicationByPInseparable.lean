import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace MultiplicationByPInseparable

theorem fr_le (hJ5 : J5) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic)
    (T : ThetaVarietyData K Ω) (hJ : C.IsJacobianOf (k0 K k Ω) T) (a : T.M) :
    T.fl (p • a) ≤ k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p} := by
  obtain ⟨Φ, d, η, i, -, -, -, -, -, -, hfl, -⟩ := hJ
  have h5 := (hJ5 p K k Ω hp hU C hC.1 (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p})
    (i a) (i a) (i a).2 (i a).2).2.2.2.2.2.2
  have hpa : ((i (p • a) : _) : C.Dv) = p • ((i a : _) : C.Dv) := by
    rw [map_nsmul]; rfl
  rw [hfl, hpa]
  apply h5
  intro c hc
  rw [← hfl] at hc
  exact le_sup_right (α := IntermediateField K Ω) (IntermediateField.subset_adjoin K _ ⟨c, hc, rfl⟩)

end MultiplicationByPInseparable

end PadicSections.G.Mv
