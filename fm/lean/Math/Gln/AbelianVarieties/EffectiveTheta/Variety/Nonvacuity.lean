import Gln.AbelianVarieties.EffectiveTheta.Variety.Statement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Lattice

namespace ThetaBound

open AbelianVarietyPoints

theorem exists_isExp {K : Fld} (X : AbVar K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ AdditivePoints₂ X σ), IsExp (U := U) t u := by
  obtain ⟨c⟩ := ThetaGeometricPoints.expExists K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end ThetaBound
