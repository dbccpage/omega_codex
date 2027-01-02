import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

variable {V W X : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
variable [Module ℚ V] [Module ℚ W] [Module ℚ X]

-- Let V be the "transported old evidence" space (e.g. Lan_u I_n)
-- Let W be the "new evidence" space (I_{n+1})
variable (ρ : V →ₗ[ℚ] W)

-- Let X be the C0 space in FOC, and W be C1.
variable (d0 : X →ₗ[ℚ] W)

-- Coker of ρ in Vect_Q is simply the quotient W / range(ρ).
-- Q1 in FOC is W / range(d0).

-- Target 2: If the realization maps the image of ρ exactly to the image of d0,
-- then the Kan-transport residual is isomorphic (in fact equal as quotients)
-- to the FOC residual Q1.
theorem coker_to_quotient_bridge (h : LinearMap.range ρ = LinearMap.range d0) :
  (W ⧸ LinearMap.range ρ) = (W ⧸ LinearMap.range d0) := by
  rw [h]
