/-
Canonical Aleph owner for the core finite triangle cochain obstruction witness.
Consolidated from `fm/lean/AlephIR/FiniteLiftObstruction.lean` (formerly `omega_engine_one_aleph_ir/lean/FiniteLiftObstruction.lean`).
Restates the integer reading of `FiniteCochain.non_trivial_circulation_not_coboundary`:
each edge has a local potential, and no single vertex potential reproduces all
three edges of `(1, 1, 1)`.
AuthorityEffect: None. Pure Lean core (no Mathlib, no sorry, no custom axioms).
-/

namespace Aleph.Discovery.FiniteLiftObstruction

def localLift (edge : Int) : Int × Int := (0, edge)

def edgeOf (pair : Int × Int) : Int := pair.2 - pair.1

def residual (e01 e12 e20 : Int) : Int := e01 + e12 + e20

def reproduces (v0 v1 v2 e01 e12 e20 : Int) : Prop :=
  v1 - v0 = e01 ∧ v2 - v1 = e12 ∧ v0 - v2 = e20

theorem each_edge_of_circulation_has_a_local_lift :
    edgeOf (localLift 1) = 1 := by
  decide

theorem circulation_has_no_global_potential :
    ¬ ∃ v0 v1 v2 : Int, reproduces v0 v1 v2 1 1 1 := by
  intro h
  rcases h with ⟨v0, v1, v2, h01, h12, h20⟩
  have hsum : (v1 - v0) + (v2 - v1) + (v0 - v2) = (1 : Int) + 1 + 1 := by
    rw [h01, h12, h20]
  have htel : (v1 - v0) + (v2 - v1) + (v0 - v2) = 0 := by
    omega
  have hthree : (1 : Int) + 1 + 1 = 0 := by
    rw [← hsum]
    exact htel
  omega

theorem cocycle_has_a_global_potential :
    reproduces 0 1 2 1 1 (-2) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem residual_of_circulation : residual 1 1 1 = 3 := by
  decide

theorem residual_of_cocycle : residual 1 1 (-2) = 0 := by
  decide

#print axioms each_edge_of_circulation_has_a_local_lift
#print axioms circulation_has_no_global_potential
#print axioms cocycle_has_a_global_potential
#print axioms residual_of_circulation
#print axioms residual_of_cocycle

end Aleph.Discovery.FiniteLiftObstruction

