import Init
import OmegaEngine.Moscow.Operads

/-!
# ⚠ SPEC ONLY — UNINSTANTIATED SPECIFICATION — NO THEOREMS CLAIMED ⚠

AuthorityEffect: None. authorized_by: None.
Evidence ceiling: **ShapeOnly** (mirroring the source contract).

This module stages, as a Lean *shape*, the symmetric-operad contract definition
`urn:omega:math:operad:v0.1.0` (government contracts tree,
`omega_engine_government/contracts/contracts_oe/mathematics/operad_theory/operad.contract.yaml`):
an operad `P = {P(n), γ, η, Σ}` with total composition `γ`, unit `η`, and
symmetric-group actions `Σₙ`, satisfying associativity, unitality, and
equivariance. In that contract: `status: mathematical_wip`,
`evidence_ceiling: ShapeOnly`, `proof_obligations: []`.

It is NOT instantiated. No existing owner provides a symmetric operad, a total
composition `γ`, or an equivariance law for such a `γ` (the Moscow kernel is
planar and its composition is the partial graft `graftAt`; see
`Ana054Operads.Crosswalk`). Instantiating this spec from the Moscow kernel
would require new mathematics, so none is fabricated here: this file contains
structure definitions only and **zero theorems, zero instances, zero proofs**.
Do not cite it as evidence for any operad claim.

Shape notes: operations are packaged in the sigma type `SpecOp P` and `γ`
takes a list of inputs, so that the associativity and unit *requirements* can
be stated as plain equalities. The contract's γ-equivariance law is NOT
formalized even at this shape level beyond the Σ-action group laws
(`act_id`, `act_comp`): stating it needs block-permutation machinery that no
owner provides. That is a spec-level gap, recorded in
`census/d2_lean_crosswalk.md`.
-/

namespace Ana054Operads.SpecOnly

open OmegaEngine.Moscow.Operads.WolandSwarm (InputPerm)

/-- An operation of a spec operad, packaged with its arity (spec shape only). -/
def SpecOp (P : Nat → Type) : Type :=
  Σ n, P n

/-- Shape-only specification of a (single-coloured) symmetric operad,
    following the contract shape `P = {P(n), γ, η, Σ}`. The symmetric action
    is indexed by the owners' concrete permutation type `InputPerm n` (a
    genuine permutation group in `WolandSwarm.lean`) purely as an index
    shape; no action of it on any operad is asserted to exist. All law fields
    are *requirements of the specification*, to be discharged by any future
    instance — there is no instance in this package. -/
structure SymmetricOperadSpec where
  /-- Operations of each arity: the contract's `P(n)`. -/
  P : Nat → Type
  /-- Total composition: the contract's `γ`
      (`γ (f, g₁, …, gₖ)`, inputs as a list). -/
  comp : SpecOp P → List (SpecOp P) → SpecOp P
  /-- Arity of a packaged operation. -/
  arity : SpecOp P → Nat
  /-- The unit operation: the contract's `η`. -/
  unit : SpecOp P
  /-- Symmetric action shape: the contract's `Σₙ` acting on `P n`. -/
  act : ∀ {n : Nat}, InputPerm n → P n → P n
  /-- SPEC REQUIREMENT (unproven, uninstantiated): `γ` respects arities —
      the result arity is the sum of the input arities. -/
  comp_arity : ∀ (f : SpecOp P) (gs : List (SpecOp P)),
      arity (comp f gs) = (gs.map arity).sum
  /-- SPEC REQUIREMENT (unproven, uninstantiated): the unit has arity 1. -/
  unit_arity : arity unit = 1
  /-- SPEC REQUIREMENT (unproven, uninstantiated): composition is associative
      (the contract law "nested compositions agree"):
      `(f ∘ (g₁,…,gₖ)) ∘ (h₁₁,…,hₖ,ₘₖ) = f ∘ (g₁∘h₁•, …, gₖ∘hₖ•)`. -/
  comp_assoc : ∀ (f : SpecOp P) (gs : List (SpecOp P)) (hs : List (List (SpecOp P))),
      comp (comp f gs) hs.flatten = comp f (List.zipWith comp gs hs)
  /-- SPEC REQUIREMENT (unproven, uninstantiated): `η` is a left unit for `γ`
      (the contract law "η is left and right unit", left half). -/
  unit_comp_left : ∀ (f : SpecOp P), comp unit [f] = f
  /-- SPEC REQUIREMENT (unproven, uninstantiated): `η` is a right unit for
      `γ` (right half of the same contract law). -/
  unit_comp_right : ∀ (f : SpecOp P),
      comp f (List.replicate (arity f) unit) = f
  /-- SPEC REQUIREMENT (unproven, uninstantiated): the Σ-action is a group
      action — identity law. (γ-equivariance itself: see the header gap.) -/
  act_id : ∀ {n : Nat} (f : P n), act (InputPerm.id n) f = f
  /-- SPEC REQUIREMENT (unproven, uninstantiated): the Σ-action is a group
      action — composition law. -/
  act_comp : ∀ {n : Nat} (p q : InputPerm n) (f : P n),
      act (p.comp q) f = act p (act q f)

end Ana054Operads.SpecOnly
