# Decision B — Omega Tower roles: split mapping, authorization gate outside

**AuthorityEffect:** None. **authorized_by:** None.
**Decided:** 2026-12-11, per Jeremy's standing instruction to follow Arlo's
recommendation (adjustable later).
**Status:** ADOPTED as architecture term; settling fixture extended and run.

## The decision

The six Omega Tower roles (non-PFP 012: Ω∂ → ΩA → Ωχ → ΩO → Ωκ → ΩΛΩ;
detect defects, gate authorization, track representation changes, compare
candidates, check finite evidence, retain unresolved outcomes) are contract
**functions**, not seats, and they sit at three altitudes:

| Role function | Altitude | Bound to |
|---|---|---|
| detect defects | inside bout | Discriminate seat |
| compare candidates | inside bout | Critique seat |
| check finite evidence | inside bout | Check seat |
| track representation changes | host | ledger / genome / fold |
| retain unresolved outcomes | host | receipt / cemetery |
| gate authorization | **outside the swarm** | v024 three-role gate, under DX1 ceiling |

- A seat performs a role only when bound to it for that bout; the binding
  is recorded in provenance. Construct and Integrate hold no Omega role:
  Construct proposes (`p ∈ P`), Integrate continues on the pending
  candidate; neither detects, checks, compares, tracks, retains, or gates.
- **Non-impersonation, checkable form:** a persona never confers a role;
  a seat claiming an unbound role refuses (`ROLE_NOT_BOUND`); any bout
  record claiming the authorization-gate role refuses unconditionally
  (`ROLE_AUTHORIZATION_OUTSIDE`). `p ∈ P ⇏ Auth(p)` is structural: no
  seat, persona, or bout holds the gate.
- Governance-above-the-swarm reading rejected: a gate inside the same
  system that proposes is the impersonation 012 forbids. Theory-only
  reading rejected: the mapping is fixture-checkable now.

## Settling evidence — run 2026-12-11

`../bout_fixture/bout_fixture.py` extended: role binding table traced
through the bout (both vocabularies in one receipt), impersonation
refusals (`ROLE_NOT_BOUND`, `ROLE_AUTHORIZATION_OUTSIDE`,
`ROLE_PERSONA_CONFERS_NOTHING` — persona swap does not move role binding).
Exit 0, ALL CHECKS PASSED. Evidence digest unchanged (`d4c54aee…`).

## Sources

- `atlas/papers/008_proposal_fidelity_protocol/non_pfp/012_role_non_impersonation_and_authority_preservation`
  (README + math spine + claim ledger; six-role contract fenced as proposed,
  not proven necessary)
- candidate register PFP-058; `../pfp_atlas_mining/open_decisions_delta.md` B
- Decisions 1 and A (layer stack this mapping sits across)
