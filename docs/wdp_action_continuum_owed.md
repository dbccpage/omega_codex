# The continuum of the finite action chain (where action first appears, slice 7)

Node OWE-120, bucket OWED, status `OPEN_PROOF_OBLIGATION`. Spine rung 3 (Succession).
No Lean file and no Rust check: nothing is discharged here. Admission name defined:
`action_continuum_bridge_admission`.

Tags used on this page: Witnessed (a Lean statement, checked in core Lean 4.33.0),
Supplied (taken as input), Owed (stated as an obligation, not claimed), Reading (an
interpretation no theorem states).

## Why one node

The chain DER-343, DER-344, DER-347, DER-348 is finite throughout. This node collects the continuum obligations for the chain. The cited results concern their declared finite models.

## The five items

| Item | Carried on main (Witnessed) | Owed |
|---|---|---|
| 1. A phase for a real action | `phase z S = pow z S` for a natural-number action; `iph z n k` with `pow z n = one` (DER-343, DER-347) | A carrier with a primitive `n`-th root for every `n` together (OWE-49 owes the dyadic tower), a declared comparison with the circle (OWE-48), and a real-valued action |
| 2. The path sum as an integral | `amp` over a finite list of middle configurations and `amp_compose` (DER-344), over a supplied carrier (OWE-118) | A limit of the number of middle configurations and of the list, with a normalisation for which the limit exists |
| 3. Stationary phase beyond the quadratic cost | The quadratic middle sum is one phase of the ends times an end-free factor when `n` divides `2a(2v - 1)`; the fixture at four units fails (DER-347, DER-345) | For a cost that is not quadratic, any statement that contributions away from a stationary configuration cancel in a limit. No finite statement of this kind is carried |
| 4. Stationarity under every variation | Stationarity for one relabelling, one place forward and one place back (DER-348); the first-order variation of an integer polynomial weight (DER-107) | A derivative over real configurations and the equation of motion as the vanishing of every first-order variation |
| 5. The conserved charge over real configurations | `charge_conserved` (DER-348), `charge_const` (DER-107) | Already owed as OWE-46; cited, not restated |

Host: items 1 to 4 need real numbers and limits, which core Lean does not supply
(`real_analysis_host_admission`, defined by OWE-46).

## Readings (not statements)

- With `n` units to the turn, `S/hbar` is `2 pi S / n`. So `hbar` names the choice of how
  many units of cost make one turn. No node fixes that number.
- The end-free factor of DER-347 is the finite quantity a normalisation of the path sum
  would divide by. DER-347 gives it as `-1 - 2w` at three units and does not evaluate it
  for other `n`.

## Edges

- from DER-343, DER-344, DER-347, DER-348 (`motivates_bridge`): each finite statement
  stops where its item begins.
- to OWE-48 (`motivates_bridge`): the circle and the integral of its characters are the
  target of item 1.
- No `requires_admission` edge. No DERIVED node depends on this node.

## Discharge

A declared analysis host and proofs of the approximation and convergence claims. Specify compatible phase carriers and cost scaling, a discretization and normalization with a proved limit and composition law, hypotheses and a bound for nonstationary contributions, and the class of variations and differentiability hypotheses needed to obtain an equation of motion. Item 5 remains tracked in OWE-46.

## What this does not do

- It discharges nothing and adds no evidence for any item.
- It does not replace OWE-46, OWE-48 or OWE-49; they keep their statements.
- It does not say the five items are all a continuum treatment needs.
- It does not say that a cost is a physical action or that an amplitude is a probability
  amplitude.
