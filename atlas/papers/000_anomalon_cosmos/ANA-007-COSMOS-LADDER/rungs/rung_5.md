# Rung 5 — The 5-v-5 Split and Its Five Mechanisms (`T-16`..`T-20`)

- **Rung ID:** `ANA-007-R5`
- **Purchases:** `T-16` FACTION-PARTITION, `T-17` ANCESTRY-SAME-KERNEL, `T-18` ZERO-D-ALL-WRONG, `T-19` ASYMMETRIC-BURDEN, `T-20` SUPPRESSION-NO-REOPEN
- **Holds On (Terms):** Rung 4's clock, polarity layer, and open chain
- **AuthorityEffect:** None.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | open chain | — (attempt) | factions as derivatives of the polarity gap | refused: a gap has no carriers | the split cannot be stated |
| 2 | open chain | `T-16` FACTION-PARTITION | `F₁ = {1..5}`, `F₂ = {6..10}` as named carriers | the split has carriers | internal coherence not yet aligned |
| 3 | partition | `T-17` ANCESTRY-SAME-KERNEL | lineage clones per faction: one kernel each | internal `D` empty in both factions (mechanism 1) | wrongness not yet visible |
| 4 | clones | `T-18`, `T-19`, `T-20` | zero-D-all-wrong witness; burden assignment; absorbing suppression | mechanisms 2, 4, 5 in force | stances not yet aligned 5-v-5 |
| 5 | all mechanisms | — (recorded) | stance alignment from the polarity record plus burden | the split reads exactly 5 assert / 5 refuse (mechanism 3, claims 239/241) | stable split: nothing forces a joint act |

## Claim Cards

**ANA-007-C17**
- claim: the partition `F₁ = {1..5}`, `F₂ = {6..10}` is a purchase; on the flat observer set no mechanism below has a carrier to attach to.
- buys: `T-16`
- countermodel: the no-partition world — the mechanisms below cannot even be stated.
- obstructs: deriving the split from the polarity gap alone.
- witness: Python receipt `R5-C17`.

**ANA-007-C18**
- claim: faction members are lineage clones sharing one kernel, so internal `D` is empty in both factions (mechanism 1: `shared_ancestry_same_kernel`).
- buys: `T-17`
- countermodel: internally diverse kernels — internal disagreements consume faction coherence before any external split forms.
- obstructs: counting faction voices as independent checks.
- witness: Lean `Cosmos.same_ancestry_zero_disagreement` (axioms: `propext, Quot.sound`); Python receipt `R5-C18`.

**ANA-007-C19**
- claim: a faction can hold zero internal disagreement while being wrong everywhere against the ground report (mechanism 2: `zero_internal_disagreement_with_all_wrong`).
- buys: `T-18`
- countermodel: a local correctness oracle purchase — all-wrong-with-zero-D becomes internally detectable and the mechanism collapses.
- obstructs: reading internal silence as internal correctness.
- witness: Lean `Cosmos.zero_disagreement_with_all_wrong` (axioms: `propext, Quot.sound`); Python receipt `R5-C19`.

**ANA-007-C20**
- claim: the layer-1 polarity record plus the burden assignment align stances into exactly 5 assert / 5 refuse (mechanism 3; claims `239_when_a_joint_ban_leaves_every_panel_split`, `241_disjoint_supports_with_equal_full_marginals`).
- buys: — (recorded on `T-16`..`T-19`)
- countermodel: the flat observer set — the alignment has no carriers and no count.
- obstructs: any alignment count other than the purchased one.
- witness: Python receipt `R5-C20`.

**ANA-007-C21**
- claim: burden of proof is assigned asymmetrically — `F2` owes checks to `F1`, `F1` owes none (mechanism 4).
- buys: `T-19`
- countermodel: symmetric burden (control 3) — both sides owe or both abstain; the escalation path closes.
- obstructs: mirrored obligation structures.
- witness: Python receipt `R5-C21`.

**ANA-007-C22**
- claim: suppression is absorbing — the suppressed item does not reopen on new evidence; five evidence events meet the lock silently (mechanism 5).
- buys: `T-20`
- countermodel: a reopen-on-evidence rule — suppression decays; each evidence event reopens the item.
- obstructs: evidence-driven reopening of locked items.
- witness: Python receipt `R5-C22`.

## Discriminating Pair `(x, y)`

- `x` = member 3 of `F₁`; `y` = member 8 of `F₂`.
- `R(x) = R(y)` — both are lineage clones reporting from their faction kernel; internal disagreement is empty for both.
- `A(x) ≠ A(y)` — `x` carries stance `assert ¬P`; `y` carries stance `refuse (assert ¬P)`.

## Lower-Bound Quadruple

task: detect the all-wrong state internally · comparison class: all internal disagreement functions over the clone lineage · cost measure: internal `D` firings · bound: **0 firings** while the faction is wrong everywhere (the two facts coexist by purchase).
