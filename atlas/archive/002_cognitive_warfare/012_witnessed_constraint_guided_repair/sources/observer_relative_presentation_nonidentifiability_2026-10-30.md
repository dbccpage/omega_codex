# Observer-Relative Presentation Non-Identifiability

**Research note** — 2026-10-30  
**Programme:** Omega Engine / Witnessed Difference Programme (WDP) / Projection–Obstruction / LGGR  
**Status:** Empirical observation reported by a single observer; finite non-identifiability lemma proved by countermodel construction; no originality or production-system verification claim.

## Abstract

An observer changes one setting in a dating application and finds that fields shown on other users' profiles disappear or reappear. The locally observed change establishes that the observer's received presentation is context dependent; it does **not** establish that the other person's underlying profile, preferences, or reverse observation changed. A finite pair of observationally indistinguishable implementations demonstrates that the reverse observer's view cannot in general be recovered from one-sided presentation evidence alone. This is a candidate *observer-relative presentation non-identifiability* result and a concrete target for observer-completion certificates.

## 1. Experimental provenance — user report

On 2026-10-30, an observer (J) reported this sequence in the DOWN app:

1. With J's Group Play option enabled, other profiles displayed Group Play attributes, including such labels as "Has Male Partner."
2. With J's Group Play option disabled, the Group Play attributes on those other profiles disappeared.
3. J interpreted this as a conditional presentation of information about other profiles, not necessarily a modification of those people's preferences.

**Caution:** This was reported in conversation, not independently audited with screenshots, a second account, or app instrumentation. It is an observed *display* change, not proof that every profile behaves this way, that the backend changes any data, or that the same person sees reciprocal changes. Repeating on the same profile with caching and time effects controlled would strengthen evidence.

## 2. Typed observer-relative presentations

Let A and B be observers; J and S (Jeremy and Samantha) serve as mnemonic labels, not claims about identifiable app users.

- `C_A` is the set of A's presentation contexts (settings, session state, app mode, etc.).
- `X_B` is a space of B-side underlying states, **if** such a space is assumed in a chosen application model; the experiment does not grant access to it.
- `Y_{B|A}` is the type of presentations **of B to A**.
- `O_{A <- B}: C_A × X_B -> Y_{B|A}` is an observation function in a model (possibly with other suppressed inputs, such as time, backend state, and permissions).
- `Y_{A|B}` and `O_{B <- A}: C_B × X_A -> Y_{A|B}` analogously describe B's view of A.

For two chosen local context values `c_A^0` and `c_A^1`, write:

```
p_{B|A}^0 := O_{A <- B}(c_A^0, x_B)
p_{B|A}^1 := O_{A <- B}(c_A^1, x_B)
```

**Important typing and quantification limits:** These are two **sampled** presentations, not an assertion that A or B has only two possible presentations. The display difference alone cannot certify that `x_B` stayed constant; that is part of a controlled experiment or model assumption.

The reported outcome is:

```
p_{B|A}^0 != p_{B|A}^1
```

where `!=` is witnessed by a visible Group Play field. This does *not* entail:

```
O_{B <- A}(c_B, x_A^0) != O_{B <- A}(c_B, x_A^1)
```

nor does it tell A which presentation B receives. The two directions have different domains and codomains; they should not be silently identified.

## 3. Witnessed distinction and irreflexivity

For a fixed witness procedure `w`, let `D_w(p,q)` mean that the procedure distinguishes two presentations. Under the ordinary consistency requirement that a presentation is not distinguished from itself:

```
forall p, not D_w(p,p)          [irreflexivity]
D_w(p_{B|A}^0, p_{B|A}^1)      [reported witness]
```

The second statement is only warranted at the resolution of the actual user-interface difference. `D_w` need not identify the entire object, imply that B changed, or be complete for every pair of presentations. If the comparison procedure or context changes, its parameters must be recorded rather than treating `D` as unqualified.

## 4. Finite non-identifiability lemma

**Claim (one-sided non-identifiability, finite version).** Given only the observations of B made by A at A's two local contexts, and absent constraints coupling the forward and reverse observation maps, B's view of A is not uniquely determined in general.

**Proof by two compatible models:**

Fix the observed A-side transcript in both models:

| A context | A sees about B |
|---|---|
| `0` (Group Play on) | `group_field_visible` |
| `1` (Group Play off) | `group_field_hidden` |

Let B's possible view of A have the common output type `{u,v}`.

- Model `M0`: B sees `u` in both conditions.
- Model `M1`: B sees `u` in condition 0 and `v` in condition 1.

Both models agree on **all of A's stipulated experimental observations**. They disagree on whether B's view of A changes. Therefore A's transcript alone does not identify B's reverse view. QED.

This is a deliberately small result: it proves underdetermination **for a model class without cross-view constraints**. It does not prove the reverse view is forever unknowable, nor that the app is deceptive, nor that a new theorem in the mathematical literature has been discovered.

## 5. Model-compatible reverse-view residual

Let `E_A` be A's collected evidence and `M(E_A)` the class of admissible models consistent with it. Fix a reverse-view query `q` and a common codomain `Y_{A|B}`. Define the **set-valued reverse-view uncertainty**:

```
R_{B <- A}(E_A; q)
  = { O^M_{B <- A}(q) : M in M(E_A) }  subseteq Y_{A|B}
```

When this set contains two witness-distinguishable values, the reverse view is **not identifiable** from `E_A` within the chosen model class. A singleton set would represent identifiability for this query relative to those assumptions.

**Terminology warning:** `R` is presently a compatible-output set or *epistemic residual*, **not** a proven cohomological obstruction, an irreducible defect, or a metric residual. To claim irreducibility requires a precisely specified family of permitted witness extensions and a proof that none separates the models.

## 6. Observer-completion question

Given an evidence transcript `E_A`, a reverse-view query `q`, and an explicit class of admissible observation models, what is the **smallest additional receipt or witness** `W` such that the outputs agree across all models compatible with `E_A ∪ W`?

Formally, seek a minimum-cost `W` satisfying:

```
|R_{B <- A}(E_A union W; q) / observational_equivalence| = 1.
```

The quotient must be defined by a specified reverse-view witness relation. An actual B-side observation, with context and timestamp, is a natural completion candidate; it is not guaranteed to be sufficient for all hidden application states or all future contexts. For a fixed pair of finite models with distinct reverse predictions, a discriminating one-bit B-side receipt is sufficient to distinguish that pair, but no universal minimum-witness theorem follows yet.

## 7. Next experimental protocol

1. Record the exact app version, context settings, date, and same target profile identifier, without including other people's private information in published receipts.
2. Capture the same displayed profile under A-context `0 -> 1 -> 0`, noting exactly which fields change, disappear, or remain. This tests reversibility and reduces the risk of mistaking profile edits or cache effects for contextual display.
3. Repeat across a few profiles and sessions; distinguish changes to the selection/filtering of profiles from changes in attributes shown for a *fixed* profile.
4. If feasible and permitted, use a consenting collaborator's ordinary account to obtain an independent, timestamped B-side receipt. Do not assume or claim reciprocity without it.
5. Define a finite schema and implement two observationally equivalent countermodels, then show which extra observations separate them. A Lean 4 formalization would check the lemma conditional on stated assumptions, not validate the app's implementation.

## 8. Open questions and possible LGGR classifications

- **OBSERVED:** A local toggle was reported to change visibility of information on other profiles.
- **NOT OBSERVED:** Whether those other people changed anything; what they see of A; whether backend records mutate; whether the behavior is uniform or intentional.
- **PROVED IN FINITE MODEL:** One-sided observations do not generally determine the reverse observer's presentation without coupling assumptions.
- **UNPROVED:** Minimal completion theorem for a general class of observers; a unique obstruction class; claimed novelty relative to established identifiability, observational equivalence, or contextual-information results.
- **Potential local-green/global-red failure:** Each visible screen may be locally accurate while the UI invites globally invalid inferences about the other participant's stable attributes. This requires a specified user interpretation, app contract, and test before calling it an actual product defect.

## 9. Relation to research programme

This note belongs with **WDP** (witnessed distinction and observer-relative families), **Projection–Obstruction** (information lost under a projection), **LGGR** (locally valid presentation versus unauthorized cross-context inference), and the **Sharp Observer-Completion** target (minimum extra witness to make a query identifiable).

### One-line research anchor

> A-side witnesses of B's context-dependent presentations do not, without an additional coupling law or B-side receipt, determine B's presentation of A.

**Provenance:** Working formalization developed in conversation after the user's report of DOWN Group Play visibility behavior on 2026-10-30. It is a research hypothesis and finite mathematical note, not yet a peer-reviewed novelty claim.
