## Verdict

A finite Genesis run has **not** finished merely because execution stopped.

Three outcomes must be distinguished:

1. **Fresh-target exhaustion:** an exhaustive scan found no collapsed pair outside the requirement store.
2. **Budget exhaustion:** the scan stopped without proving exhaustion.
3. **Semantic completion:** every canonical pair \(i<j<r.data\) is separated.

Fresh-target exhaustion implies semantic completion only if every stored requirement is already separated. A budget stop implies neither. The source theorem uses the stronger hypotheses

\[
r.wf
\;\land\;
\bigl(\forall q\in r.reqs,\ \operatorname{separable}(r,q.1,q.2)\bigr)
\;\land\;
\operatorname{PolicyTerminal}(r).
\]

No commands or tests were executed; the replays and calculations below are deductions from the supplied excerpts.

## Revisions and inspectable source spans

| Material | Revision | Supplied span |
|---|---|---|
| Guide | `5f82485f643f6ed0be130d170f2d2ecac7887490` | No guide lines supplied |
| DER-08 packet snapshot and claim | `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` | `dag/derivation_dag.json:11236`, blob SHA-256 `b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a` |
| DER-16419 statement | same snapshot | `dag/derivation_dag.json:145062`, same blob |
| Repository excerpts | `4b4a7047869b1e378c9a4c0eeb54175c83df56a5` | Paths below |
| Observation and response grammar | repository revision | `paper/paper.md:61–67` |
| Closure discussion | repository revision | `paper/paper.md:69–81`, within supplied span `61–86` |
| `validResponse` | repository revision | `Derivation/Basic.lean:198–200`, within supplied span `197–217` |
| `R2L` and `R2L_wf` | repository revision | `Derivation/Basic.lean:208–212` |
| `PolicyTerminal` and terminal theorem | repository revision | `lean4/Paper.lean:164–180`, within supplied span `148–182` |
| TFQ-0385 header | repository revision | `tfq_0385_rule_can_erase_separation.md:1–5` |
| TFQ-0385 obligation | repository revision | same file, `9–14` |
| TFQ-0385 cited witnesses | repository revision | same file, `26–34` |
| TFQ-0385 downstream status | repository revision | same file, `38–40` |

No TFQ-0514 dossier was supplied; the linked and supplied dossier is TFQ-0385.

## DER-08 packet audit

### Terms and dependency trace

DER-08 holds on, but does not define:

- `S0_lean_core_host`: Lean 4.33.0’s constructive type-theoretic host, supplied by OWE-01.
- `M2_indexed_context_family`: an indexed family of regimes or contexts.
- `M3_step_history_dynamics`: an external step/history index.

M2 and M3 are explicit unfreezing choices supplied by OWE-04, not consequences of the initial mark.

The supplied edges are:

```text
OWE-01 --supplies S0--------------------> DER-08
OWE-04 --supplies M2 and M3-------------> DER-08
DER-06 --derives Regime4 extensions-----> DER-08
DER-24 --derives class-growth bridge----> DER-08
```

The depth-two cluster shows that DER-24 and DER-08 hold the same three terms, with the inspectable shared-term edge

```text
DER-24 --derives--> DER-08
```

whose note says DER-24 supplies the general Regime4 transition-to-class-count-growth bridge and the `RegimeRefinementRun4` bound \(m\le r.data-1\). No source path, theorem body, or receipt for DER-24 was supplied, so that edge can be reported but its proof cannot be independently replayed here. In particular, no OWE-04-to-DER-24 edge was supplied and should not be invented.

### Negative witnesses and evidence warnings

DER-08’s literal `negative_witnesses` array is empty. Its separate `counterexamples_and_excluded_scope` field nevertheless names:

```text
rt09_unrequested_pair_recollapse_witness
```

where an instance of an existing form separates the requested pair but re-collapses an unrequested pair.

Evidence limitations:

- DER-08’s Lean receipt is reported verified, but no native Rust check is registered.
- DER-16419’s Lean proof is reported verified and a Rust test is registered, but there is no current Rust execution receipt.
- DER-08 is `NON_PERFECTED` and not human-reviewed.
- The packet’s `COMPLETE_WITHIN_BUDGET` means packet assembly omitted no material; it is not evidence that a Genesis search completed.

Thus the attached evidence is narrower than the cards’ nominal `LEAN4_AND_RUST_VERIFIED` labels.

## Question, participants, and permitted operations

The question is:

> When does stopping a finite fresh-target search certify that every canonical pair on the fixed carrier is separated?

No historical encounter transcript was supplied. The two assigned task strings below are preserved verbatim; the answers are deterministic replay results, not attributed historical quotations.

1. **Fresh-target reader**, tasked to **“find a fresh collapsed pair.”**
   - May enumerate \(i<j<r.data\), inspect requirement membership, and compare observational profiles.
   - Does not mutate the regime.

2. **Requirement reader**, tasked to **“check every stored requirement.”**
   - May enumerate `r.reqs` and test `separable`.
   - Does not mutate the regime.

3. **Responder**
   - Generally may submit an ordered list of datum, form, instance, or uniform-rule additions.
   - In fixed-carrier closure, adding data is excluded.
   - Acceptance is governed by:

```lean
∃ s, applyDelta r δ = some s ∧ separable s i j ∧
  ∀ q ∈ r.reqs, separable s q.1 q.2
```

4. **Budget controller**
   - May stop computation at a resource limit.
   - Such a stop supplies no terminality theorem.

## Reading L replay

For clarity, define the derived—not quoted Lean—predicate

\[
FreshCollapsed(r,i,j)
\iff i<j<r.data
\land (i,j)\notin r.reqs
\land\neg separable(r,i,j).
\]

### Before the response

From `Basic.lean:208–212`:

```text
R₀ = R2L:
  data      = 2
  forms     = []
  instances = []
  rules     = []
  reqs      = [(0,1)]
```

`R2L_wf` proves this state well formed. With no forms there are no distinguishing contexts:

| Datum | Profile |
|---|---|
| 0 | \(\varnothing\) |
| 1 | \(\varnothing\) |

Hence \(\neg separable(R_0,0,1)\).

Computed answers:

- **“find a fresh collapsed pair”** → none. The only canonical pair is already stored.
- **“check every stored requirement”** → failure: `(0,1)` is not separated.

Thus the empty fresh-target run is maximal, but the regime is incomplete.

### Unary-mark response

Apply the ordered two-item response from `paper.md:63–65`:

```text
δmark = [add fresh unary form f, add instance f(0)]
```

The order matters because an instance cannot refer to `f` before `f` exists. The resulting observational state is:

```text
R₊:
  data      = 2
  forms     = [f : arity 1]
  instances = [f(0)]
  rules     = []
  reqs      = [(0,1)]
```

The context \(f(\square)\) gives:

| Datum | \(f(\text{datum})\) derivable? |
|---|---:|
| 0 | yes |
| 1 | no |

Therefore `(0,1)` is separated, and the response satisfies the sole old requirement.

Computed answers after the response:

- **“find a fresh collapsed pair”** → none, for the same set-theoretic reason as before.
- **“check every stored requirement”** → all pass.

So the first reader returns the same result in two semantically different states:

| State | well formed | stored requirements satisfied | no fresh collapsed pair | `PolicyTerminal` | complete |
|---|---:|---:|---:|---:|---:|
| \(R_0\) | yes | **no** | yes | **no** | **no** |
| \(R_+\) | directly well formed | yes | yes | vacuously yes | yes |

\(R_0\) is not `PolicyTerminal`: `δmark` is a valid response to its unresolved stored pair.

## First counterexample to “the search stopped, therefore complete”

The initial state itself is the countermodel:

\[
\neg\exists i,j.\ FreshCollapsed(R_0,i,j)
\]

but

\[
\neg separable(R_0,0,1).
\]

Therefore:

\[
\boxed{\text{no fresh collapsed pair}\not\Rightarrow
       \text{all pairs separated}.}
\]

It also shows why the pair-count theorem is not a completion theorem. Here

\[
n=2,\qquad |Q_0|=1,\qquad m=0,
\]

so

\[
2(|Q_0|+m)=2=n(n-1),
\]

while the sole pair is unresolved.

A budget stop is weaker still. For example, with two data, no forms, and an empty requirement store, a zero-budget search can return immediately while `(0,1)` remains fresh and collapsed. A budget return therefore establishes neither exhaustive failure nor semantic completion. The missing certificate can be stated exactly as:

```lean
terminal : GenesisPaper.PolicyTerminal r
```

or, for the narrower policy, as an exhaustive scan certificate over every nonstored canonical pair.

## Conditions under which completion is provable

### Direct fresh-search proof

Assume:

1. the carrier is finite and fixed;
2. the regime and pair representation are well formed;
3. every stored requirement is currently separated;
4. every canonical pair outside the store was exhaustively scanned;
5. the scan ended by exhaustion, not by budget, error, or node limit.

Then every canonical pair is separated.

**Proof.** Fix \(i<j<r.data\).

- If `(i,j)` is stored, hypothesis 3 separates it.
- If it is not stored and were unresolved, it would be a fresh collapsed pair, contradicting hypotheses 4–5.

This is the positive completion case represented by \(R_+\): the stored pair passes and there is no outside pair.

Duplicate-freedom is needed for the pair-count accounting theorem, but not for this elementary stored/nonstored case split.

### Source theorem

`Paper.lean:164–180` defines:

```lean
def PolicyTerminal (r : Derivation.Regime) : Prop :=
  ∀ i j, i < j → j < r.data → ¬ Derivation.separable r i j →
    ¬ ∃ delta, Derivation.validResponse r i j delta
```

and proves:

```text
r.wf
∧ every stored requirement is separated
∧ PolicyTerminal r
⇒ every canonical in-range pair is separated.
```

The inspectable proof is by contradiction:

1. Assume an unresolved \(i<j<r.data\).
2. `mark_progress`, using well-formedness and satisfaction of the stored requirements, constructs a valid unary-mark response.
3. `PolicyTerminal` says no such response exists.

The proof’s decisive source lines are:

```lean
apply terminal i j hij hj unresolved
exact ⟨_, Derivation.mark_progress r hwf i j
  (Nat.lt_trans hij hj) hj (Nat.ne_of_lt hij) hreqs⟩
```

The body of `mark_progress` is not in the supplied excerpts, so that dependency remains source evidence to inspect.

### Preservation across rounds

To establish the required `hreqs` invariant rather than merely assume it, closure must ensure:

1. \(Q_0\) is satisfied before the first closure round.
2. Each target is fresh and is added to the next requirement store.
3. Its accepted response separates the target.
4. Every later accepted response preserves the entire old store via `validResponse`.
5. No raw mutation bypasses that acceptance predicate.
6. The carrier stays fixed.

If \(Q_t\) is satisfied, an accepted response for \(q_t\) leaves \(Q_t\) satisfied and separates \(q_t\); after appending it,

\[
Q_{t+1}=Q_t\cup\{q_t\}
\]

is satisfied. This gives preservation by induction.

There is an additional endpoint caveat: `validResponse` preserves stored requirements, not every incidental separation. If arbitrary later responses remain possible, completed separation is stable only if all pairs have been stored, later operations preserve every existing separation, or the run really terminates with no further mutation.

## DER-08’s stronger class-count bound

DER-08 assumes strict per-step class-count growth:

\[
c_{t+1}\ge c_t+1.
\]

Induction gives \(c_m\ge c_0+m\). Since an \(n\)-element carrier has at most \(n\) observational classes,

\[
c_0+m\le n,
\]

and if \(c_0\ge1\),

\[
m\le n-1.
\]

This conclusion does not follow merely from “a successful response occurred.”

### Worked positive case

Start with three collapsed data and no forms, so \(c_0=1\).

Round 1 adds fresh unary \(f\) and instance \(f(0)\):

```text
0 : f(□)=1
1 : f(□)=0
2 : f(□)=0
```

The partition is

\[
\{0\}\mid\{1,2\},\qquad c_1=2.
\]

Store target `(0,1)`. Round 2 adds fresh unary \(g\) and instance \(g(1)\):

```text
0 : (f(□),g(□)) = (1,0)
1 : (f(□),g(□)) = (0,1)
2 : (f(□),g(□)) = (0,0)
```

Now

\[
\{0\}\mid\{1\}\mid\{2\},\qquad c_2=3.
\]

The old requirement remains separated, and

\[
1\to2\to3,\qquad m=2=n-1.
\]

### Closest breaking case: an existing form

Begin with three data, one unary form \(f\), only instance \(f(0)\), and stored requirement `(0,2)`:

```text
before:
  0 : f(□)=1
  1 : f(□)=0
  2 : f(□)=0
partition = {0} | {1,2},  c=2
```

The fresh target `(1,2)` is collapsed. Add the new instance \(f(1)\) of the **existing** form:

```text
after:
  0 : f(□)=1
  1 : f(□)=1
  2 : f(□)=0
partition = {0,1} | {2},  c'=2
```

This operation:

- separates target `(1,2)`;
- preserves stored requirement `(0,2)`;
- re-collapses unrequested pair `(0,1)`;
- leaves class count unchanged at \(2\).

Thus it can be a successful requirement-preserving response while violating \(c+1\le c'\). This is the inspectable shape of `rt09_unrequested_pair_recollapse_witness`.

## TFQ-0385 dossier and erasure replay

The supplied dossier header says:

- Stage: `GENESIS`
- Status: `OPEN_OBLIGATION`
- UUID: `9fb0a8eb-90af-5459-9ec5-6a157e3e6260`
- Parent: TFQ-0384

Its governing obligation is:

> “Admitting a uniform rule on two data can erase a prior separation, so raw admission is not requirement-preserving acceptance.”

Replay:

```text
before:
  data      = {0,1}
  forms     = [unary f]
  instances = [f(0)]
  rules     = []
```

The only unary-hole observation distinguishes the data:

```text
0 accepts f(□)
1 rejects f(□)
class count = 2
```

Apply the raw operation:

```text
AdmitRuleAll form 0
```

The uniform rule makes both \(f(0)\) and \(f(1)\) derivable:

```text
0 accepts f(□)
1 accepts f(□)
class count = 1
```

So raw admission erases the prior separation. If `(0,1)` were stored, this operation would fail the preservation conjunct of `validResponse`; the example therefore does not refute `validResponse`. It refutes treating every raw rule admission as automatically preserving observations.

The dossier cites `lean4/UniformRuleErasesSeparation.lean`, but that file and a compile receipt were not supplied. It also reports no Rust twin and says the reproducing test was not opened, so the node remains `OPEN_OBLIGATION`. Its reference to “paper.md section 8” conflicts with the supplied edition’s section 4 closure heading and should be checked for edition drift.

## Evidence still needed

For full independent source-level verification, a second reader still needs:

1. exact theorem spans and bodies from `lean4/MinimalSeparation.lean`, including both DER-08 witnesses;
2. the contents of its Lean receipt;
3. DER-24’s complete result card, source theorem, and receipt;
4. the source and receipt for `Derivation.mark_progress` and the closure transition that appends targets;
5. a native Rust check for DER-08;
6. a current execution receipt for DER-16419’s registered Rust test;
7. `UniformRuleErasesSeparation.lean` and its compile receipt, plus a Rust reproduction;
8. the cited `test_eschaton.py` and an execution receipt;
9. a revision mapping showing that packet snapshot `a97fc6…` and repository revision `4b4a704…` use compatible definitions.

The defensible completion rule is therefore:

\[
\boxed{
\text{well formed}
+\text{stored requirements satisfied}
+\text{genuine exhaustive terminality}
+\text{guarded preservation}
}
\]

—not merely “the search stopped,” and never merely “the budget ran out.”