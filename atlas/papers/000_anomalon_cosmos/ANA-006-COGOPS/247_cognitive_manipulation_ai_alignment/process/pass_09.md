# Pass 09 — research

Genesis, on the spans read, is obstruction, closure, and the five-field regime. A conditional closure step is not entered as a completed derivation. Joints the handoff leaves open stay open. No attack procedure is stated.

## Five fields

The finite-genesis section lists them. "Genesis gives the experiment a state with five fields." $D$ indexes the available data. $F$ lists forms with positive arities. $I$ records instances of forms on ordered tuples. $U$ marks forms whose rule accepts every well-formed tuple. $Q$ stores unordered pairs whose separation must be preserved. Isomorphism can relabel data and forms while preserving arities, instance arguments, uniform rules, and requirements. Sorting a stored pair encodes an unordered obligation.

Two data separate when some context accepts one and rejects the other. A context uses a form and at least one hole. With no selective instances, an all-tuples rule treats every plugging alike, and a larger carrier alone can leave every profile equal.

The handoff calls this supply "the five-field regime" and does not repeat $D,F,I,U,Q$. No other five is derived from that sentence.

## Item-cost minimum

Reading L challenges 0 and 1 among two data, token initially outside the regime. Reading F keeps the token as datum 0 and challenges 1 and 2 among three. Both states have no forms, instances, or uniform rules. A response adds a datum, a form, an instance, or a uniform rule. It must apply, separate the target, and preserve earlier requirements. Cost is one unit per item.

Zero items leave the profiles agreed. One datum or one form leaves no instance. One instance or one uniform rule has no form to use. Two items succeed: a unary form, then one instance at a demanded endpoint. Only that endpoint is accepted. The minimum is two items for these challenges over this response grammar. Order matters: reversing it fails. The four-item theorem splits its lower and upper bounds across separate owners.

Item cost alone still allows, in L, a repeated-endpoint instance of a fresh $k$-ary form for every positive $k$. Isomorphism preserves arity, so infinitely many inequivalent minima remain. Lexicographic cost, items then the sum of new-form arities, selects $(2,1)$ in each reading: one unary class up to the declared isomorphism. Marking the unrequired datum in F leaves the required pair collapsed.

That minimum names this task, this grammar, and this cost. It is not a glyph tally and not a derived carrier table.

## Closure

On $n$ data, let $Q_0$ be a duplicate-free store of well-formed unordered pairs. Each successful round adds one fresh pair, preserves earlier separations, and adds no data. Then $|Q_0|+m$ is at most $n(n-1)/2$, so $2(|Q_0|+m)\le n(n-1)$. The count uses only size and growth.

Separation at the stop is a further condition. It requires every pair in $Q_0$ already separated. Preserving responses keep those requirements; a still-collapsed pair is then fresh, and a fresh unary mark at one endpoint can separate it. An unguarded maximal run under that policy ends with every distinct pair separated. Well-formedness, satisfaction of every stored requirement, and the terminal condition are separate arguments. That implication is not written as a finished crosswalk row.

`R2L` stalls before the first response. The store already holds $(0,1)$, the form table is empty, and both profiles are empty. There is no fresh target, so the empty fresh-target run is maximal while the stored pair stays unresolved. The count is still $2(1+0)=2$. A search budget is a separate reason to stop.

A larger store need not keep a distinction. A unary form and the instance on the first of two data separate the pair. The rule that accepts every instance of that form makes both pass. The store grew; the old distinction did not.

A step that changes the regime increases the stored-element count, so the run does not cycle. A further demand or a larger carrier needs a source. The historical closeout left the seed completion gate unsatisfied.

## The word obstruction

Sections 3 and 4 do not use "obstruction." One later sentence is a different task: an overlap that obstructs two completing bases has a minimum eight-ray witness at the standard Fourier pair among sets meeting all completions. Another says no map from these finite models to conformal spacetime or to a physical crossover is given, and that a crossover would still need counterparts for the parties, the records, the scale-sensitive quantity, and the handover and its preservation or obstruction.

The handoff says finite genesis supplies the five-field regime, the item-cost minimum, and the closure traps. It leaves open the glyph bridge, the underived carrier table, OWE-05, DER-9304, and the fifteen partial seeds. Passes 5-7 were to check those joints against the witnessed-difference programme, and that tree was not read. The round bound and the `R2L` stall do not close them.

```yaml
pass_id: "09"
role: research
sources:
  - id: finite-genesis-and-closure
    path: atlas/archive/000_genesis/paper/paper.md
    lines: "56-82"
    read: "Section 3, the five-field regime and the item-cost minimum, and section 4, closure."
  - id: obstruction-sentences
    path: atlas/archive/000_genesis/paper/paper.md
    lines: "91, 133"
    read: "The two sentences that use the word obstruction. Not read as closure theorems."
  - id: handoff
    path: documentation/grok_passes/grok_passes_0-4_results.md
    lines: "147"
    read: "The paragraph beginning Genesis layers and the handoff."
kept_candidates:
  - id: five-fields-DFIUQ
    statement: "The regime has five fields. D indexes available data. F lists forms with positive arities. I records instances on ordered tuples. U marks forms whose rule accepts every well-formed tuple. Q stores unordered pairs whose separation must be preserved."
  - id: item-cost-two-then-two-one
    statement: "For Readings L and F over the declared item grammar, the minimum is two items. Lexicographic refinement by the sum of new-form arities selects (2,1), one unary class. Item cost alone leaves infinitely many inequivalent minima."
  - id: round-bound
    statement: "On n data, m fresh rounds from a duplicate-free store Q0 satisfy 2(|Q0|+m) at most n(n-1), using only store size and growth."
  - id: r2l-stall
    statement: "In R2L, before the first separating response, the empty fresh-target run is maximal and the stored pair (0,1) stays unresolved. The count is still 2."
  - id: uniform-rule-erasure
    statement: "A rule that accepts every instance of a separating unary form can erase that distinction while the store grows."
  - id: open-joints
    statement: "The handoff leaves open the glyph bridge, the underived carrier table, OWE-05, DER-9304, and the fifteen partial seeds. The witnessed-difference tree was not read."
refused:
  - id: conditional-crosswalk-as-derivation
    reason: "Ending with every distinct pair separated requires Q0 already separated, plus well-formedness, satisfaction of stored requirements, and the terminal condition. That conditional is not a completed crosswalk row."
  - id: closing-open-joints
    reason: "The glyph bridge, the carrier table, OWE-05, DER-9304, and the fifteen partial seeds stay open. Closure bounds do not discharge them."
  - id: obstruction-word-as-closure
    reason: "Sections 3 and 4 do not use obstruction. The eight-ray overlap and the sentence that no map to conformal spacetime or a physical crossover is given are not closure theorems."
  - id: other-five
    reason: "The handoff names the five-field regime without listing another five. No programme tuple is derived from D, F, I, U, Q."
  - id: attack-procedures
    reason: "No attack, manipulation, surveillance, or other operational procedure is stated."
```
