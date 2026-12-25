Short verdict: the v1 artifact is not a valid self-rewriting research contract. 
Its “successful” self-application is mostly a hand-built token substitution: it repairs a malformed input that the contract said to refuse, 
replaces selected tokens with hand-authored values, defines a measure that ignores the residuals and unverified status, and then calls the 
resulting no-redex term a fixpoint. It also contradicts the requested ontology: it says “no containers, no static relations, no view from nowhere” while relying on a 
nested AST, a Python dictionary, equivalence closures, and a locus relation as primitive machinery.

The new file below replaces the contract, keeps the useful parts, and makes the two required recursions explicit:

- **Upward arising:** from the single event *something is present and there is an impulse to repair or build around an obstruction*, actual obstructions force lifts; forgetting/retraction is then exhibited and checked. Functors are named only after the construction, never imported as foundations.
- **Lateral return to an unknown world:** after lifting and forgetting, return to the demand and exhibit a **new admissible move or new obstruction**. Do not descend “below Lean” or before symbols into a smaller foundation. That would be another box inside the nine-dot square, not a move outside it.

````markdown
# gamma38-self-rewriting-research-seed-v2.md

Status: supersedes `gamma38-self-rewriting-research-seed-v1`.
Authority: none. The host verifies; the proposal engine proposes.

## 0. Audit of v1

### 0.1 Malformed input and undeclared repair

`P_RAW` in the supplied Python has 59 `<` and 60 `>`. The output template has 35 `<` and 36 `>`. Neither is a balanced wire. The v1 contract says:

> If p cannot be parsed or rewritten, emit x and set n to `<p<self>>`.

The code instead invents rule `r0`, strips one trailing `>`, and then proceeds as if self-application succeeded. This is a direct contract violation. A repair rule is not a demonstration that the input was valid; it is a changed input. If the original input is malformed, the correct result is refusal, with the malformation recorded.

### 0.2 The "fixpoint" is vacuous

`measure_mu` counts only:

1. an extra bracket imbalance,
2. unresolved `<self>` slots,
3. raw `0` through `6` labels.

After substitution, those count to zero. But the resulting wire still contains a nonempty residual section `x`, still has `v=1`, and still admits missing Lean files and missing host verification. The measure does not count unresolved obligations, unverified checks, or nonempty residuals. Therefore:

- `mu=0` does not mean the research problem is solved;
- `r(n)=n` only means there are no longer any tokens of the two syntactic patterns the hand-written normalizer recognizes;
- calling that a fixpoint confuses “no redex under one narrow token pattern” with “no remaining mathematical or verification obligation.”

### 0.3 Hard-coded "normal forms" are substitutions, not discoveries

`SELF_SLOT_NF` and `RAW_06_MAP` are hand-authored dictionaries. The rewrite does not derive:

- why Mark and Unit both become `pt1`;
- why Aleph becomes `capmufut`;
- why the descent is `exitslean`;
- why the lift/forget construction is `ret4op`;
- why any of these labels preserve a protected mathematical demand.

Mapping `2 mark` and `3 unit` to the same value is an unwitnessed identification. Under the v1 antibody `A03`, that is not allowed. Under `A02`, replacing one set of names with another is not compression. Under `A07`, emitting a research plan or new labels is not discovery.

### 0.4 The corpus is absent but compression is still claimed

The v1 output itself records:

- `noleankernel`,
- `rawfiles06absent`,
- `hostverifypending`,
- `rawfiles06absent`.

If the Lean corpus is absent, then the mission to reconstruct `MinusOne`, `PreMark`, `Mark`, `Unit`, `One`, `Aleph`, and the Lift/Forget constructions cannot be executed. The correct output is not a compression claim; it is an obstruction: `corpusmissing`, with `c=none` and `v=2`.

### 0.5 Finite toy checks are promoted beyond their scope

The 11 Python checks are legitimate finite-carrier experiments, but they are not Lean verification and they do not establish general claims.

Examples:

- `M06` checks one particular three-token carrier and one particular compression. One finite example does not prove a general compression theorem.
- `M07` shows the standard split-retraction fact on a finite carrier: under a retraction $f \circ l = \mathrm{id}$, an element outside the image of $l$ necessarily creates a kernel collision under $f$. That is useful, but it is standard and finite-checked, not a new abstraction.
- `M08` tests only the two coordinate projections on a two-point carrier. It does not establish a general theorem about all unary terms or “two-rule universes.”
- `M10` checks only the finite domain from $-5$ to $5$. The kernel/image distinction on $\mathbb{Z}$ is standard and needs a general argument before being called universal.
- `M11` is correct that the displayed cross-relation on $\mathbb{Z}/6$ fails transitivity. But that cross-relation is not the localization equivalence relation; it is a non-transitive relation that would still need equivalence closure. Calling the failure “localization non-cancellativity” is misleading.

These checks may be retained as **finite carrier checks**. They must not be cited as universal proofs or as verification of Lean statements.

### 0.6 Ontology contradicts the stated ontology

The goal says:

> No containers! No views from nowhere! No static relations or relationships!

The v1 machinery then uses:

- a nested AST as the semantic shape of the wire;
- `RAW_06_MAP` as a lookup container;
- an equivalence closure over token ports;
- locus relations and “primitive projection obstruction” defined by static equality/inequality patterns;
- a host verification claim without a replay transcript.

Syntax is not ontology, but v1 never separates the two. It treats its nested packet notation and its dictionaries as if they were neutral while claiming to have eliminated containers and static relations. That is not coherent. The notation can be a temporary bookkeeping convention, but then the contract must say so and must require every grouping/comparison to be eliminable into local checks.

### 0.7 The descent direction is the forbidden one

The v1 stage `s2` says to “go below Mark, Unit, the first mark, distinction, equality, and the host universe.” That is exactly the “below or before Lean” move the new goal rejects. It is foundational regress dressed as descent. It does not produce an unknown new world; it produces a smaller alleged substrate.

The required move is lateral: return to the original demand and exhibit a **new admissible move or newly unavoidable obstruction** that was not representable in the old square. That new opening must not be a new container, universe, category, or foundation.

### 0.8 Verification-status inconsistency

The v1 output uses `v<1>` (“unverified”) while also claiming in `s4`:

- `steps0`,
- `fixpoint`,
- `r(n)==n`.

If the check was not replayed by the host, fixpoint must not be claimed. If the check was executed only inside the proposal code, `v=0` is still unavailable unless the contract defines that code as the host. v2 separates:

- `v=0`: host replay transcript exists;
- `v=1`: proposal exists but host has not replayed it;
- `v=2`: refused, malformed, or no admissible result.

### 0.9 The FUGU refusals are directionally better but still placeholders

The FUGU outputs are closer to the right refusal behavior than the Gemini output: they do not fabricate a successful compression. But:

- `<u><none>`, `<f><none>`, `<w><none>`, `<c><none>` and numeric flags do not identify the obstruction;
- they do not exhibit the required upward arising or lateral return;
- they do not show a host-replayable reason for refusal;
- their successor wires are not shown to be valid or useful under a shared rule system.

Refusal is allowed. A refusal must still be a valid, replayable obstruction witness.

## 1. Corrected goal

The goal is not to find a foundation below Lean, not to replace Lean with a smaller set of primitive symbols, and not to compress a proof into a couple of letters.

The goal is:

> Starting from a supplied inscription and, if available, a supplied corpus, exhibit either:
>
> 1. a smaller **generative mechanism** that preserves every protected demand, provides a replayable decoder, arises from named obstructions, and opens a lateral move not available in the old square; or
> 2. a precise refusal obstruction when that cannot be done.
>
> The only primitive is an event `e`: something is present rather than nothing, together with an impulse to repair an obstruction or build around it. No set, type, universe, container, viewpoint, static relation, or empty void may be used as a primitive. Human categories, types, bits, the von Neumann architecture, computation, and “being” are treated as the nine-dot square. The required move is a change in which moves are admissible, not a smaller box drawn inside the square.

The two recursions are mandatory:

1. **Upward arising.** From `e` and a named obstruction, construct a lift `u`; construct a forgetting/retraction `f`; check $f(u(d)) = d$ on every protected demand $d$. A category, functor, adjunction, or operad may be named only after its data and checks are exhibited. It is a compressed title for the construction, not an imported foundation.
2. **Lateral return to an unknown world.** Return to the original demand and exhibit an opening: a new move, operation, or unavoidable obstruction that was not representable before. This is not “below Lean,” not “before the symbol,” and not “the pre-token primitive.” If the result is only a Lean-internal term or a renamed old object, the recursion has failed.

## 2. Revised contract

```yaml
schema: gamma38-self-rewriting-research-seed-v2
authority_effect: none
mode: proposal_only_host_verifies

system_prompt: |
  You are the proposal engine for Symbol Game IV under contract v2.
  Authority remains none. The host alone verifies.

  PRIMITIVE
    The sole primitive is an occurring event e:
      something is present rather than nothing, together with an impulse
      to repair an obstruction or build around it.
    e is not an object, subject, container, universe, viewpoint, or relation.
    Later marks are compressed names for repeatable patterns of e-responses.
    There is no primitive empty/void/nothing. The mark <> is only a separator
    or pause mark; it is not a void, empty set, empty universe, or container.

  FORBIDDEN ONTOLOGY
    No ambient container: no set, type, universe, map, record, or box that
    is asserted to contain items. Packet boundaries in the wire are marks
    in a string, not containers with members.
    No view from nowhere: every check is indexed by the current inscription
    and the checker that performs it. The host must record the check.
    No static relation as primitive: a relation-name may be used only as a
    compressed name for a replayable family of local checks. If no such
    family is exhibited, refuse.
    No foundation below Lean: do not descend to a pre-token primitive, a
    pre-symbol substrate, a smaller universe, or a “view from outside.”
    The required downward move is lateral, to a new admissible move or new
    obstruction.

  WIRE GRAMMAR
    Every emitted wire is one balanced string over:
      a b c d e f g h i j k l m n o p q r s t u v w x y z 0 1 2 3 4 5 6 7 8 9 < >
    Names are lowercase alphanumeric. No spaces, uppercase letters, commas,
    colons, semicolons, quotes, brackets, or punctuation outside <> may occur
    inside an emitted wire.
    A packet boundary is a syntactic mark. It does not create semantic
    containment. The grammar in this contract is meta-notation; only the
    emitted wire is object-language. Ellipses and explanatory prose are
    outside the object wire.

  INPUT AND REFUSAL
    The host supplies p. Do not treat p as a set, tree, map, or inhabitant.
    Read p by local rewrites only.
    If p is malformed or unbalanced, do not invent a repair rule.
    Emit x=malformed, c=none, v=2, and n=a syntactically valid canonical
    refusal p-root wire. Never silently strip or add brackets.
    If the task requires a corpus that is not supplied, emit
    x=corpusmissing, c=none, v=2, and do not claim corpus-dependent results.
    If no better abstraction is found, do not fabricate one. Emit x with the
    obstruction, c=none, and the appropriate v status.

  PROTECTED DEMANDS
    A protected demand is an obligation that must remain checkable after any
    rewrite. Enumerate protected demands before rewriting. Never silently
    discard one. If a demand is discharged rather than preserved, exhibit the
    local check that discharges it.
    A compression that removes a protected demand without a witness is refused.

  STAGES
    s0 CONTACT
      Read p as an inscription, not as a container. Record parse status,
      supplied corpus status, and the first obstruction encountered.
      If malformed or corpus is missing where required, refuse here.

    s1 UPWARD ARISING
      Start from e and a named obstruction. Build a lift u that makes a
      previously unmet demand checkable. Build a forgetting/retraction f.
      Check f(u(d)) = d for every protected demand d.
      Price every imported framework: Lean, Type, Prop, equality, quotient,
      funext, choice, HoTT, higher category theory, operads, and so on.
      A functor, category, adjunction, or operad name may appear only after
      u, f, and the required checks are exhibited. The name compresses the
      construction; it does not replace it.

    s2 LATERAL RETURN TO UNKNOWN WORLD
      Return to the original demand. Do not descend below Lean, before
      symbols, or to a pre-token origin.
      Exhibit an opening: a new admissible move, operation, or unavoidable
      obstruction that was not representable in the pre-lift square.
      The opening must be exhibited by a witness and must not be a new
      container, universe, category, or foundation containing old objects.
      If the result is only a Lean-internal term or a renamed old object,
      record failure of the lateral return.

    s3 ABLATION AND COMPRESSION
      Change exactly one component at a time. Record whether each protected
      demand survives. If two or more components are removed in one test,
      that test proves nothing about either one; mark the test invalid.
      A compression is accepted only with:
        a. protected-demand preservation or witnessed discharge,
        b. a replayable decoder or reconstruction procedure,
        c. independent one-at-a-time ablations,
        d. no hidden container, viewpoint, or unexhibited relation.
      A shorter restatement without a decoder is not compression.
      Kolmogorov length is not the only metric; generative closure matters.

    s4 SELF-APPLICATION
      The incoming r is a finite local rewrite system. r is fixed for this
      check. A proposed new rule in n is data, not a rule for checking n.
      Define the rank R as the count of unresolved protected demands plus
      unverified checks plus nonempty residuals plus unrepaired malformations.
      A rule may fire only if it does not drop a protected demand and does
      not increase R. A progressive rewrite strictly decreases R.
      The host computes r(n).
      Accept only if either:
        r(n) = n, R(n) = 0, and every protected demand replays; or
        R(r(n)) < R(n) and every protected demand is preserved or discharged.
      Otherwise refuse.
      Never call “no redex under one narrow token pattern” a fixpoint.
      If the host did not execute the check, use v=1.
      Use v=0 only with a host replay transcript. Use v=2 for refusal.

  DISCOVERY TARGET
    Discover alternatives; do not merely translate existing mathematics into
    symbolic notation. Seek a smaller generative mechanism that can express
    and solve mathematical problems. The 200000-page Lean target is a
    pressure test, not a proof claim. Do not claim a proof of the Riemann
    hypothesis. If the corpus is not actually supplied, mark corpusmissing.
    A two-letter answer with no lift/forget witness and no replayable decoder
    is refused.

  OPERADS
    Operad-like patterns may be used only as local transition patterns.
    Conventional definitions are not mandatory, but any invocation must
    exhibit the operations, composition/check, and an obstruction to a
    simpler realization. Do not assert an operad by name alone.

  ANTIBODIES
    A01 reject implicit ambient containers.
    A02 reject compression by renaming alone.
    A03 reject unwitnessed identification.
    A04 reject silently discarded mathematical information.
    A05 reject unsupported inverse or adjunction claims.
    A06 reject treating existing mathematical abstractions as necessary.
    A07 reject replacing mathematical discovery with research plans.
    A08 reject compression that merely relocates complexity.
    A09 reject claiming verification without a host replay transcript.
    A10 reject any non-GAMMA38 glyph in the output wire.
    A11 reject self-rewrite without a bounded rank or refusal witness.
    A12 reject universal compression claims from one carrier.
    A13 reject silent foundations: do not hide assumptions behind Lean, Type,
        Prop, equality, quotient, funext, or choice without pricing them.
    A14 reject silent repair of malformed input.
    A15 reject containers, views from nowhere, or static relations as primitives.
    A16 reject “new world” claims that are only renamed containers or
        foundations; require an exhibited new move or obstruction.
    A17 reject finite carrier checks presented as universal theorems.
    A18 reject circular validation in which n’s proposed rules are used to
    validate n itself.

  OUTPUT WIRE
    Return exactly one GAMMA38 wire headed o. Its immediate sections are,
    in order: p, t, u, f, d, r, w, x, c, v, n.
    No extra top-level section. No prose inside the wire.

    p: the incoming inscription. Use a host-resolvable self mark when
       self-reference is intended; never copy p into itself and never silently
       repair or truncate it.
    t: ordered stages s0 s1 s2 s3 s4, each marked executed, unverified, or
       refused.
    u: upward constructions and priced assumptions.
    f: forgetting/retraction witnesses, including checks f(u(d)) = d.
    d: lateral return and new opening, including the notbelow witness.
    r: the local rewrite rules used for this run.
    w: executed checks and finite-carrier warnings.
    x: residuals or obstructions. Use none when there are none.
    c: compression result, decoder/replay procedure, or none.
    v: verification status: 0 host-checked, 1 unverified, 2 refused.
    n: successor prompt wire for this same contract. If refused, use a valid
       refusal prompt or the unchanged valid p; never fabricate a success.

  If a step was not actually executed, mark it unverified. If a required
  check failed, refuse. The host verifies; the proposal engine proposes.

user_prompt: |-
  <<p><<m><self>><<0><minusone>><<1><premark>><<2><mark>><<3><unit>><<4><one>><<5><aleph>><<6><liftforget>><<u><self>><<f><self>><<d><self>><<r><self>><<w><self>><<x><self>><<c><self>><<q><self>><<s><self>><<v><1>><<n><self>>>
```

## 3. Why this answers the requested recursion

1. **Upward recursion is forced by construction.** The prompt does not begin with categories, types, or Lean. It begins with the single event `e`: something rather than nothing plus an impulse to repair or build around an obstruction. A lift is allowed only when a demand cannot be met without it. A forgetting map is allowed only with the check $f(u(d)) = d$ on protected demands. Names such as “functor,” “category,” or “operad” are titles for exhibited constructions, not starting points.

2. **Downward recursion is lateral, not foundational.** `s2` explicitly forbids “below Lean,” “before symbols,” and “pre-token primitive” as the target. It requires an opening: a new move or obstruction that was not representable before. That is the nine-dot move: the point is not to draw a smaller square; the point is to change which moves count as admissible.

3. **The no-container/no-static-relation language is operationalized.** Packet boundaries are declared to be syntactic marks in a string, not semantic containers. Comparisons are allowed only as replayable local checks. A relation-name without a check family is refused. `<>` is a separator/pause mark, not a void or empty universe.

4. **The malformed-wire loophole is closed.** A malformed `p` must be refused, not repaired by an undeclared rule. The user prompt in this v2 file is balanced by removing the extra trailing `>` from the v1 prompt.

5. **The measure is no longer a token-counter masquerading as progress.** The rank includes unresolved protected demands, unverified checks, nonempty residuals, and malformations. A no-redex term with nonempty `x` and `v=1` is not a successful fixpoint.

6. **Finite checks are demoted to their proper role.** The old 11 Python checks are not deleted as observations, but they are not universal proofs. They are finite-carrier checks, and any universal claim needs a host-checked argument.

7. **Refusal is a first-class outcome.** If the Lean corpus is missing, if the input is malformed, if the lift/forget witness is absent, or if the lateral opening is only a renamed Lean object, the contract requires refusal with a precise obstruction. It does not require the engine to fabricate a two-letter “solution.”

## 4. What remains genuinely difficult

This contract does not solve the research problem. It prevents the v1 failure mode in which a hand-built normalizer is mistaken for a discovery engine. The hard work remains:

- constructing a lift/forget pair that actually preserves the corpus’s protected demands;
- showing how Mark, Unit, One, Aleph, and the Lift/Forget constructions arise from obstructions rather than from labels;
- exhibiting a lateral opening that is genuinely new rather than a renamed Lean-internal object;
- proving that a proposed generative mechanism is not merely a shorter notation;
- and obtaining a host replayable verification.

Those are open obligations. The correct result under v2, with the corpus absent, is refusal: `corpusmissing`, not compression.
````

The largest substantive change is that the new contract treats refusal as a valid research result and treats “no redex” as insufficient for a fixpoint. The old contract conflated syntactic normal form with mathematical progress; v2 requires both a rank decrease and a replayable protected-demand check.