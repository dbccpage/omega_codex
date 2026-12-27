# How low can a separation proof start?

*Aleph, Witnessed Choice, and the cost of finding two inputs*

**Start with two offers bearing the same mark.** The first uses two Boolean slots, each reporting its own value. The second uses a single slot that always reports false. Both arrive as `<>`. Only the first can supply exactly one endpoint for each Boolean value.

Can a reader who sees only the bytes tell which offer qualifies?

That question is already in [PreGenesisBridge][offers]. It also contains the last logical move of [Witnessed Choice][main]. The difference is who has to find the two offers.

**My verdict is that the OpenAI material starts too high for teaching or defining Aleph. Its size alone gives little reason to call the separation proofs over-engineered.** Aleph has the better starting point. It also has some avoidable complexity of its own. I found a case where two proofs of exactly the same Aleph statement draw on different logical assumptions, and a case where deleting an import leaves the entire core file working.

For the stronger claim, the Aleph files reviewed here leave one question under-engineered. How do we prove that *every permitted competitor* must lose a distinction that *one fixed permitted program* can recover?

## 1. The smallest useful comparison

In [`1.0.Core`][kernel], the report is what a reader receives. The demand is what the reader must recover. An obstruction is a pair of inputs on which those two tests disagree about what can safely be identified.

```text
O π q a b       means   π(a) = π(b)  and  q(a) ≠ q(b)
Factors π q     means   some d satisfies d(π(x)) = q(x) for every x
```

Apply the same decoder to equal reports and it must give equal answers. That contradicts the second half of the obstruction. This is the entire argument of `O_blocks_factors`. It needs neither finiteness nor a procedure for finding the pair.

The same argument works in both settings. The second column uses the actual [licensing conditions][license]. The third uses the inputs in [the modular proof][main].

| Question | Aleph Pre-Genesis | Witnessed Choice |
|---|---|---|
| What varies? | A complete offer, including its carrier and report | A finite input structure |
| What can the reader see? | The result of receiving the frame | The full evaluation of a fixed competitor ψ |
| Which two inputs? | `<>` with `Bool, id` and `<>` with `Unit, const false` | A grid with zero charge and one with a single charge of 1 |
| What agrees? | Both give `some .mark` | ψ returns the same `Option Bool` on both |
| What differs? | Whether the offer is licensed | Whether the fixed sentence φ accepts |
| Where does the pair come from? | Two explicitly defined offers | A theorem choosing a grid size after ψ is given |

The Pre-Genesis offers even have matching scopes. The second fails because nothing in its carrier reports true. A parser could recognize the inscription perfectly and still fail the licensing task. This is the kind of small example I would put first in an Aleph paper.

### An experiment in how much proof we need

I used Lean 4.35.0 to prove the same statement two ways against the pinned sources. Let `raw` read the frame and `valid` apply `Licensed` to the whole offer. Both proofs establish `¬ Factors raw valid`.

| Proof | Evidence used | Lean’s `#print axioms` result |
|---|---|---|
| `viaPackage` | Project the three needed facts from `pregenesis_running_pair` | `Quot.sound` |
| `fromFields` | Check the two offers directly and apply `O_blocks_factors` | No axioms |

The [packaged theorem][offers] also establishes an isomorphism to a pointed model. A client asking only about licensing inherits a dependency of that larger proof. The direct proof shows that the dependency is avoidable for this conclusion. Both proofs are printed below.

**This is a concrete instance of starting too high inside Aleph itself.** Give the obstruction its own small lemma, then use it alongside the richer model theorem. The model theorem earns its place when someone actually needs the isomorphism.

## 2. What the higher proof has to buy

The standalone [`WitnessedChoice.lean`][stub] states the target and ends in `sorry`. The repository’s [placement register][owners] points to a separate implementation. [`OAI.lean`][aggregate] imports its [`Main.lean`][main], which contains a proof body. Counting the standalone admission as the state of the modular proof would misread the repository.

The [modular statement][model] calls the zero-occurrence fragment CPT, short for choiceless polynomial time. It asks for one sentence φ that contains exactly one syntactic occurrence of witnessed symmetric choice, returns a Boolean on every finite input, and has a different set of accepted inputs from every sentence ψ with zero occurrences. The [occurrence count][count] measures syntax. A single occurrence can govern many steps.

Three obligations explain most of the conceptual distance from Aleph.

1. **Construct φ inside the language.** [`GuardedProgram`][program] builds the sentence and proves the occurrence count and Boolean guarantee under a resource bound. [`resource_basic`][resource] supplies that bound. Testing only well-formed grids would leave the all-input guarantee open.
2. **Find a collision for each ψ.** [`Sentence.agrees_on_some_grid_pair`][pair] starts with ψ’s polynomial and trace bounds. It obtains a size `n ≥ 1` where ψ agrees on the zero grid and every single-unit perturbation at that size. The actual proof uses the vertex `(0,0,0)`.
3. **Show that φ separates those inputs.** [`QuotedGrid.formula_value`][value] evaluates the program, under the grid hypotheses, by testing whether the sum of the charges is zero modulo three. The two sums are 0 and 1. The answers are `some true` and `some false`.

Now take `π = ψ.eval` and `q(x) = (φ.eval x = some true)`. The two grid evaluations give exactly `O π q a b`. This yields a useful strengthening of the last step. **Even an arbitrary decoder of ψ’s returned value cannot recover φ’s acceptance predicate.** Equality of accepted sets would give just such a decoder, namely the test for `some true`. Keeping `Option Bool` intact matters because the statement puts the explicit totality requirement on φ.

I checked that implication in Lean as `splitAcceptance` below. The grid agreement and the two evaluations are hypotheses of my lemma. The modular source supplies them in its proof. Replacing its last nine lines with a call to Aleph would save little. Identifying exactly which facts those lines consume is the useful compression.

### Why the pair may have to move

Take two bits and demand their conjunction. Allow a reader to see either the first bit or the second.

| Reader | Inputs it confuses | Required answers |
|---|---|---|
| First bit | `11` and `10` | 1 and 0 |
| Second bit | `11` and `01` | 1 and 0 |

Each reader fails. No single pair with different answers fools both, since agreement on both coordinates forces identical inputs. The checked example `varyingPairs` below separates **for every reader there exists a pair** from **there exists a pair for every reader**. It illustrates the quantifier order. It makes no claim that a universal grid pair is impossible in the imported model.

This is also where a tempting Aleph shortcut fails. [`Joint π q`][joint] stores the report and the answer together. It is least in the stated refinement order among reports retaining both. [`IR1Packet.repair_decodes`][ir1] recovers the answer by projection. If the task is to compute the answer under a language and a budget, appending it to the input assumes access to precisely what must be built.

## 3. Three meanings of “choice”

A reader, an exhibited distinction, and a witnessed symmetric choice answer different questions. Their smallest examples show why they deserve separate treatment.

**Where did a value come from?** [`PreMark.representation`][pre] says that a natural reader of an `S`-indexed input always reads at the slot `r S id`. Naturality here means that applying a function to all the values commutes with reading. On two Boolean slots, swapping the values changes the selected answer in the identity example. [`Mark.only_read`][mark] specializes the result to one supplied token. A single slot fixes the answer and supplies no second case. This is already a result inside Lean, with types, functions and equality available.

**What makes two positions distinguishable?** [`MinusOne`][minus] starts independently with tokens, two port roles, hit or miss verdicts, and a gluing relation. Its [primitive obstruction][primitive] requires agreement on the report probes and exclusive opposite verdicts at a demand probe. Those conditions force distinct recovered locations. An absent observation cannot silently serve as a miss. The [Boolean bridge][bit] later takes supplied functions π and q and recovers the oriented case `π a = π b`, `q a = true`, `q b = false`. This direction of construction matters. It does not manufacture the functions from a bare mark.

**When may a computation use a symmetric alternative?** In [`WitnessesHistory` and `GoodWSC`][history], a witness supplies permutation graphs for automorphisms preserving the input, free parameters and state history through the relevant step. The witnesses must carry any candidate to any other. The semantics checks resource and path conditions, then tests whether every first stabilizing path outputs true. A failed goodness check yields `none`.

On two interchangeable slots, a swap moves each slot. That defeats a request to name one invariant slot. The very same swap can help show that either slot is reachable from the other, provided it preserves the required history. This is why PreMark’s negative result and witnessed choice can coexist. The latter asks for evidence about symmetry and a Boolean result across paths. It gives no canonical name to a slot.

[Experiment 006][experiment] makes the same caution useful elsewhere. Its [second round][round2] distinguishes detecting a failure, choosing a repair, and changing the demand. The [fourth round][round4] separates carrying a contrast from preserving a designated endpoint. The consolidation pointer leaves representation and recognition open. I would keep those questions open when interpreting the Lean results.

## 4. Hierarchy is a separate comparison

The [Hierarchy directory][htree] studies families of formal polynomials. Its [four classes][classes] concern arithmetic formulas (VF), algebraic branching programs (VBP), circuits (VP), and Boolean sums of polynomially bounded verifiers (VNP). The [strict inclusion target][strict] ranges over fields. It has a different proof structure from the two-grid argument.

[`Inclusions.lean`][inc] is a particularly good example of the style Aleph should borrow. First give simulations showing ordinary inclusion. Then state exactly what would make each inclusion strict. One family must belong to the larger class and escape the smaller. That final inference is short enough to inspect in isolation.

The [conditional route][cond] takes graph, spectral and circuit hypotheses. The [`Strict` entry point][strict] instead invokes imported results, including [a conversion from a VP–VNP result][val]. Reading only the conditional file would miss that distinction. Reading only the short entry point would hide the work it delegates.

One deeper example explains the cost. In [`DescentBitQuotient`][bits], grouping sites makes some edge bits private and leaves others exposed. The proof transports the table computation through that grouping, summing over hidden assignments, and preserves the bit count of each carried operand. Aleph can ask what information survived. Answering that question for this network requires the actual rule for combining tables. For strict inclusion one must additionally rule out the entire smaller computational class. A collision for one proposed encoding would leave other encodings available.

| Source at the pinned revision | Measured scope | How to read the number |
|---|---|---|
| [Modular Witnessed Choice][ctree] | 27 Lean files, 26,381 lines | Following local imports from `Main` reaches all 27 in a single chain ending at `Model`, which imports Mathlib. |
| [Hierarchy][htree] | 9,819 Lean files | Following only `import Hierarchy.…` from `Strict` reaches 9,808 including itself. The 27 Witnessed Choice files import none of them. |
| [Atlas on the resolved main revision][atlas] | 38 Lean files below `lean4/` | This includes the historical file and [the aggregate][oneroot]. |
| [Aleph address manifest][yaml] | 826 addressed files and 351 other Lean modules | The three opening files share an address. Only Mark imports PreMark among the three. |

Import reach measures what a reader or build encounters. It cannot establish that every imported lemma is necessary. The strongest criticism of the 27-file chain is practical. It makes it harder to see which results the final argument uses independently. The most useful first improvement would be a short explanation of the three obligations in section 2. A reader can then follow the one obligation they want to challenge.

## 5. What I would change in Aleph

**Make the shortest proof easy to import.** In a temporary copy I removed only [`import Std.Data.HashMap` from Core][corehead]. The entire file still elaborated with Lean 4.35.0. [`1.1.Aleph`][map] actually uses a hash map in its finite enumeration. Leave that dependency with the computation. A separate test using only `Init` and the extracted report, demand, obstruction, factorization and blocking declarations also checked both examples in Appendix B. This establishes a small sufficient starting point. It says nothing about the cost of the whole library.

**Give each identical definition one owner where the package boundaries permit it.** [`000_FoundationalEquivalences`][duplicates] proves the One and Aleph versions of `O` and `Factors` equivalent by `Iff.rfl`, and the two `Joint` functions equal by `rfl`. Keep those checks for compatibility. Present each concept once. By contrast, its [translation between action lists and generated unary contexts][contexts] has real hypotheses and a proof in both directions. That bridge earns its place.

**Keep the counterexamples that prevent false compression.** Three deserve to stay close to the claims they qualify.

- With source `Empty`, report type `Unit`, and answer type `Empty`, there is no collision. There is also no total decoder `Unit → Empty`. [The counterexample][empty] explains why [decoding realized classes][realized] and [extending to every report][total] are different claims.
- [IR-2][ir2] retains additive information. A difference map and its double support the same decodable integer demands, yet an exhibited value lies in only the first image. A list of recoverable demands loses that distinction.
- [`Dynamics.Future`][future] compares observations after every finite action sequence. [`SymbolGame`][refusal] exhibits the one-step failure when one state refuses and the other succeeds despite equal current reports. A static report alone cannot justify merging those states.

**Build toward stronger claims only when they are the goal.** For a first Aleph treatment of Witnessed Choice, lead with the two offers, the decoder contradiction and the two-bit example. Then ask for a fixed admissible program, its all-input guarantee and the competitor-dependent collision theorem. Put the permutation, trace and grid arguments where those requests arise. Keep Hierarchy on its own path.

The result is a precise answer to the engineering question. **Aleph has enough machinery to explain why the reader fails. It sometimes asks readers to import a much larger proof to get that explanation. The extra work needed for a class separation lies in proving who must fail and which program succeeds.** The right place to start is the pair. The right place to stop depends on the claim.

---

## Appendix A. Two proofs of the same Aleph claim

I checked the following code as a separate Lean file. The difference in axiom reports concerns the proof terms Lean recorded. It does not imply that quotient soundness is necessary for licensing or that the packaged theorem is unsound.

```lean
import One.«1.0.Core»
import One.«0.1.PreGenesisBridge»
open One.Kernel One.PreGenesis

def raw (x : PreGenesisOffer) := receive x.frame
def valid (x : PreGenesisOffer) :=
  Licensed x.frame x.receiptScope x.reportScope x.report

theorem viaPackage : ¬ Factors raw valid := by
  have h := pregenesis_running_pair
  apply O_blocks_factors (a := preGenesisHistoryX) (b := preGenesisHistoryY)
  exact ⟨h.1.2.2.1, fun e => h.2.2.1.1 (Eq.mp e h.2.1.1)⟩

theorem fromFields : ¬ Factors raw valid := by
  apply O_blocks_factors (a := preGenesisHistoryX) (b := preGenesisHistoryY)
  refine ⟨rfl, ?_⟩
  have yes : valid preGenesisHistoryX :=
    ⟨rfl, rfl, fun b => ⟨b, rfl, fun _ h => h⟩⟩
  intro e
  have no := (Eq.mp e yes : valid preGenesisHistoryY)
  obtain ⟨_, bad, _⟩ := no.2.2 true
  exact Bool.noConfusion bad

#print axioms viaPackage
#print axioms fromFields
```

## Appendix B. The last step and the moving pair

I checked this second file independently. Lean reported no axiom dependencies for either theorem. In `splitAcceptance`, the predicate functions play the role of the two sets of true models.

```lean
import One.«1.0.Core»
open One.Kernel

theorem splitAcceptance {X : Type u} (weak strong : X → Option Bool)
    {a b : X} (same : weak a = weak b)
    (yes : strong a = some true) (no : strong b = some false) :
    ¬ Factors weak (fun x => strong x = some true) ∧
    (fun x => strong x = some true) ≠ (fun x => weak x = some true) := by
  have blocked : ¬ Factors weak (fun x => strong x = some true) := by
    apply O_blocks_factors (a := a) (b := b)
    refine ⟨same, ?_⟩
    intro e
    have h : strong b = some true := Eq.mp e yes
    rw [no] at h
    cases h
  refine ⟨blocked, ?_⟩
  intro e
  exact blocked ⟨fun y => y = some true, fun x => congrFun e.symm x⟩

#print axioms splitAcceptance

def report (i : Bool) (x : Bool × Bool) := if i then x.1 else x.2
def need (x : Bool × Bool) := x.1 && x.2

theorem varyingPairs :
    (∀ i, ∃ a b, O (report i) need a b) ∧
    ¬ (∃ a b, ∀ i, O (report i) need a b) := by
  constructor
  · intro i
    cases i
    · exact ⟨(true,true), (false,true), rfl, by decide⟩
    · exact ⟨(true,true), (true,false), rfl, by decide⟩
  · rintro ⟨a, b, h⟩
    exact (h true).2 (congrArg need (Prod.ext (h true).1 (h false).1))
#print axioms varyingPairs
```

## Sources and verification limits

The Atlas URLs supplied for this comparison use `ANA-000-ALEPH/lean4/AlephCore`. The named files at the specified commits are under `ANA-000-ONE-ALEPH/lean4/One`. I resolved [main][atlas] to `388f8c24` and compared Git blob IDs. All five matched their requested revisions, [FoundationalEquivalences][duplicates] at `ce8acab0` and the other four at `46e62ee2`. I used the three opening modules at `46e62ee2`, the [address inventory][yaml] at `dfe262f0` and the [experiment][experiment] at `efe13df1`.

I compiled the five named Atlas sources and PreMark, Mark and MinusOne with their required local imports using Lean 4.35.0. The two appendices are original checks for this comparison. I used the pinned Git tree at `be71ab77` for the Math counts, traced local import lines, and read the declarations and proof paths cited above. I did not rebuild the Math package and its Mathlib dependencies, audit all Hierarchy proofs, or compile a combined Aleph–Math project. The [Math package notes][provenance] describe the intake and its verification limits. “OpenAI” here identifies the collection as described there. The source alone cannot tell us who wrote each line or why.

[offers]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/0.1.PreGenesisBridge.lean#L616-L665
[main]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/Main.lean#L12-L37
[kernel]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.0.Core.lean#L177-L214
[license]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/0.1.PreGenesisBridge.lean#L159-L174
[stub]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/WitnessedChoice.lean#L447-L470
[owners]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Placement/solution_owners.tsv#L224
[aggregate]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/OAI.lean#L430
[model]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/Model.lean#L575-L598
[count]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/Model.lean#L436-L452
[program]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/GuardedProgram.lean#L1076-L1086
[resource]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/CycleTranslation.lean#L289-L293
[pair]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/TermGraphs.lean#L956-L1000
[value]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/ChoiceSeparation.lean#L1047-L1063
[joint]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.0.Core.lean#L253-L278
[ir1]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.2.AlephIR.lean#L26-L43
[pre]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/fm/lean/Aleph/0.0.0.0.0.PreMark.lean#L22-L49
[mark]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/fm/lean/Aleph/0.0.0.0.0.Mark.lean#L55-L87
[minus]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/fm/lean/Aleph/0.0.0.0.0.MinusOne.lean#L42-L86
[primitive]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/fm/lean/Aleph/0.0.0.0.0.MinusOne.lean#L201-L221
[bit]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/fm/lean/Aleph/0.0.0.0.0.MinusOne.lean#L501-L506
[history]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice/Model.lean#L515-L541
[experiment]: https://github.com/dbccpage/omega_codex/blob/efe13df1f2e98f81be5b1a5cecab709faf0fe775/experiments/006_below_above_outside_lean/README.md#L1-L24
[round2]: https://github.com/dbccpage/omega_codex/blob/efe13df1f2e98f81be5b1a5cecab709faf0fe775/experiments/006_below_above_outside_lean/anhypostatic_calculus/v001.md#L1082-L1101
[round4]: https://github.com/dbccpage/omega_codex/blob/efe13df1f2e98f81be5b1a5cecab709faf0fe775/experiments/006_below_above_outside_lean/anhypostatic_calculus/v003.md#L308-L319
[htree]: https://github.com/dbccpage/omega_codex/tree/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Hierarchy
[classes]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Hierarchy/Classes.lean#L7-L31
[strict]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Hierarchy/Strict.lean#L1-L12
[inc]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Hierarchy/Inclusions.lean#L11-L25
[cond]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Hierarchy/Conditional.lean#L19-L28
[val]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Hierarchy/ValiantSeparation.lean#L11-L20
[bits]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Hierarchy/DescentBitQuotient.lean#L15-L47
[ctree]: https://github.com/dbccpage/omega_codex/tree/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/Computability/WitnessedChoice
[atlas]: https://github.com/dbccpage/omega_codex/tree/388f8c24dc362c7792d8032464b5b8af34ce1a5c/atlas/ANA-000-ONE-ALEPH/lean4
[oneroot]: https://github.com/dbccpage/omega_codex/blob/388f8c24dc362c7792d8032464b5b8af34ce1a5c/atlas/ANA-000-ONE-ALEPH/lean4/One.lean#L1-L16
[yaml]: https://github.com/dbccpage/omega_codex/blob/dfe262f0d5caca00efa44d9ec7b6611ad76133da/fm/lean/Aleph/_aleph_tree.yaml#L1-L46
[corehead]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.0.Core.lean#L1-L19
[map]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.1.Aleph.lean#L1581-L1598
[duplicates]: https://github.com/dbccpage/omega_codex/blob/ce8acab07ca86d572c75dab9555d2b2dde3b5b5c/atlas/ANA-000-ONE-ALEPH/lean4/One/000_FoundationalEquivalences.lean#L30-L55
[contexts]: https://github.com/dbccpage/omega_codex/blob/ce8acab07ca86d572c75dab9555d2b2dde3b5b5c/atlas/ANA-000-ONE-ALEPH/lean4/One/000_FoundationalEquivalences.lean#L135-L173
[empty]: https://github.com/dbccpage/omega_codex/blob/ce8acab07ca86d572c75dab9555d2b2dde3b5b5c/atlas/ANA-000-ONE-ALEPH/lean4/One/000_FoundationalEquivalences.lean#L177-L192
[realized]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.0.Core.lean#L298-L308
[total]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.0.Core.lean#L459-L484
[ir2]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.2.AlephIR.lean#L53-L66
[future]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.1.Aleph.lean#L27-L61
[refusal]: https://github.com/dbccpage/omega_codex/blob/46e62ee2a433d2890f319efb8bf1dc9b7410d338/atlas/ANA-000-ONE-ALEPH/lean4/One/1.2.AlephIR.lean#L186-L223
[provenance]: https://github.com/dbccpage/omega_codex/blob/be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b/fm/lean/Math/README.md#L1-L25
