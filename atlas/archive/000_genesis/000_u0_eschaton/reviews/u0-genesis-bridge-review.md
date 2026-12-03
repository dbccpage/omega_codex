**The U0–Genesis bridge is correct, and this is a useful place to begin the joint review.** It makes the contribution of each term visible: the outward mark and one local exclusion suffice. The return mark and exclusions at every other name are unnecessary for that conclusion.

I checked [PR #828](https://github.com/dbccpage/omega_codex/pull/828): it is open at `120b96c46328d656c1025d4510653c1a7b88d8f8`. Its configuration registers the five U0 modules and ten U1 modules you describe. Although `main` has advanced, all ten U1 Lean source files are unchanged between the PR head and the current main revision I inspected. The joint guide therefore connects the proposed U0 files to the current Genesis proofs.

I would keep **`fm/lean/U0` as U0’s home** and **`fm/lean/U1` as the Genesis home**. This connection does not require moving them together or adding another foundational module.

## 1. What the first comparison establishes

The two statements have the following terms:

| Term or conclusion | U0 `distinctIfNoSelfMark` | Genesis `ne_of_local_refusal` |
|---|---|---|
| A mark from \(a\) to \(b\) | Required | Required |
| A mark from \(b\) to \(a\) | Required by the statement | Unnecessary |
| Exclusion of a self-mark at \(a\) | Included in the global rule | Required |
| Exclusion of self-marks elsewhere | Required by the statement | Unnecessary |
| Conclusion | \(a\ne b\) | \(a\ne b\) |

The U0 proof itself already uses only the outward mark and the exclusion at its source. The Genesis theorem expresses precisely that smaller collection of terms. [U0 statement and proof](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U0/U0Beginning.lean#L27-L33) · [Genesis local-refusal theorem](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U1/GenesisPrototype.lean#L55-L61)

Consequently, the guide’s application is exactly right:

```lean
Eschaton.Relation.ne_of_local_refusal both.1 (noSelf i)
```

Here `both.1` supplies the outward mark, and `noSelf i` supplies the local exclusion.

In ordinary language:

> We have a mark from \(a\) to \(b\). That same relation is excluded from \(a\) to itself. Identifying \(b\) with \(a\) would make the accepted instance the excluded instance.

The proof does not need a decision procedure for equality. It takes a proposed equality and shows why it cannot hold.

### A small example makes the improvement concrete

Take a supplied two-element carrier with \(a=\mathrm{false}\), \(b=\mathrm{true}\), and define

\[
R(x,y)\iff y=\mathrm{true}.
\]

Its table is:

| \(R\) | Destination \(a\) | Destination \(b\) |
|---|---:|---:|
| Source \(a\) | False | True |
| Source \(b\) | False | True |

Now:

- \(R(a,b)\) holds.
- \(R(a,a)\) is excluded.
- The reverse mark \(R(b,a)\) is absent.
- The other self-mark \(R(b,b)\) holds.

Genesis’s local theorem applies. U0’s stronger collection of terms does not.

**This is the one additional finite example I would put beside the comparison.** It shows why the local statement matters, especially given your earlier question about alternatives to imposing global reflexivity or global irreflexivity. It can be a few lines in the existing example or guide.

I would describe the result as **“fewer terms suffice for this distinction.”** It does not establish that this is the uniquely minimal way to prove every possible distinction.

## 2. Two marks do not supply two distinct inhabitants

The singleton example is doing useful work.

`Reciprocal entry i you` is a conjunction:

\[
R(i,you)\land R(you,i).
\]

Writing two positions in that conjunction does not force the values filling those positions to differ. With `positiveMark := True`, the conjunction works on `Unit`, where both positions contain `()`. It also works with distinct Boolean values. Thus reciprocal positive support alone forces neither equality nor inequality. [The two controls](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U0/U0Beginning.lean#L14-L25)

There is one wording choice I would keep explicit:

> “Names” here are inhabitants of the supplied Lean type `Name`.

They are not yet spellings, people, or occurrences of someone speaking. The file’s opening comment already places the types and names in our description. That is appropriate.

This also means the bridge does not generate two people from a mark. It establishes that **two supplied endpoints cannot be equal on these terms**. Connecting those endpoints to Liv and Tom is another part of the account.

## 3. The next important distinction is inside the word “refusal”

For the theorem, refusal means:

\[
\neg R(a,a).
\]

In Lean, that is a function taking any proposed proof of \(R(a,a)\) to a contradiction.

A separately recorded statement—“I refuse that mark”—is another positive item in a record. To use that item as the theorem’s negative term, the account must supply the connection between them.

For example, suppose we have two predicates:

\[
\operatorname{Accepted}(x),\qquad
\operatorname{Refused}(x).
\]

Merely naming them does not make them incompatible. The additional term is:

\[
\forall x,\quad
\operatorname{Accepted}(x)\land\operatorname{Refused}(x)
\Longrightarrow\bot.
\]

Without that connection, both predicates could hold on the same supplied object. With it, a refusal provides an exclusion of acceptance.

**Genesis already contains this distinction.** Its `Kernel.Compatible` states the incompatibility of two predicates, and `refused_image_blocks_preservation` uses it. The prototype also contains a case with neither acceptance nor refusal, so absence of acceptance does not silently become a recorded refusal. [Compatibility machinery](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U1/GenesisPrototype.lean#L26-L38) · [Three-position control](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U1/GenesisPrototype.lean#L619-L650)

That suggests a focused next question:

> **When one participant supplies a refusal, what does the other participant receive that lets them apply it to the same mark, comparison, and occasion?**

We already have the theorem for what follows once the connection is supplied. The next example should examine what supplies that connection.

This is also where your concern with experience can do useful work. The participant may say that the alleged refusal concerned another question, that their words were misunderstood, or that they have withdrawn the judgment. Those contributions can change which formal term the record actually supports.

## 4. The endorsement example makes the next distinction visible

`KeepEndorsement.lean` is a good companion to this first proof because it makes a different question precise.

For the stipulated private-review use of take 7, its histories give:

| History | Liv’s endorsement stands | Tom’s endorsement stands | Joint endorsement |
|---|---:|---:|---:|
| Both recorded “keep” | True | True | True |
| Liv withdraws | False | True | False |
| Both withdraw | False | False | False |

The last two histories have the same joint answer and different answers about Tom. `joint_cannot_recover_tom` proves that no decoder of that joint Boolean alone recovers Tom’s stance over the histories generated by the filing rules. The proof supplies both histories as reachable examples. [Endorsement rules and theorem](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U0/KeepEndorsement.lean)

This gives us three distinct conclusions to retain:

1. **Endpoint distinction:** the local mark and exclusion prove \(a\ne b\).
2. **Record distinction:** the endorsement history retains Liv’s entry separately from Tom’s.
3. **Question-relative loss:** the joint Boolean discards the difference between “only Liv withdrew” and “both withdrew.”

The model never turns their agreement into an identification of the participants. In fact, the `Person` type supplies distinct `liv` and `tom` constructors from the outset. The preservation theorem then shows that an update to one question leaves a different question’s latest entry unchanged.

There is a further precise boundary: `file` receives a question containing a person tag; it does not independently establish who submitted that question. It preserves attribution **as supplied in the record**. That is consistent with the guide’s distinction between a formal endpoint, a recorded decision, and who performed an act.

## 5. Retain the successful bridge check, rather than adding another module

The one concrete verification improvement I recommend is **preserving the exact combined-import client and invocation from the check you already performed**.

The joint guide contains the correct bridge expression. However, in the files I inspected:

- The U0 and U1 build commands build separate Lake packages.
- The existing U1 replay checks its Genesis imports and contact proofs.
- That replay does not import `U0Beginning`.
- The new joint-guide commit changes the two READMEs; it does not retain a combined Lean client. [Joint guide](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U0/README.md) · [Existing replay](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U1/replay.py)

The client is small:

```lean
import U0Beginning
import GenesisPrototype

theorem u0Distinct_viaGenesis
    {Name : Type} {entry : Name → Name → Prop}
    {i you : Name}
    (both : U0Beginning.Reciprocal entry i you)
    (noSelf : ∀ name, ¬ entry name name) : i ≠ you :=
  Eschaton.Relation.ne_of_local_refusal both.1 (noSelf i)

#print axioms U0Beginning.distinctIfNoSelfMark
#print axioms Eschaton.Relation.ne_of_local_refusal
#print axioms u0Distinct_viaGenesis
```

This is a reconstruction of the check, not a new compilation I performed. Prefer retaining your original successful client, its exact command, and its output. The command matters because its import lookup must include the built objects from both packages.

There is no reason to add a sixth U0 module merely to hold this application, or to repeat the fifteen-module build. An existing verification record or replay client can carry it.

The empty axiom reports are meaningful evidence about these proofs’ dependencies. Their scope is already explained well in the prototype: types, relations, propositions, equality, and substitution are supplied by the formal framework. [Prototype scope](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U1/GenesisPrototype.lean#L9-L12)

## My recommendation for the next review step

Keep the joint guide’s sequence and make only three additions:

1. **The two-by-two example above**, showing that the local theorem permits another self-mark and needs no return mark.
2. **The retained combined-import check**, using the successful run already completed.
3. **One linked-versus-unlinked refusal case:** compare a negative token whose incompatibility with the accepted mark is supplied with an otherwise identical token lacking that connection.

For the third case, reuse the existing `Compatible` and preservation results. `image_ne_of_preservation` already proves that a representation preserves endpoint distinction when it preserves the relation witness and excludes the relevant destination self-mark. [Existing transport theorem](https://github.com/dbccpage/omega_codex/blob/120b96c46328d656c1025d4510653c1a7b88d8f8/fm/lean/U1/GenesisPrototype.lean#L63-L68)

**The useful next step is to examine how a participant’s contribution supplies one of these terms.** The mathematics already tells us what that term permits. The encounter determines which term, for which question, either participant is prepared to supply—and whether they continue to stand by it.

I have not changed the repository or rerun Lean in this review.