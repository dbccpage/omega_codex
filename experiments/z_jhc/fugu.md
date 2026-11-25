# What Precedes U0?

U0 cannot select one of its own poles. But selecting a pole, specifying an instruction, and making an irreversible record are different requirements.

An instruction can preserve the pole-exchange symmetry.

There is no uniquely determined predecessor or successor without specifying what “weaker” and “minimal” mean. Nevertheless, there is a precise impossibility result and a small, provably minimal irreversible extension.

## Prompt

Work strictly from first principles with zero external container, zero ambient space/time, zero real/complex continuum, and zero pre-assumed Boolean 0/1 labels. Keep your answer plain, direct, and structural—no physics buzzwords or handwaving.

Suppose our starting structure U0 is a carrier H equipped only with a free involution:

- swap(swap(x)) = x
- swap(x) != x
- H consists of a single orbit: for some a, every x is either a or swap(a).

Notice what U0 has and lacks:

1. It is discrete (no continuum circle), non-singleton, and unlabeled (no invariant rule inside U0 can select one end over the other, because swap commutes with itself).
2. It is completely static: nothing is created or erased, so U0 alone is not a computation and contains no instruction ("advance vs. stay" or "record vs. erase").
3. Selecting a preferred pole of U0 from the outside is equivalent to introducing an external observer—which is forbidden in a containerless universe.

Answer three specific questions as simply and rigorously as possible:

1. WHAT PRECEDES U0?
Is there a coherent mathematical structure strictly weaker/prior to a free involution (for example, an endomorphism before automorphism/involution, or bare irreflexivity before full support), or is any weaker structure indistinguishable from a collapsed singleton?

2. WHAT BREAKS U0 — WHERE IS THE INSTRUCTION?
If no external observer is allowed—so any "observer" or "selector" must itself be built internally out of U0-level structure—what is the minimal internal coupling, self-reference, or obstruction that breaks U0's swap gauge without smuggling in a paid external choice oracle? Can U0 break itself, or if not, prove why an explicit admission is unavoidable and state the exact weakest admission that produces an instruction (create/erase or advance/refuse).

3. WHAT IMMEDIATELY FOLLOWS U0?
Once that minimal break or coupling occurs, what is the very first genuinely computational structure right above U0 (before full arithmetic, Turing tapes, or Hilbert spaces exist)? Specifically, show what plays the role of the state, the instruction, and the irreversible record/cost.

## 1. What precedes U0?

Write \(s=\mathrm{swap}\). Your axioms say that \(H\) has exactly two elements.

On that carrier, the swap is already determined by equality:
\[
s(x)=\text{the unique element different from }x.
\]

Consequently, **U0 contains exactly the same definable information as a bare two-element set.** Forgetting the swap does not remove any information that cannot be recovered.

But weaker theories need not collapse to a singleton. For example:

- “There exist distinct elements” permits any non-singleton carrier.
- A carrier with an arbitrary self-map need not have an invertible map.
- An involution without freeness permits fixed points.
- An irreflexive relation with at least one related pair excludes singletons, without requiring your particular pairing.

These are weaker specifications, not uniquely determined earlier stages.

Two cautions:

1. On an exactly two-element carrier, a fixed-point-free self-map is automatically your swap. Dropping involutivity alone therefore weakens nothing if those other conditions remain.
2. **Not being able to select an element is not the same as having only one element.** The statement
   \[
   \exists x\,\exists y\;(x\ne y)
   \]
   distinguishes the cases without naming either element.

Thus:

> U0 is already the bare two-element distinction. Weaker specifications exist, but no unique predecessor follows from the axioms. “Precedes” cannot mean temporally precedes, because no temporal structure has been supplied.

## 2. What breaks U0—and where is the instruction?

### U0 cannot select a pole internally

The relevant fact is that \(s\) is an **automorphism**: exchanging the elements preserves all the supplied structure.

Any uniquely, internally specified element \(p\) must be preserved by every automorphism. In particular,
\[
s(p)=p.
\]
Freeness says the opposite. Therefore no such selection exists.

Adding internally constructed machinery does not evade this. Any construction that respects the original symmetry inherits its exchange action. If its uniquely specified output were an element of \(H\), that element would again have to be fixed by the exchange.

For a dynamical formulation, let \(G\) be the inherited exchange, \(z\) an invariant initial state, and \(T\) a symmetry-respecting update:
\[
Gz=z,\qquad TG=GT.
\]
Then
\[
G(Tz)=T(Gz)=Tz.
\]
The result remains invariant. Repetition cannot produce a selected pole.

Self-reference changes nothing about this argument. Symmetric constraints cannot have a unique pole-selecting solution: exchanging any such solution gives another.

### On H, irreversible updating would select a pole

There are exactly four self-maps of a two-element set:

- identity;
- swap;
- one constant map to each pole.

The first two are invertible. Each constant map selects a pole and fails to respect the exchange.

Therefore:

> On \(H\) itself, no symmetry-respecting deterministic update is irreversible.

To obtain irreversibility, one must either add asymmetric data or enlarge the allowed configurations.

### An instruction is not the same as symmetry breaking

Your claim that “nothing is created or erased, so there is no computation” requires qualification. Invertible operations can be computational operations. If \(s\) is designated as an update, it already gives a reversible instruction.

Conversely, no static mathematical structure—including any extension below—makes an update *occur* merely by containing a map.

The unavoidable admission is therefore an operational one: **a specified directed transition is to count as an allowed step.** If irreversibility is required, its non-invertibility must also be admitted; it cannot be deduced from U0 alone.

There is no absolute “weakest admission” until allowed extensions are specified. Here is an exact minimal result for finite deterministic extensions that retain \(H\) and preserve its exchange symmetry.

## 3. What immediately follows U0?

### A minimal internal self-coupling

Form the **unordered pairs with repetition** of elements of \(H\). Write them as \([x,y]=[y,x]\), retaining repetitions.

These are formal configurations, not positions in an ambient space.

Using temporary names \(a\) and \(b=s(a)\), there are exactly three:
\[
M=\{[a,a],\ [b,b],\ [a,b]\}.
\]

This construction introduces neither preferred poles nor preferred register positions.

The original carrier embeds as
\[
x\longmapsto[x,x].
\]

There is also a uniquely specified mixed configuration:
\[
\mu=[x,s(x)].
\]
Its value does not depend on which \(x\) is used.

The inherited exchange \(G\) swaps \([a,a]\) with \([b,b]\) and fixes \(\mu\).

### The instruction

Admit the update
\[
T(c)=\mu\qquad(c\in M).
\]

In words:

> Make the pair different; if it is already different, leave it different.

This rule respects the original exchange:
\[
TG=GT.
\]
It selects no pole.

It also satisfies
\[
T^2=T.
\]

### Why this is minimal—and where the admission lies

Within the stated class:

- Two states are insufficient: they are just \(H\), whose symmetry-respecting updates are invertible.
- Three states suffice, as \(M\) demonstrates.

Moreover, the symmetry-respecting self-maps of this particular \(M\) are exactly:

1. identity;
2. exchange of the two repeated pairs, fixing \(\mu\);
3. collapse of everything to \(\mu\).

To see this, the fixed state \(\mu\) must map to itself. The image of \([a,a]\) then determines the image of \([b,b]\) by symmetry, giving precisely those three possibilities.

Thus **on this minimal extension, requiring a symmetry-respecting, non-injective update determines \(T\) uniquely.**

The explicit admission is:

> Allow unordered two-copy configurations, and admit a directed non-injective update on them.

That is additional structure. It is not a pole-selection oracle, and it is not forced to execute by U0.

If all enlargement is forbidden, the impossibility result on \(H\) is the final answer.

### State, instruction, and record

The configurations have two intrinsically distinguishable relative conditions:
\[
E=\{[x,x]:x\in H\},
\qquad
D=\{\mu\}.
\]

They mean **equal** and **different**, without pre-assigned Boolean labels.

At this relative level, the transition is
\[
E\longrightarrow D,
\qquad
D\longrightarrow D.
\]

This is a one-shot latch:

| Role | Structural realization |
| --- | --- |
| **State** | The relative condition: equal or different |
| **Instruction** | Make different |
| **Advance** | Equal becomes different |
| **Refuse further change** | Different remains different |
| **Persistent record** | The different condition persists under the update |

The initial relative condition \(E\) can be specified without choosing either representative \([a,a]\) or \([b,b]\). This initializes a relation, not a hidden preferred pole.

If the initial condition is \(E\), then reaching \(D\) records that at least one update occurred. It does not record how many. Without that initial condition, \(D\) alone cannot certify an earlier event: the system might already have started there.

No background clock is needed to describe this transition structure. Nor does the description itself cause a transition.

### The exact irreversible cost

On the three-configuration space,
\[
T([a,a])=T([b,b])=T(\mu)=\mu.
\]
The successor does not determine the predecessor.

At the relative level, both \(E\) and \(D\) lead to \(D\). Hence the successor does not reveal whether the pair was previously equal or already different.

If “exchange symmetry” means swapped representations are identified, then the original pole distinction should **not** be counted as an observable stored distinction. The equal/different distinction remains, and the relative update still loses predecessor information.

This is the precise structural cost: **failure to recover the input from the output.** No further numerical cost follows from the axioms. If the input was already known, non-invertibility does not imply that an unknown distinction was actually lost in that particular use.

## Bottom line

1. **Before U0:** weaker specifications exist and need not collapse to singletons. U0 itself is definitionally just a bare two-element set.
2. **Breaking U0:** no symmetry-respecting internal construction can select a pole. An instruction does not require such selection, but its operational status must be explicitly admitted.
3. **Immediately above U0, under the stated minimality criterion:** unordered self-coupling gives three configurations and a unique symmetry-respecting non-injective update. Its relative behavior is the two-condition latch
   \[
   \text{equal}\longrightarrow\text{different}\longrightarrow\text{different}.
   \]

**The original swap symmetry never breaks. What becomes available is an instruction acting on a new, internally distinguishable relation.** If breaking the original symmetry is demanded instead, genuinely asymmetric additional data remains unavoidable.
