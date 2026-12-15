The receipt certifies only the byte presentation. The partner is determined by the certified maps, and incidence is determined by the **supplied links**, not by receipt acceptance.

Below, `LocalFill` and `Fill` denote exactly the outputs of the two supplied quotient results. Their meanings must not be strengthened.

## 1. Explicit inputs and scope binding

Use the actual scope fields of the supplied objects:

```lean
def ReceiptOK (frame : List UInt8) : Prop :=
  frame = [0x3C, 0x3E]

def ScopeOK
    (expected receiptScope certScope carrierBatchScope linkScope : ScopeId)
    (localScope : I → ScopeId) : Prop :=
  receiptScope = expected ∧
  certScope = expected ∧
  carrierBatchScope = expected ∧
  linkScope = expected ∧
  ∀ i, localScope i = expected
```

Assumptions:

* `ScopeId` and all displayed IDs are supplied data.
* Each scope field belongs to the actual corresponding receipt envelope, certificate, carrier batch, or link batch.
* The certificate’s maps refer to these very carriers; the links refer to these very tagged owners.
* The exact bytes contain no scope ID. Their association with `receiptScope` is separately supplied.
* Matching scope IDs establish the stipulated binding, not authenticity or replay protection.

For one local carrier:

```lean
variable {X : Type u}
variable (r : X → Bool) (s : Bool → X)

def OnePerBit : Prop :=
  ∀ b, ∃! x, r x = b

def Section : Prop :=
  ∀ b, r (s b) = b
```

Both `OnePerBit r` and `Section r s` are required.

## 2. Partner and complement theorem chain

The following signatures form a constructive chain. No choice operation is needed because `s` is supplied.

```lean
def mate (r : X → Bool) (s : Bool → X) (x : X) : X :=
  s (!(r x))

theorem retract
    (hunique : OnePerBit r) (hsection : Section r s) :
    ∀ x, s (r x) = x

theorem label_injective
    (hunique : OnePerBit r) (hsection : Section r s) :
    Function.Injective r

theorem mate_label
    (hsection : Section r s) :
    ∀ x, r (mate r s x) = !(r x)

theorem partner_iff
    (hunique : OnePerBit r) (hsection : Section r s) :
    ∀ x y, r y = !(r x) ↔ y = mate r s x

theorem mate_involutive
    (hunique : OnePerBit r) (hsection : Section r s) :
    Function.Involutive (mate r s)

theorem mate_ne
    (hunique : OnePerBit r) (hsection : Section r s) :
    ∀ x, mate r s x ≠ x

theorem mate_on_section
    (hunique : OnePerBit r) (hsection : Section r s) :
    ∀ b, mate r s (s b) = s (!b)
```

**Proof sketch.** In the unique fiber over `r x`, both `x` and `s (r x)` occur; hence `retract`. Applying `s` to equal labels then proves `label_injective`. The section law gives `mate_label`. Injectivity proves `partner_iff` and, using double complementation, involutivity. A fixed point would give `!b = b`, contradicted by the two cases for `b`.

Here is covariance under a complement-compatible map:

```lean
theorem complement_covariance
    {Y : Type v}
    (rY : Y → Bool) (sY : Bool → Y)
    (hX : OnePerBit r) (hsX : Section r s)
    (hY : OnePerBit rY) (hsY : Section rY sY)
    (f : X → Y)
    (hf : ∀ x, rY (f x) = !(r x)) :
    ∀ x, f (mate r s x) = mate rY sY (f x)
```

Apply injectivity of `rY`; both sides have label `r x`. No separate bijectivity assumption on `f` is needed.

In particular, reversing the Boolean presentation preserves the actual partner:

```lean
def reverseLabel (r : X → Bool) : X → Bool :=
  fun x => !(r x)

def reverseSection (s : Bool → X) : Bool → X :=
  fun b => s (!b)

theorem mate_reverse :
    mate (reverseLabel r) (reverseSection s) = mate r s
```

The last identity follows directly from double complementation. The reversed maps satisfy `OnePerBit` and `Section` when the originals do.

### Single-carrier adapter

```lean
def DistinctCover {A : Type u} (a₀ a₁ : A) : Prop :=
  a₀ ≠ a₁ ∧ ∀ x, x = a₀ ∨ x = a₁

theorem section_distinct_cover
    (hunique : OnePerBit r) (hsection : Section r s) :
    DistinctCover (s false) (s true)
```

Distinctness follows by applying `r`; coverage follows from `retract` and case analysis on `r x`.

Thus the required interface to the supplied single-carrier result is precisely:

```lean
single :
  ∀ (a₀ a₁ : X),
    DistinctCover a₀ a₁ →
    Nonempty (LocalFill X)
```

Apply it to `s false`, `s true`, and `section_distinct_cover`. Neither the carrier nor its pair comes from the receipt.

## 3. Heterogeneous incidence adapter

Supply:

```lean
variable {I : Type u} [Fintype I] [DecidableEq I]
variable (X : I → Type v)
variable (r : ∀ i, X i → Bool)
variable (s : ∀ i, Bool → X i)
variable (hunique : ∀ i, OnePerBit (r i))
variable (hsection : ∀ i, Section (r i) (s i))

abbrev Owner := Sigma X
abbrev Slot  := I × Bool
```

Define an explicit equivalence:

```lean
def encode : Owner X → Slot (I := I) :=
  fun p => (p.1, r p.1 p.2)

def decode : Slot (I := I) → Owner X :=
  fun p => ⟨p.1, s p.1 p.2⟩

theorem decode_encode :
    ∀ p, decode X s (encode X r p) = p

theorem encode_decode :
    ∀ q, encode X r (decode X s q) = q
```

These are `retract` and the section law, respectively. In particular, equal-looking elements belonging to different owners remain distinct tags.

For supplied links:

```lean
abbrev Links (A : Type _) := List (A × A)

def Generated {A : Type _} (L : Links A) : A → A → Prop :=
  Relation.EqvGen (fun a b => (a, b) ∈ L)

def slotLinks (L : Links (Owner X)) : Links (Slot (I := I)) :=
  L.map (fun e => (encode X r e.1, encode X r e.2))
```

The key transport theorem is:

```lean
theorem generated_encode_iff
    (L : Links (Owner X)) (p q : Owner X) :
    Generated (slotLinks X r L) (encode X r p) (encode X r q) ↔
    Generated L p q
```

Prove the forward direction by induction over the generated equality, using `decode`; prove the reverse direction using `encode`. The two inverse laws discharge the endpoints.

Use the supplied finite result with this **exact interface**:

```lean
finite_iff :
  ∀ K : Links (Slot (I := I)),
    Nonempty (Fill K) ↔
      ∀ i, ¬ Generated K (i, false) (i, true)
```

Then:

```lean
theorem incidence_adapter
    (L : Links (Owner X)) :
    Nonempty (Fill (slotLinks X r L)) ↔
      ∀ i,
        ¬ Generated L
            (⟨i, s i false⟩ : Owner X)
            (⟨i, s i true⟩  : Owner X)
```

This is `finite_iff`, rewritten using `generated_encode_iff` and the section laws.

Receipt and scope checks remain explicit gates. For the actual inputs, abbreviate their conjunction by `Gate`:

```lean
Gate :=
  ReceiptOK frame ∧
  ScopeOK expected receiptScope certScope carrierBatchScope linkScope localScope
```

The complete gated conclusion is:

```lean
theorem wave1 :
    (Gate ∧ Nonempty (Fill (slotLinks X r L))) ↔
    (Gate ∧
      ∀ i,
        ¬ Generated L
            (⟨i, s i false⟩ : Owner X)
            (⟨i, s i true⟩  : Owner X))
```

It follows by conjunction congruence from `incidence_adapter`. The mathematical adapter does not manufacture scope evidence.

**Important limit:** this inherits exactly `Fill`. It does not additionally promise one global Boolean labeling. That stronger interpretation would make the assumed finite criterion false; see the last counterexample below.

## 4. What is proof, and what is data?

| Item | Lean role |
|---|---|
| Exact-frame equality; matching scope equalities | `Prop` |
| Unique-fiber, section, distinctness, coverage, separation proofs | `Prop` |
| `∃! x, r x = b`; `Nonempty (Fill K)` | `Prop` |
| Frame bytes, scope IDs, carrier values, `r`, `s` | Data |
| Owner enumeration, link list, endpoint references | Data |
| An actual `LocalFill X` or `Fill K`, if it must be returned | Data |

In particular:

* A proof of `∃! x, r x = b` is not, in Lean, an executable replacement for supplied `s`.
* `Fintype I` supplies enumeration data; merely assuming `Finite I : Prop` is not an executable enumeration.
* An implication producing `Nonempty (Fill K)` does not by itself provide a data-valued constructor for `Fill K`. Such output requires a supplied constructive builder or an implementation of the finite construction.

## 5. Independent Rust checks

For arbitrary host types or callbacks, Rust cannot establish exhaustive coverage. Use a **supplied exhaustive finite representation**: each local carrier is an authoritative roster of endpoint IDs with a Boolean table. Exhaustiveness relative to any external host carrier remains an explicit representation contract.

Check, without trusting proof objects:

1. `frame == [0x3C_u8, 0x3E_u8]` exactly—length two, no trimming or decoding.
2. Every actual scope field equals the expected scope by exact ID equality.
3. Owner IDs are unique. Each roster has exactly two distinct endpoint IDs.
4. The two recorded labels contain `false` once and `true` once.
5. Each supplied `s[b]` resolves to the unique roster endpoint labeled `b`.
6. Every link resolves to two existing **tagged** endpoints in this batch.
7. Convert each resolved endpoint to `(owner_index, recorded_label)`.
8. Merge exactly the supplied links; reject iff some owner’s two slots become equal.

Never create links from identical receipts, equal labels, or equal untagged endpoint IDs.

Here is the entire final equality check. Its input is the normalized output of checks 1–7:

```rust
fn check_links(
    n: usize,
    links: &[(usize, bool, usize, bool)],
) -> Result<(), &'static str> {
    let len = n.checked_mul(2).ok_or("size overflow")?;
    let mut parent: Vec<usize> = (0..len).collect();

    fn root(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }

    for &(i, b, j, c) in links {
        if i >= n || j >= n {
            return Err("unknown owner");
        }

        // Safe after checked_mul and the bounds checks.
        let a = 2 * i + usize::from(b);
        let z = 2 * j + usize::from(c);
        let ra = root(&mut parent, a);
        let rz = root(&mut parent, z);
        parent[ra] = rz;
    }

    for i in 0..n {
        let a = root(&mut parent, 2 * i);
        let z = root(&mut parent, 2 * i + 1);
        if a == z {
            return Err("collapsed local pair");
        }
    }

    Ok(())
}
```

Apply allocation/resource limits before allocation; exhaustion must not yield acceptance. Duplicate links and self-links are harmless unless the resulting closure collapses a local pair. Check the whole closure, not just individual links.

These checks neither authenticate supplied objects nor prove that an arbitrary callback implements its claimed table.

## 6. Short falsifying examples

All receipt examples use exactly `[0x3C, 0x3E]` and matching scope IDs.

**A section alone is insufficient.**

```text
X = {a,b,c}
r(a)=false; r(b)=r(c)=true
s(false)=a; s(true)=b
```

The section law holds, but `mate(mate(c)) = b ≠ c`. Three elements are the smallest such example.

**Receipt acceptance cannot establish link admissibility.**

One owner has endpoints `a₀,a₁`.

```text
L₀ = []
L₁ = [(a₀,a₁)]
```

The same receipt is accepted in both cases. `L₀` preserves the pair; `L₁` collapses it.

**Even admissibility cannot select an alignment.**

For owners `a,b`, both complete alignments preserve local pairs:

```text
parallel = [(a₀,b₀), (a₁,b₁)]
crossed  = [(a₀,b₁), (a₁,b₀)]
```

Receipt acceptance distinguishes neither. The link list must be supplied.

**Checking links individually is insufficient.**

```text
[(a₀,b₀), (b₀,a₁)]
```

Neither link directly joins one local pair, but their closure collapses `a₀,a₁`.

**Do not strengthen `Fill` to a global Boolean labeling.**

Take three local pairs and links

```text
[(a₁,b₀), (b₁,c₀), (c₁,a₀)].
```

The generated equality keeps every local pair distinct. Nevertheless, requiring each local pair to receive opposite global bits gives three successive bit reversals returning to the starting bit—impossible. Thus that stronger filling notion would require a different supplied theorem.