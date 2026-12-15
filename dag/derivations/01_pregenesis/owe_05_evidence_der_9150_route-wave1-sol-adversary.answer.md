## Verdict

The stated carrier assumptions justify a **unique partner on each supplied carrier**. They do **not** justify uniqueness of the carrier, uniqueness of the global quotient, descent of the supplied readout or partner to an arbitrary quotient, or authority for the supplied links.

The important ambiguity is “link consistency”:

- If it means **no local pair is identified in the quotient**, the no-collapse characterization is correct.
- If it means **the partner descends**, **the supplied readout descends**, or **some common Boolean readout exists**, no-collapse alone is insufficient.

No formal statement or production input format was supplied. The fixtures below therefore define an explicit finite audit, rather than claiming compatibility with an unspecified checker.

Throughout the countermodels, the exact frame is the two bytes `3c 3e`, namely `b"<>"`, and every supplied scope is `7`. Neither fact generates identity links.

## 1. What follows from the carrier premises

Write the premises as

\[
\forall b:\mathrm{Bool},\ \exists!x:X,\ r(x)=b,
\qquad
\forall b,\ r(s(b))=b.
\]

Define

\[
p(x)=s(\neg r(x)).
\]

Then:

1. `r` is bijective; `X` has exactly two elements.
2. For this fixed `r`, the section `s` is unique.
3. `r(p(x)) = !r(x)`.
4. `p(p(x)) = x`.
5. `p(x) ≠ x`.

In particular, **there is no fixed-point countermodel satisfying these premises**.

For readout complement, the correct transformation is

\[
r'(x)=\neg r(x),\qquad s'(b)=s(\neg b).
\]

It preserves the partner:

\[
s'(\neg r'(x))=s(\neg r(x)).
\]

Changing only `r`, while retaining the old `s`, generally violates the section premise. On `Bool` with `r = s = id`, that erroneous operation produces the identity “partner,” hence fixed points.

### The uniqueness distinction

Two separately tagged copies

\[
X_A=\{(A,0),(A,1)\},\qquad X_B=\{(B,0),(B,1)\}
\]

can have identical frame and scope data and each satisfy every carrier premise.

This refutes **literal carrier uniqueness from those observations**. It does not refute uniqueness up to a unique readout-preserving isomorphism. That latter statement is true: the isomorphism is `s_B ∘ r_A`.

## 2. Countermodels and checker outcomes

Use tagged endpoints `A0,A1,B0,B1,C0,C1`. Each local readout sends suffix `0` to `false` and suffix `1` to `true`; each supplied section selects the corresponding endpoint.

Let `E` be the **reflexive, symmetric, transitive closure** of the supplied links.

Define the finite checker \(C_{\rm sep}\) to require:

- exact `b"<>"`;
- matching supplied scopes;
- complete finite carrier tables with exactly one point per bit;
- supplied and verified sections;
- well-scoped, in-range link endpoints;
- `¬ E(i0,i1)` for every incidence `i`.

| Fixture | Result under \(C_{\rm sep}\) | Exactly what it defeats |
|---|---|---|
| Two alternative tagged carriers, same frame/scopes | Each passes | Literal carrier identity or uniqueness inferred from frame/scopes |
| Two incidences, no links | Passes; quotient has four points | Global quotient has exactly two points; global readout has singleton fibres; global section is unique |
| Only `A0 ~ B0` | Passes | Partner automatically descends: partners `A1,B1` are not equivalent |
| `A0 ~ B1`, `A1 ~ B0` | Passes | Supplied readout automatically descends: each link joins different supplied labels |
| `A1 ~ B0`, `B1 ~ C0`, `C1 ~ A0` | Passes | No-collapse guarantees even the existence of a common complementary Boolean readout |
| `A0 ~ B0`, `B0 ~ C0`, `C0 ~ A1` | **Rejected** | Checking only individual links is sufficient |
| Actual table `[false,true,true]`, observed subtable `[false,true]` | Full-table checker rejects; observation-only checker can pass | Samples establish singleton fibres or partner involutivity on the actual carrier |
| Missing supplied section | Rejected by this input contract | Section data may simply be presumed present |
| Complemented readout with stale section | Rejected | Complementing the readout alone preserves the certified structure |
| Same-label links `A0 ~ B0`, `A1 ~ B1` | Passes | Consistent supplied links must represent externally justified identity |

The malformed-carrier rows are **not countermodels to conclusions under all the stated premises**. They are countermodels to attempts to establish those premises using incomplete or weaker checks.

### Why the triangle matters

For

```text
A1 ~ B0
B1 ~ C0
C1 ~ A0
```

the quotient classes are

```text
U = {A0,C1}
V = {A1,B0}
W = {B1,C0}
```

No local pair collapses. But complementary local labels would require

```text
color(U) ≠ color(V)
color(V) ≠ color(W)
color(W) ≠ color(U)
```

which is impossible for Boolean colors.

Thus no-collapse alone does not establish global Boolean orientability.

### Why the path matters

For

```text
A0 ~ B0 ~ C0 ~ A1
```

every supplied link crosses incidences, and none directly links a local pair. Nevertheless, closure identifies `A0` with `A1`.

A proper full-closure checker rejects it. A direct-edge-only checker can falsely accept it.

### Incomplete observations

With the actual carrier table `[false,true,true]` and section `[0,1]`, the third point satisfies

```text
p(2) = 0
p(p(2)) = 1 ≠ 2.
```

A section alone therefore does not establish involutivity; singleton fibres are essential.

A finite table checker can establish completeness **by defining its carrier to be exactly the listed indices**. It cannot establish that a supplied sample exhausts some independently existing, unspecified external carrier.

## 3. Premises needed for stronger quotient conclusions

These are distinct conditions:

| Desired conclusion | Required condition |
|---|---|
| Every local pair survives the quotient | `¬ E(i0,i1)` for every incidence |
| Supplied partner descends | `E(x,y) → E(p(x),p(y))` |
| Supplied readout descends | `E(x,y) → r(x)=r(y)` |
| Some common complementary Boolean readout exists | Boolean colorability of the quotient’s local-pair graph |
| Quotient again has exactly one point per bit | Readout descent plus exactly one quotient class of each label |

A standard repair for partner descent is to add the partner link `p(x) ~ p(y)` for every supplied link `x ~ y`, then take equivalence closure and check for collapse. The triangle then collapses and is rejected.

But this repair still does not make the **original supplied labels** descend: the crossed two-carrier fixture remains a counterexample.

An empty family also passes a purely universal no-collapse test. Require nonemptiness if the conclusion needs a global two-point carrier.

## 4. Lean-core checks

The following uses `import Lean`, not Mathlib. It checks the positive carrier facts, the exact quotient-separation equivalence, the path collapse, and the triangle obstruction.

```lean
import Lean

namespace CutAudit

def OnePerBit {X : Type} (r : X → Bool) : Prop :=
  ∀ b, ∃ x, r x = b ∧ ∀ y, r y = b → y = x

theorem fibre_inj {X : Type} {r : X → Bool}
    (h : OnePerBit r) {x y : X} (e : r x = r y) : x = y := by
  obtain ⟨z, _, hz⟩ := h (r x)
  exact (hz x rfl).trans ((hz y e.symm).symm)

def partner {X : Type} (r : X → Bool) (s : Bool → X) (x : X) : X :=
  s (!(r x))

theorem section_unique {X : Type} {r : X → Bool}
    (h : OnePerBit r) (s t : Bool → X)
    (hs : ∀ b, r (s b) = b) (ht : ∀ b, r (t b) = b) :
    s = t := by
  funext b
  exact fibre_inj h ((hs b).trans ((ht b).symm))

theorem partner_involutive {X : Type} {r : X → Bool}
    (h : OnePerBit r) (s : Bool → X)
    (hs : ∀ b, r (s b) = b) (x : X) :
    partner r s (partner r s x) = x := by
  apply fibre_inj h
  have flip (z : X) : r (partner r s z) = !(r z) := hs _
  calc
    r (partner r s (partner r s x))
        = !(r (partner r s x)) := flip _
    _ = !(!(r x)) := congrArg (fun b : Bool => !b) (flip x)
    _ = r x := by cases r x <;> rfl

theorem partner_no_fixed {X : Type} {r : X → Bool}
    (s : Bool → X) (hs : ∀ b, r (s b) = b) (x : X) :
    partner r s x ≠ x := by
  intro e
  have hb : !(r x) = r x := by
    calc
      !(r x) = r (partner r s x) := (hs (!(r x))).symm
      _ = r x := congrArg r e
  cases h : r x <;> simp [h] at hb

theorem complemented_section {X : Type} {r : X → Bool}
    (s : Bool → X) (hs : ∀ b, r (s b) = b) :
    ∀ b, !(r (s (!b))) = b := by
  intro b
  rw [hs]
  cases b <;> rfl

theorem complemented_partner {X : Type}
    (r : X → Bool) (s : Bool → X) (x : X) :
    partner (fun y => !(r y)) (fun b => s (!b)) x =
      partner r s x := by
  change s (!(!(!(r x)))) = s (!(r x))
  cases r x <;> rfl

-- Different tagged carriers satisfy the same carrier specification.
abbrev Carrier (k : Bool) := {p : Bool × Bool // p.1 = k}

def read (k : Bool) (x : Carrier k) : Bool := x.val.2

def sect (k b : Bool) : Carrier k := ⟨(k, b), rfl⟩

example (k : Bool) : OnePerBit (read k) := by
  intro b
  refine ⟨sect k b, rfl, ?_⟩
  intro y hy
  apply Subtype.ext
  apply Prod.ext
  · exact y.property
  · exact hy

def scope (_ : Bool) : Nat := 7

example : scope false = scope true := rfl

example : (sect false false).val ≠ (sect true false).val := by
  decide

-- The exact scope of a quotient no-collapse lemma.
theorem quotient_pair_iff {A I : Type} (S : Setoid A)
    (lo hi : I → A) :
    (∀ i, (Quotient.mk S (lo i) : Quotient S) ≠
      Quotient.mk S (hi i)) ↔
    (∀ i, ¬ S.r (lo i) (hi i)) := by
  constructor
  · intro h i hr
    exact h i (Quotient.sound hr)
  · intro h i he
    exact h i (Quotient.exact he)

inductive Close {A : Type} (L : A → A → Prop) : A → A → Prop
  | refl (a) : Close L a a
  | link {a b} : L a b → Close L a b
  | symm {a b} : Close L a b → Close L b a
  | trans {a b c} : Close L a b → Close L b c → Close L a c

inductive P where
  | a0 | a1 | b0 | b1 | c0 | c1
  deriving DecidableEq

def incidence : P → Nat
  | .a0 | .a1 => 0
  | .b0 | .b1 => 1
  | .c0 | .c1 => 2

def mate : P → P
  | .a0 => .a1
  | .a1 => .a0
  | .b0 => .b1
  | .b1 => .b0
  | .c0 => .c1
  | .c1 => .c0

inductive PathLink : P → P → Prop where
  | ab : PathLink .a0 .b0
  | bc : PathLink .b0 .c0
  | ca : PathLink .c0 .a1

-- Every direct edge crosses incidences.
example {x y : P} (h : PathLink x y) :
    incidence x ≠ incidence y := by
  cases h <;> decide

-- Nevertheless, equivalence closure collapses A's local pair.
example : Close PathLink .a0 .a1 :=
  Close.trans (Close.link PathLink.ab)
    (Close.trans (Close.link PathLink.bc)
      (Close.link PathLink.ca))

inductive V where
  | u | v | w
  deriving DecidableEq

-- Exactly the triangle partition described in the report.
def triangleClass : P → V
  | .a0 | .c1 => .u
  | .a1 | .b0 => .v
  | .b1 | .c0 => .w

def triangle : Setoid P where
  r := fun x y => triangleClass x = triangleClass y
  iseqv := ⟨fun _ => rfl, fun h => h.symm,
    fun h k => h.trans k⟩

example : ∀ x, ¬ triangle.r x (mate x) := by
  intro x
  cases x <;> decide

example :
    triangle.r .a1 .b0 ∧
      ¬ triangle.r (mate .a1) (mate .b0) := by
  decide

example :
    ¬ ∃ f : V → Bool,
      f .u ≠ f .v ∧ f .v ≠ f .w ∧ f .w ≠ f .u := by
  intro h
  obtain ⟨f, hf⟩ := h
  cases hu : f .u <;>
    cases hv : f .v <;>
    cases hw : f .w <;>
    simp [hu, hv, hw] at hf

end CutAudit
```

## 5. Small exact Rust fixtures

This checker treats each listed table as the **entire carrier**, tagged by its incidence index. It does not treat a table as observations of an unknown larger carrier.

`Some(a)` means framing, scopes, carrier certificates, sections, and links were structurally valid. Acceptance by \(C_{\rm sep}\) additionally requires `a.separated`.

The scope representation below is only for small exact fixtures; it is not a serialization proposal for arbitrary Lean `Nat`.

```rust
#[derive(Clone)]
struct Carrier {
    scope: u64,
    r: Vec<bool>,
    s: Option<[usize; 2]>,
}

#[derive(Debug)]
struct Audit {
    classes: usize,
    separated: bool,
    readout_descends: bool,
    partner_descends: bool,
    colorable: bool,
}

fn root(parent: &[usize], mut x: usize) -> usize {
    while parent[x] != x {
        x = parent[x];
    }
    x
}

fn check(
    frame: &[u8],
    expected_scopes: &[u64],
    carriers: &[Carrier],
    links: &[(usize, usize)],
) -> Option<Audit> {
    // The bound makes every exhaustive operation below small.
    if frame != b"<>"
        || carriers.len() > 8
        || carriers.len() != expected_scopes.len()
    {
        return None;
    }

    let mut bits = Vec::new();
    let mut mate = Vec::new();
    let mut pairs = Vec::new();

    for (i, c) in carriers.iter().enumerate() {
        if c.scope != expected_scopes[i]
            || c.r.len() != 2
            || c.r[0] == c.r[1]
        {
            return None;
        }

        let s = c.s?;
        for b in 0..2 {
            if s[b] >= 2 || c.r[s[b]] != (b == 1) {
                return None;
            }
        }

        let base = 2 * i;
        pairs.push((base + s[0], base + s[1]));
        for j in 0..2 {
            bits.push(c.r[j]);
            mate.push(base + s[(!c.r[j]) as usize]);
        }
    }

    let n = bits.len(); // At most 16.
    let mut parent: Vec<usize> = (0..n).collect();

    for &(x, y) in links {
        if x >= n || y >= n {
            return None;
        }
        if carriers[x / 2].scope != carriers[y / 2].scope {
            return None;
        }
        let a = root(&parent, x);
        let b = root(&parent, y);
        parent[a] = b;
    }

    let class: Vec<usize> =
        (0..n).map(|i| root(&parent, i)).collect();

    let classes = (0..n).filter(|&i| class[i] == i).count();

    let separated =
        pairs.iter().all(|&(a, b)| class[a] != class[b]);

    let readout_descends = (0..n).all(|i| {
        (0..n).all(|j| class[i] != class[j] || bits[i] == bits[j])
    });

    let partner_descends = (0..n).all(|i| {
        (0..n).all(|j| {
            class[i] != class[j] || class[mate[i]] == class[mate[j]]
        })
    });

    // Exists a quotient coloring complementary on every local pair.
    let colorable = (0u32..(1u32 << n)).any(|mask| {
        let color = |i: usize| (mask >> i) & 1;
        (0..n).all(|i| {
            (0..n).all(|j| {
                class[i] != class[j] || color(i) == color(j)
            })
        }) && pairs.iter().all(|&(a, b)| color(a) != color(b))
    });

    Some(Audit {
        classes,
        separated,
        readout_descends,
        partner_descends,
        colorable,
    })
}

fn good() -> Carrier {
    Carrier {
        scope: 7,
        r: vec![false, true],
        s: Some([0, 1]),
    }
}

fn audit(n: usize, links: &[(usize, usize)]) -> Audit {
    check(b"<>", &vec![7; n], &vec![good(); n], links).unwrap()
}

fn signature(a: Audit) -> (usize, bool, bool, bool, bool) {
    (
        a.classes,
        a.separated,
        a.readout_descends,
        a.partner_descends,
        a.colorable,
    )
}

#[test]
fn adversarial_fixtures() {
    // Order: classes, separation, readout, partner, colorability.

    // Same scopes do not manufacture links: four quotient points.
    assert_eq!(
        signature(audit(2, &[])),
        (4, true, true, true, true)
    );

    // Readout descends, but partner does not.
    assert_eq!(
        signature(audit(2, &[(0, 2)])),
        (3, true, true, false, true)
    );

    // Partner descends, but supplied readout does not.
    assert_eq!(
        signature(audit(2, &[(0, 3), (1, 2)])),
        (2, true, false, true, true)
    );

    // Triangle: no local collapse, but no Boolean coloring.
    assert_eq!(
        signature(audit(3, &[(1, 2), (3, 4), (5, 0)])),
        (3, true, false, false, false)
    );

    // A local pair collapses through a path.
    assert_eq!(
        signature(audit(3, &[(0, 2), (2, 4), (4, 1)])),
        (3, false, false, false, false)
    );

    // Structurally consistent assertions; no authority is established.
    assert_eq!(
        signature(audit(2, &[(0, 2), (1, 3)])),
        (2, true, true, true, true)
    );

    // Empty-family obligations are vacuous.
    assert_eq!(
        signature(audit(0, &[])),
        (0, true, true, true, true)
    );
}

#[test]
fn reject_missing_or_false_premises() {
    assert!(check(b"<>\n", &[7], &[good()], &[]).is_none());
    assert!(check(b" <>" , &[7], &[good()], &[]).is_none());
    assert!(check(b"<>", &[8], &[good()], &[]).is_none());

    let mut extra = good();
    extra.r.push(true);
    assert!(check(b"<>", &[7], &[extra], &[]).is_none());

    let mut singleton = good();
    singleton.r = vec![false];
    singleton.s = Some([0, 0]);
    assert!(check(b"<>", &[7], &[singleton], &[]).is_none());

    let mut missing = good();
    missing.s = None;
    assert!(check(b"<>", &[7], &[missing], &[]).is_none());

    let mut flipped = good();
    flipped.r = vec![true, false];

    // Stale section after complement: reject.
    assert!(check(b"<>", &[7], &[flipped.clone()], &[]).is_none());

    // Complement both readout and section: accept.
    flipped.s = Some([1, 0]);
    assert!(check(b"<>", &[7], &[flipped], &[])
        .unwrap()
        .separated);
}
```

Run with:

```text
lean CutAudit.lean
rustc --edition=2021 --test cut.rs -o cut-tests
./cut-tests
```

## Trust-boundary conclusion

A checker can establish:

> These supplied finite objects, with these supplied scopes and links, satisfy these explicitly checked structural properties.

It cannot obtain any of the following merely from raw receipt of `<>`:

- completeness of observations about an external carrier;
- identity of alternate carriers with matching scopes;
- authenticity or authorization of equality links;
- uniqueness of the quotient representation;
- a global readout or partner not covered by the checked descent conditions.

The sharpest substantive countermodel is the **triangle**: it passes full equivalence-closure no-collapse checking while defeating global Boolean orientability. The sharpest closure regression is the **path**: it passes an edge-only screen but must fail a correct closure checker.