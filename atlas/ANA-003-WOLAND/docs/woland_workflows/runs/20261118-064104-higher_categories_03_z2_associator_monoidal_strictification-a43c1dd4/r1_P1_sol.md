**REFUTED (`claim_v1`).** The strictification obstruction holds in the stated comparison class, but the finite census does not. The counts for the pentagon, triangle, and their conjunction are **8, 16, and 2**, respectively—not 16, 64, and 4.

### Exact finite statement and direct proof

Index a three-table by `000, 001, 010, 011, 100, 101, 110, 111`, in that order. Write \(\oplus\) for Boolean xor. In the frozen comparison class, a pentagon-coherent associator has exactly the following bit table, with \(b,c,t\) independently in `Bool`:
\[
F(b,c,t)=(0,b,0,b,c,b\oplus c,c,t).
\]
It satisfies the triangle just when \(b=c=0\), and it is strictifiable just when \(t=b\oplus c\). Without the pentagon condition, the triangle fixes exactly four of the eight entries.

**Passage from paths to bits.** A carrier bijection on `Bool` is determined by its value \(u\) at `false`; its action is \(s\mapsto s\oplus u\). This action preserves the xor of two carrier points. Since every result occurs as an observation, compatibility determines the result map to be the identity. The inverse maps are determined by the forward maps, and the law fields are proof-irrelevant. Thus each path is precisely `isoOfBit (bitOfIso K)`. Identity has bit `false`, composition xors the bits, and inversion fixes the bit. This gives the exhaustive parameterization and transports the pentagon to the five-term Boolean equation. The cited `wpath2_nonempty_iff_eq` also gives the witnessed form.

**Pentagon count.** Write \(a_i\) for the entries in the displayed order. The pentagon instances at the following four-bit inputs give these equations, in sequence:

| \((w,x,y,z)\) | Consequence |
|---|---|
| `0000` | \(a_0=0\) |
| `0010` | \(a_2=0\) |
| `0011` | \(a_3=a_1\) |
| `1100` | \(a_6=a_4\) |
| `1001` | \(a_5=a_1\oplus a_4\) |

These implications follow by xor cancellation. Conversely, substituting \(F(b,c,t)\) satisfies all sixteen pentagon equations, as the core proof below shows by Boolean cases. The entries `001`, `100`, and `111` recover the three parameters, so there are exactly eight distinct coherent tables.

**Triangle count.** The middle-unit law fixes entries `000`, `001`, `100`, and `101` to zero. The other four are independent before imposing the pentagon, giving \(2^4=16\) triangle tables. In \(F(b,c,t)\) those four fixed entries are \(0,b,c,b\oplus c\). Thus exactly \(F(0,0,0)\) and \(F(0,0,1)\) satisfy both laws.

**Comparison classes and readout.** Write \((p,q,r,s)\) for the comparison table \(g\) at `00, 01, 10, 11`. The four comparison paths add
\[
\operatorname{cob}(g)=F(p\oplus q,\ p\oplus r,\ q\oplus r).
\]
Inverses make no difference to this formula because each comparison path is its own inverse. Every \(F(b,c,b\oplus c)\) occurs: take \(p=0,q=b,r=c,s=0\). Rebracketing adds this coboundary to the associator table, so reaching the zero table is equivalent to being a coboundary.

The coboundary entries at `111` and `101` are both \(q\oplus r\). They cancel in the readout for **every** table, not just coherent tables. The strict table has readout zero; `xyz` is \(F(0,0,1)\), with readout one. Consequently, the eight coherent tables split into four coboundaries and four in the `xyz` class. Of the two triangle-coherent tables, one lies in each class. Every strictifiable table has readout zero, so replacing `xyz` by any strictifiable table in this comparison class changes the readout.

### Standalone Rust replay

The test enumerates the carrier-action codes for all 256 associators and all 16 comparisons. It checks the corrected counts, the exact coherent masks, both comparison classes, and readout invariance on all 4,096 pairs.

```rust
fn bit(table: u16, index: u16) -> u16 {
    let shift = u32::try_from(index).expect("shift conversion refused");
    table.checked_shr(shift).expect("bit lookup refused") & 1
}

fn index2(x: u16, y: u16) -> u16 {
    assert!(x <= 1 && y <= 1);
    x.checked_shl(1).expect("two-table index refused") | y
}

fn index3(x: u16, y: u16, z: u16) -> u16 {
    assert!(z <= 1);
    index2(x, y).checked_shl(1).expect("three-table index refused") | z
}

fn at2(g: u16, x: u16, y: u16) -> u16 {
    bit(g, index2(x, y))
}

fn at3(a: u16, x: u16, y: u16, z: u16) -> u16 {
    bit(a, index3(x, y, z))
}

fn pentagon(a: u16) -> bool {
    for w in 0u16..2 {
        for x in 0u16..2 {
            for y in 0u16..2 {
                for z in 0u16..2 {
                    let lhs = at3(a, w ^ x, y, z) ^ at3(a, w, x, y ^ z);
                    let rhs = at3(a, x, y, z)
                        ^ (at3(a, w, x ^ y, z) ^ at3(a, w, x, y));
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn triangle(a: u16) -> bool {
    for x in 0u16..2 {
        for z in 0u16..2 {
            if at3(a, x, 0, z) != 0 {
                return false;
            }
        }
    }
    true
}

fn rebracket(a: u16, g: u16) -> u16 {
    let mut out = 0u16;
    for x in 0u16..2 {
        for y in 0u16..2 {
            for z in 0u16..2 {
                let entry = at3(a, x, y, z)
                    ^ at2(g, y, z)
                    ^ at2(g, x ^ y, z)
                    ^ at2(g, x, y ^ z)
                    ^ at2(g, x, y);
                let shift = u32::try_from(index3(x, y, z))
                    .expect("output index conversion refused");
                out |= entry.checked_shl(shift).expect("output shift refused");
            }
        }
    }
    out
}

fn readout(a: u16) -> u16 {
    at3(a, 1, 1, 1) ^ at3(a, 1, 0, 1)
}

fn bump(n: &mut u32) {
    *n = (*n).checked_add(1).expect("count overflow refused");
}

#[test]
fn fixed_controls() {
    assert!(pentagon(0) && triangle(0));
    assert!(pentagon(128) && triangle(128));
    assert_eq!(readout(0), 0);
    assert_eq!(readout(128), 1);

    assert!(!pentagon(1) && !triangle(1));
    assert!(!pentagon(4) && triangle(4));

    assert_eq!(rebracket(0, 8), 0);
    assert_eq!(rebracket(0, 2), 170);
    assert!(pentagon(170) && !triangle(170));
    assert_eq!(rebracket(170, 2), 0);

    for g in 0u16..16 {
        assert_ne!(rebracket(128, g), 0);
    }
}

#[test]
fn exhaustive_census() {
    let mut tables = 0u32;
    let mut pairs = 0u32;
    let mut coherent_masks = Vec::new();
    let mut both_masks = Vec::new();
    let mut coherent_zero = 0u32;
    let mut coherent_one = 0u32;
    let mut normalized = 0u32;
    let mut both_zero = 0u32;
    let mut both_one = 0u32;

    for a in 0u16..256 {
        bump(&mut tables);
        let p = pentagon(a);
        let t = triangle(a);
        let r = readout(a);

        let b = bit(a, 1);
        let c = bit(a, 4);
        assert_eq!(
            p,
            bit(a, 0) == 0
                && bit(a, 2) == 0
                && bit(a, 3) == b
                && bit(a, 5) == (b ^ c)
                && bit(a, 6) == c
        );

        let mut reaches_strict = false;
        let mut reaches_xyz = false;
        for g in 0u16..16 {
            bump(&mut pairs);
            let next = rebracket(a, g);
            assert_eq!(readout(next), r);
            assert_eq!(pentagon(next), p);
            reaches_strict |= next == 0;
            reaches_xyz |= next == 128;
        }
        assert_eq!(reaches_strict, p && r == 0);
        assert_eq!(reaches_xyz, p && r == 1);

        if p {
            coherent_masks.push(a);
            if reaches_strict {
                bump(&mut coherent_zero);
            } else {
                bump(&mut coherent_one);
            }
        }
        if t {
            bump(&mut normalized);
        }
        if p && t {
            both_masks.push(a);
            if reaches_strict {
                bump(&mut both_zero);
            } else {
                bump(&mut both_one);
            }
        }
    }

    assert_eq!(tables, 256);
    assert_eq!(pairs, 4096);
    assert_eq!(coherent_masks, vec![0, 42, 90, 112, 128, 170, 218, 240]);
    assert_eq!(both_masks, vec![0, 128]);
    assert_eq!((coherent_zero, coherent_one), (4, 4));
    assert_eq!(normalized, 16);
    assert_eq!((both_zero, both_one), (1, 1));
}
```

### Standalone core proof

The selected declarations formalize the exact table parameterizations and obstruction. The passage from witnessed paths to tables is the mathematical argument above; this standalone file does not import the repository's path definitions. Neither file was executed in this response.

```lean
namespace HC3

def bx : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

local infixl:65 " ⊞ " => bx

abbrev T2 := Bool → Bool → Bool
abbrev T3 := Bool → Bool → Bool → Bool

def Coherent (a : T3) : Prop :=
  ∀ w x y z : Bool,
    a (w ⊞ x) y z ⊞ a w x (y ⊞ z) =
      a x y z ⊞ (a w (x ⊞ y) z ⊞ a w x y)

def Triangle (a : T3) : Prop :=
  ∀ x z : Bool, a x false z = false

def form (b c t : Bool) : T3
  | false, false, false => false
  | false, false, true => b
  | false, true, false => false
  | false, true, true => b
  | true, false, false => c
  | true, false, true => b ⊞ c
  | true, true, false => c
  | true, true, true => t

private theorem row0 (p : Bool)
    (h : p ⊞ p = p ⊞ (p ⊞ p)) : p = false := by
  cases p <;> simp_all [bx]

private theorem row2 (p q : Bool)
    (h : p ⊞ q = p ⊞ (p ⊞ q)) : p = false := by
  cases p <;> cases q <;> simp_all [bx]

private theorem row3 (p q : Bool)
    (h : p ⊞ false = p ⊞ (p ⊞ q)) : p = q := by
  cases p <;> cases q <;> simp_all [bx]

private theorem row6 (p q : Bool)
    (h : false ⊞ p = q ⊞ (p ⊞ p)) : p = q := by
  cases p <;> cases q <;> simp_all [bx]

private theorem row5 (p q r : Bool)
    (h : p ⊞ p = q ⊞ (p ⊞ r)) : p = q ⊞ r := by
  cases p <;> cases q <;> cases r <;> simp_all [bx]

theorem coherent_form (b c t : Bool) : Coherent (form b c t) := by
  intro w x y z
  cases b <;> cases c <;> cases t <;>
    cases w <;> cases x <;> cases y <;> cases z <;> rfl

theorem coherent_iff_form (a : T3) :
    Coherent a ↔ ∃ b c t : Bool, a = form b c t := by
  constructor
  · intro h
    have h0 := row0 (a false false false) (h false false false false)
    have h2 := row2 (a false true false) (a false false true)
      (h false false true false)
    have h3 := row3 (a false true true) (a false false true) (by
      have H := h false false true true
      change a false true true ⊞ a false false false =
        a false true true ⊞ (a false true true ⊞ a false false true) at H
      rw [h0] at H
      exact H)
    have h6 := row6 (a true true false) (a true false false) (by
      have H := h true true false false
      change a false false false ⊞ a true true false =
        a true false false ⊞ (a true true false ⊞ a true true false) at H
      rw [h0] at H
      exact H)
    have h5 := row5 (a true false true) (a false false true)
      (a true false false) (h true false false true)
    refine ⟨a false false true, a true false false, a true true true, ?_⟩
    funext x y z
    cases x <;> cases y <;> cases z <;>
      first | exact h0 | exact h2 | exact h3 | exact h6 | exact h5 | rfl
  · intro h
    rcases h with ⟨b, c, t, ha⟩
    rw [ha]
    exact coherent_form b c t

theorem form_injective {b c t b' c' t' : Bool}
    (h : form b c t = form b' c' t') : b = b' ∧ c = c' ∧ t = t' :=
  ⟨congrArg (fun a : T3 => a false false true) h,
   congrArg (fun a : T3 => a true false false) h,
   congrArg (fun a : T3 => a true true true) h⟩

def triangleForm (d e f t : Bool) : T3
  | false, false, false => false
  | false, false, true => false
  | false, true, false => d
  | false, true, true => e
  | true, false, false => false
  | true, false, true => false
  | true, true, false => f
  | true, true, true => t

theorem triangle_iff_form (a : T3) :
    Triangle a ↔ ∃ d e f t : Bool, a = triangleForm d e f t := by
  constructor
  · intro h
    refine ⟨a false true false, a false true true, a true true false,
      a true true true, ?_⟩
    funext x y z
    cases x <;> cases y <;> cases z <;>
      first
      | rfl
      | exact h false false
      | exact h false true
      | exact h true false
      | exact h true true
  · intro h
    rcases h with ⟨d, e, f, t, ha⟩
    rw [ha]
    intro x z
    cases x <;> cases z <;> rfl

theorem triangleForm_injective {d e f t d' e' f' t' : Bool}
    (h : triangleForm d e f t = triangleForm d' e' f' t') :
    d = d' ∧ e = e' ∧ f = f' ∧ t = t' :=
  ⟨congrArg (fun a : T3 => a false true false) h,
   congrArg (fun a : T3 => a false true true) h,
   congrArg (fun a : T3 => a true true false) h,
   congrArg (fun a : T3 => a true true true) h⟩

theorem normalized_coherent_iff_form (a : T3) :
    Coherent a ∧ Triangle a ↔ ∃ t : Bool, a = form false false t := by
  constructor
  · intro h
    rcases (coherent_iff_form a).mp h.1 with ⟨b, c, t, ha⟩
    have ht : Triangle (form b c t) := ha ▸ h.2
    have hb : b = false := ht false true
    have hc : c = false := ht true false
    exact ⟨t, ha.trans (congrArg₂ (fun u v => form u v t) hb hc)⟩
  · intro h
    rcases h with ⟨t, ha⟩
    rw [ha]
    refine ⟨coherent_form false false t, ?_⟩
    intro x z
    cases x <;> cases z <;> rfl

def cob (g : T2) : T3 := fun x y z =>
  g y z ⊞ (g (x ⊞ y) z ⊞ (g x (y ⊞ z) ⊞ g x y))

theorem cob_eq_form (g : T2) :
    cob g = form (g false false ⊞ g false true)
      (g false false ⊞ g true false)
      ((g false false ⊞ g false true) ⊞ (g false false ⊞ g true false)) := by
  funext x y z
  cases x <;> cases y <;> cases z <;>
    cases hp : g false false <;> cases hq : g false true <;>
    cases hr : g true false <;> cases hs : g true true <;>
    simp [cob, form, bx, hp, hq, hr, hs]

def chosen (b c : Bool) : T2
  | false, false => false
  | false, true => b
  | true, false => c
  | true, true => false

def IsCoboundary (a : T3) : Prop := ∃ g : T2, a = cob g

theorem coboundary_iff_form (a : T3) :
    IsCoboundary a ↔ ∃ b c : Bool, a = form b c (b ⊞ c) := by
  constructor
  · intro h
    rcases h with ⟨g, ha⟩
    exact ⟨g false false ⊞ g false true, g false false ⊞ g true false,
      ha.trans (cob_eq_form g)⟩
  · intro h
    rcases h with ⟨b, c, ha⟩
    exact ⟨chosen b c, ha.trans (cob_eq_form (chosen b c)).symm⟩

def readout (a : T3) : Bool := a true true true ⊞ a true false true

theorem form_readout (b c t : Bool) :
    readout (form b c t) = t ⊞ (b ⊞ c) := rfl

def rebracket (a : T3) (g : T2) : T3 :=
  fun x y z => a x y z ⊞ cob g x y z

private theorem cancel_readout (p q s : Bool) :
    (p ⊞ s) ⊞ (q ⊞ s) = p ⊞ q := by
  cases p <;> cases q <;> cases s <;> rfl

theorem readout_rebracket_eq (a : T3) (g : T2) :
    readout (rebracket a g) = readout a := by
  change (a true true true ⊞ cob g true true true) ⊞
      (a true false true ⊞ cob g true false true) =
    a true true true ⊞ a true false true
  rw [cob_eq_form g]
  exact cancel_readout _ _ _

def strict : T3 := fun _ _ _ => false
def xyz : T3 := form false false true
def Strictifiable (a : T3) : Prop := ∃ g : T2, rebracket a g = strict

private theorem xor_zero_iff_eq (p q : Bool) : p ⊞ q = false ↔ p = q := by
  cases p <;> cases q <;> simp [bx]

theorem strictifiable_iff_coboundary (a : T3) :
    Strictifiable a ↔ IsCoboundary a := by
  constructor
  · intro h
    rcases h with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    funext x y z
    exact (xor_zero_iff_eq _ _).mp
      (congrArg (fun f : T3 => f x y z) hg)
  · intro h
    rcases h with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    funext x y z
    exact (xor_zero_iff_eq _ _).mpr
      (congrArg (fun f : T3 => f x y z) hg)

theorem xyz_coherent_and_triangle : Coherent xyz ∧ Triangle xyz :=
  (normalized_coherent_iff_form xyz).mpr ⟨true, rfl⟩

theorem strictifiable_readout (a : T3) (h : Strictifiable a) :
    readout a = false := by
  rcases h with ⟨g, hg⟩
  have hr := readout_rebracket_eq a g
  rw [hg] at hr
  exact hr.symm

theorem xyz_not_strictifiable : ¬ Strictifiable xyz := by
  intro h
  have hf : true = false := strictifiable_readout xyz h
  cases hf

theorem strictification_must_change_readout (a : T3)
    (h : Strictifiable a) : readout a ≠ readout xyz := by
  intro he
  rw [strictifiable_readout a h] at he
  have hf : false = true := he
  cases hf

end HC3
```

**Terms.** The refutation is of the frozen conjunction in `v1`, not of the strictification obstruction. It uses exactly the `Bool` xor grading, the `xorPres` fibers, identity unitors, and arbitrary two-table comparisons by self-paths. The obstruction is only against strictification within that comparison class; the ungraded strictness result is unaffected.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Frozen HC3 over Bool with xor and xorPres fibers: all 256 associators and all 16 self-path comparison tables. The census conjunct fails; the readout obstruction holds in the stated comparison class.",
  "counterexample": "The exact coherent masks are 0, 42, 90, 112, 128, 170, 218, 240, indexed by triples 000 through 111 from least to most significant bit. There are 16 triangle tables, and only masks 0 and 128 satisfy both laws.",
  "lean_theorems": [
    "HC3.coherent_form",
    "HC3.coherent_iff_form",
    "HC3.form_injective",
    "HC3.triangle_iff_form",
    "HC3.triangleForm_injective",
    "HC3.normalized_coherent_iff_form",
    "HC3.cob_eq_form",
    "HC3.coboundary_iff_form",
    "HC3.form_readout",
    "HC3.readout_rebracket_eq",
    "HC3.strictifiable_iff_coboundary",
    "HC3.xyz_coherent_and_triangle",
    "HC3.strictifiable_readout",
    "HC3.xyz_not_strictifiable",
    "HC3.strictification_must_change_readout"
  ],
  "terms": [
    "Bool xor grading and xorPres fibers",
    "Identity unitors and the stated middle-unit triangle",
    "All two-table comparisons by self-paths",
    "Equality of witnessed 1-paths, or equivalently existence of the stated 2-path"
  ],
  "blockers": [],
  "statement500": "The frozen census is false. The pentagon tables are exactly (0,b,0,b,c,b xor c,c,t), with b,c,t independent bits, so there are 8, split 4/4 by parity. The triangle alone leaves 16 tables; the two laws together leave 2, split 1/1. Rebracketing preserves parity, so xyz still cannot be strictified in the stated comparison class."
}
```