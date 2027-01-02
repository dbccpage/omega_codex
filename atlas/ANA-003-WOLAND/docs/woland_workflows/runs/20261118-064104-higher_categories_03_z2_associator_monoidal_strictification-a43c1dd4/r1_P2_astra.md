**Proposed verdict: REFUTED for `claim_v1`.** The automorphism parameterization in part 1 and the count of `TriangleXor` associators in the census are incompatible. The triangle test alone gives the countercount; it does not require choosing a convention for the pentagon.

**Exact finite question.** Take all functions \(\mathrm{Bool}^3\to\mathrm{Aut}(\texttt{xorPres})\), not classes of functions, and allow all comparisons \(\mathrm{Bool}^2\to\mathrm{Aut}(\texttt{xorPres})\). With the frozen predicates and readout, do HC3 and its specified census both hold? No. The discrepancy is in the census, not in the parity obstruction.

**Proof.** Under part 1, encode a path by its bit, so that the identity has bit \(0\). The condition `alpha x false z = idPath xorPres` fixes **four** entries, one for each pair \((x,z)\). Restriction to `alpha x true z` is a bijection from triangle-satisfying associators to unrestricted four-bit rows: its inverse fills the missing slice with identities. Thus there are \(2^4=16\), not \(64\). This refutes the conjunction even if part 1 is used only as a necessary condition of that conjunction.

The full countercount can also be derived algebraically. The use of bits for the actual fiber is justified by the cited DER-14302 classification into the identity and `xorNegPath`: their forward actions at `false` are distinct. These actions on the carrier are identity and negation, so composition reads as xor and inversion preserves the bit. Thus path equality tests in the pentagon and triangle are exactly bit equality tests; the cited DER-14300 correspondence gives the same pentagon test for existence of a `WPath2`.

Write a three-table in binary lexicographic order as \((A,B,C,D,E,F,G,H)\). The pentagon forces
\[
 A=0,\qquad C=0,\qquad D=B,\qquad G=E,\qquad F=B\mathbin{\mathrm{xor}}E .
\]
Indeed use the pentagon inputs \(0000,0010,0011,1100,1001\), respectively, cancelling repeated terms. These conditions suffice. To see this, write a comparison table as \((p,q,r,s)\), and set \(b=p\mathbin{\mathrm{xor}}q\), \(e=p\mathbin{\mathrm{xor}}r\), \(f=b\mathbin{\mathrm{xor}}e\). Its coboundary is
\[
 (0,b,0,b,e,f,e,f).
\]
Both \(b,e\) can be chosen freely. This realizes every table of the required shape with \(H=F\); adding `xyz` realizes every one with \(H\ne F\). Coboundaries and `xyz` satisfy the five-term equation (DER-206), which is additive under xor.

Rebracketing adds precisely that coboundary, since each of the four comparison paths contributes its bit independently of inversion. Consequently strictifiability here means exactly being a coboundary. The readout is \(H\mathbin{\mathrm{xor}}F\), invariant even on incoherent tables, since a coboundary adds the same bit to \(H\) and \(F\). The strict table reads \(0\), and `xyz` reads \(1\), so replacing `xyz` by any strictifiable table changes the readout. This argument concerns only the stated comparison class.

The exact counts are:

| Predicate | Count | Strictifiable | In the `xyz` class |
|---|---:|---:|---:|
| Pentagon | 8 | 4 | 4 |
| Triangle | 16 | 1 | 1 |
| Pentagon and triangle | 2 | 1 | 1 |

In the middle row the other 14 tables are incoherent. In the last row the triangle sets \(B=E=0\) within the pentagon shape, leaving just \(H\) free.

**Replay evidence.** The Rust test below checks the bit-coordinate census and the comparison orbits, including controls separating the predicates. The Lean block targets the refutation: it gives a duplicate-free complete list of *path-valued* normalized families for any codec satisfying the inverse laws required by part 1. It also checks the pentagon shape in bit coordinates. Neither block is reported as executed here.

```rust
const BITS: [u32; 2] = [0, 1];
const XYZ: u8 = 0x80;

fn append_bit(prefix: u32, b: u32) -> u32 {
    assert!(b <= 1);
    prefix.checked_mul(2).expect("index overflow")
        .checked_add(b).expect("index overflow")
}

fn key3(x: u32, y: u32, z: u32) -> u32 {
    append_bit(append_bit(x, y), z)
}

fn at(mask: u8, index: u32) -> u8 {
    mask.checked_shr(index).expect("index outside mask") & 1
}

fn t(a: u8, x: u32, y: u32, z: u32) -> u8 {
    at(a, key3(x, y, z))
}

fn gbit(g: u8, x: u32, y: u32) -> u8 {
    at(g, append_bit(x, y))
}

fn pentagon(a: u8) -> bool {
    for w in BITS {
        for x in BITS {
            for y in BITS {
                for z in BITS {
                    let lhs = t(a, w ^ x, y, z) ^ t(a, w, x, y ^ z);
                    let rhs = t(a, x, y, z) ^ t(a, w, x ^ y, z) ^ t(a, w, x, y);
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn triangle(a: u8) -> bool {
    for x in BITS {
        for z in BITS {
            if t(a, x, 0, z) != 0 {
                return false;
            }
        }
    }
    true
}

fn readout(a: u8) -> u8 {
    t(a, 1, 1, 1) ^ t(a, 1, 0, 1)
}

fn rebracket(a: u8, g: u8) -> u8 {
    let mut out = 0u8;
    for x in BITS {
        for y in BITS {
            for z in BITS {
                let v = t(a, x, y, z) ^ gbit(g, y, z) ^ gbit(g, x ^ y, z)
                    ^ gbit(g, x, y ^ z) ^ gbit(g, x, y);
                out |= v.checked_shl(key3(x, y, z)).expect("index outside mask");
            }
        }
    }
    out
}

fn inc(n: &mut u16) {
    *n = (*n).checked_add(1).expect("count overflow");
}

#[test]
fn controls() {
    assert!(triangle(0) && pentagon(0));
    assert!(triangle(XYZ) && pentagon(XYZ));
    assert_eq!((readout(0), readout(XYZ)), (0, 1));
    assert!(triangle(0x04) && !pentagon(0x04));
    assert_eq!(rebracket(0, 0x02), 0xaa);
    assert!(pentagon(0xaa) && !triangle(0xaa));
}

#[test]
fn exact_census() {
    let mut tables = 0u16;
    let mut pairs = 0u16;
    let mut np = 0u16;
    let mut nt = 0u16;
    let mut nboth = 0u16;
    let mut coherent_by_readout = [0u16; 2];
    let mut both_by_readout = [0u16; 2];

    for code in 0u16..=255 {
        let a = u8::try_from(code).expect("not a table");
        inc(&mut tables);
        let p = pentagon(a);
        let tr = triangle(a);
        let r = readout(a);
        let i = usize::try_from(r).expect("not an index");
        let mut reaches_zero = false;
        let mut reaches_xyz = false;

        for g in 0u8..16 {
            inc(&mut pairs);
            let moved = rebracket(a, g);
            assert_eq!(readout(moved), r);
            assert_eq!(pentagon(moved), p);
            assert_eq!(rebracket(moved, g), a);
            reaches_zero |= moved == 0;
            reaches_xyz |= moved == XYZ;
        }
        assert_eq!(reaches_zero, p && r == 0);
        assert_eq!(reaches_xyz, p && r == 1);
        if p {
            inc(&mut np);
            inc(&mut coherent_by_readout[i]);
        }
        if tr {
            inc(&mut nt);
        }
        if p && tr {
            inc(&mut nboth);
            inc(&mut both_by_readout[i]);
        }
    }
    assert_eq!((tables, pairs), (256, 4096));
    assert_eq!((np, nt, nboth), (8, 16, 2));
    assert_eq!(coherent_by_readout, [4, 4]);
    assert_eq!(both_by_readout, [1, 1]);
}
```

```lean
namespace HC3Audit

abbrev Assoc (W : Type) := Bool → Bool → Bool → W

def TriangleXor {W : Type} (i : W) (a : Assoc W) : Prop :=
  ∀ x z : Bool, a x false z = i

-- Use only requirements of part 1.  The identity is isoOfBit false.
structure Codec (W : Type) where
  isoOfBit : Bool → W
  bitOfIso : W → Bool
  read_iso : ∀ b, bitOfIso (isoOfBit b) = b
  iso_read : ∀ k, isoOfBit (bitOfIso k) = k

abbrev Normal {W : Type} (s : Codec W) :=
  {a : Assoc W // TriangleXor (s.isoOfBit false) a}

structure Four where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool
  deriving DecidableEq

def fourAt (q : Four) : Bool → Bool → Bool
  | false, false => q.ff
  | false, true  => q.ft
  | true,  false => q.tf
  | true,  true  => q.tt

def pack {W : Type} (s : Codec W) (n : Normal s) : Four :=
  ⟨s.bitOfIso (n.val false true false), s.bitOfIso (n.val false true true),
   s.bitOfIso (n.val true true false), s.bitOfIso (n.val true true true)⟩

def unpack {W : Type} (s : Codec W) (q : Four) : Normal s :=
  ⟨fun x y z => if y then s.isoOfBit (fourAt q x z) else s.isoOfBit false,
   by intro x z; rfl⟩

theorem pack_unpack {W : Type} (s : Codec W) (q : Four) :
    pack s (unpack s q) = q := by
  cases q
  simp [pack, unpack, fourAt, s.read_iso]

theorem unpack_pack {W : Type} (s : Codec W) (n : Normal s) :
    unpack s (pack s n) = n := by
  apply Subtype.ext
  funext x y z
  cases y with
  | false => exact (n.property x z).symm
  | true => cases x <;> cases z <;> exact s.iso_read _

def allFour : List Four := do
  let a ← [false, true]
  let b ← [false, true]
  let c ← [false, true]
  let d ← [false, true]
  pure (Four.mk a b c d)

private theorem four_complete (q : Four) : q ∈ allFour := by
  cases q with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem map_distinct {A B : Type} (f : A → B) (g : B → A)
    (h : ∀ a, g (f a) = a) (xs : List A) (d : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    cases d with
    | cons hn ht =>
      apply List.Pairwise.cons
      · intro b hb he
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        have hau : a = u := by
          simpa only [h] using congrArg g he
        exact hn u hu hau
      · exact ih ht

def normalList {W : Type} (s : Codec W) : List (Normal s) :=
  allFour.map (unpack s)

theorem triangle_census {W : Type} (s : Codec W) :
    (∀ n : Normal s, n ∈ normalList s) ∧
    (normalList s).Nodup ∧
    (normalList s).length = 16 ∧ (normalList s).length ≠ 64 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact List.mem_map.mpr ⟨pack s n, four_complete _, unpack_pack s n⟩
  · exact map_distinct (unpack s) (pack s) (pack_unpack s) allFour (by decide)
  · have h : allFour.length = 16 ∧ allFour.length ≠ 64 := by decide
    simpa only [normalList, List.length_map] using h

def table (a b c d e f g h : Bool) : Assoc Bool
  | false, false, false => a
  | false, false, true  => b
  | false, true,  false => c
  | false, true,  true  => d
  | true,  false, false => e
  | true,  false, true  => f
  | true,  true,  false => g
  | true,  true,  true  => h

abbrev PentagonBit (t : Assoc Bool) : Prop :=
  ∀ w x y z : Bool,
    (t (w ^^ x) y z ^^ t w x (y ^^ z)) =
    (t x y z ^^ (t w (x ^^ y) z ^^ t w x y))

private instance allBoolDec (p : Bool → Prop) [d : DecidablePred p] :
    Decidable (∀ x, p x) :=
  match d false, d true with
  | .isTrue hf, .isTrue ht => .isTrue (fun x => by
      cases x with
      | false => exact hf
      | true => exact ht)
  | .isFalse hf, _ => .isFalse (fun h => hf (h false))
  | _, .isFalse ht => .isFalse (fun h => ht (h true))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pentagon_shape :
    ∀ a b c d e f g h : Bool,
      PentagonBit (table a b c d e f g h) ↔
        a = false ∧ c = false ∧ d = b ∧ g = e ∧ f = (b ^^ e) := by
  decide

end HC3Audit
```

**Terms.** Counts are of total functions with pointwise path equality, before taking any comparison classes. The triangle uses every \((x,z)\); rebracketings range over all 16 two-tables. No assertion about ungraded strictness or strictification in a larger comparison class is needed.

**statement500:** The middle-unit triangle fixes four of eight independent path bits, so exactly 16 tables pass, not 64. The pentagon allows 8 tables, split 4 and 4 by parity. Exactly 2 pass both laws: zero and xyz. All 16 comparisons preserve parity, so the obstruction survives but the frozen census does not.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "The conjunction HC3 plus its finite census on all Bool^3 -> Aut(xorPres) families with all Bool^2 -> Aut(xorPres) comparisons.",
  "counterexample": "On the specified fiber, restriction to y=true bijects TriangleXor families with four-bit rows. The exact count is 16, contradicting 64. The pentagon and joint counts are also 8 and 2 rather than 16 and 4.",
  "lean_theorems": [
    "HC3Audit.pack_unpack",
    "HC3Audit.unpack_pack",
    "HC3Audit.triangle_census",
    "HC3Audit.pentagon_shape"
  ],
  "terms": [
    "The inverse bit-coordinate laws and isoOfBit false = idPath from part 1",
    "Pointwise middle-unit equality for all x,z",
    "All total three-tables counted before comparison",
    "The displayed xor pentagon and unrestricted two-table comparisons"
  ],
  "blockers": [],
  "statement500": "The middle-unit triangle fixes four of eight independent path bits, so exactly 16 tables pass, not 64. The pentagon allows 8 tables, split 4 and 4 by parity. Exactly 2 pass both laws: zero and xyz. All 16 comparisons preserve parity, so the obstruction survives but the frozen census does not."
}
```