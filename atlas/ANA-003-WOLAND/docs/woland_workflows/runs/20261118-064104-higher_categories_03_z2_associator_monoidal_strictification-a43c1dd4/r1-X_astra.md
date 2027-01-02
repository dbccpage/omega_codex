**Proposed verdict: REFUTED for `claim_v1`.** Part 1 and the triangle census cannot both be true. Part 1 gives two self-paths, exactly one of which is the identity. The triangle fixes four of the eight independently chosen self-paths to be that identity. This leaves \(2^4=16\) families, not \(64\). The contradiction does not depend on a program run or on a choice of direction for rebracketing.

**Exact statement under review.** On all functions \(\mathrm{Bool}^3\to\mathrm{WPath}(\texttt{xorPres},\texttt{xorPres})\), with xor grading, identity unitors, and all self-path-valued two-tables as comparisons, do the path parameterization, law correspondences, readout obstruction, **and specified census** in HC3 hold together? The counts are of functions, before taking comparison classes. The refutation is of this conjunction with its original terms; it is not a replacement claim v2.

### Proof and countercounts

Write \(0,1\) for `false,true`, and \(\oplus\) for xor. In the stated core setting DER-14302 classifies the self-paths as the identity and `xorNegPath`. Their carrier actions at \(0\) are \(0\) and \(1\), respectively. Concretely, a carrier bijection with value \(u\) at \(0\) acts by \(x\mapsto u\oplus x\): its two images must differ. This preserves the xor observation, and evaluating compatibility at \((0,x)\) then makes the result bijection fix \(x\). Inverse maps are determined by the forward maps. Thus the path bit is exhaustive, composition adds bits, and inversion fixes the bit. DER-14300 gives the equivalence of path equality with existence of the specified pointwise 2-path. Alternatively, for the contradiction alone, all the needed bit-coordinate laws can simply be **granted as conjuncts of v1**.

List the eight entries in order `000,001,010,011,100,101,110,111`. Restriction to the middle-`true` slice bijects triangle tables with arbitrary four-bit rows: the inverse fills the middle-`false` slice with identities. This proves the triangle countercount on precisely the domain being counted.

For the pentagon, write the entries as \(A,B,C,D,E,F,G,H\). Applying the displayed five-term equation at `0000,0010,0011,1100,1001`, respectively, and cancelling equal bits gives
\[
A=0,\qquad C=0,\qquad D=B,\qquad G=E,\qquad F=B\oplus E.
\]
These conditions suffice as well. In fact, write
\[
T(b,e,h)=(0,b,0,b,e,b\oplus e,e,h).
\]
For a comparison with bits \((p,q,r,s)\) in order `00,01,10,11`, its four terms add to
\[
\operatorname{cob}(g)=T(p\oplus q,\ p\oplus r,\ q\oplus r).
\]
Taking \(p=s=0,\ q=b,\ r=e\) realizes every \(T(b,e,b\oplus e)\). Adding `xyz`, which changes only \(H\), realizes all the remaining \(T(b,e,h)\). Coboundaries and `xyz` satisfy the five-term equation (DER-206), and the equation is additive. The entries \(B,E,H\) recover the three independent parameters.

Rebracketing adds \(\operatorname{cob}(g)\); hence reaching the strict table means exactly being a coboundary. The readout is \(H\oplus F\). The two relevant coboundary entries are **equal**, both \(q\oplus r\), so the readout is invariant on all tables, coherent or not. It is zero at strict and one at `xyz`. Consequently every strictifiable table differs in readout from `xyz`.

| Predicate | Exact count | In ambient strict class | In ambient `xyz` class |
|---|---:|---:|---:|
| Pentagon | 8 | 4 | 4 |
| Triangle | 16 | 1 | 1 |
| Both | 2 | 1 | 1 |

Indeed, the triangle imposes \(b=e=0\) on \(T(b,e,h)\), leaving just strict and `xyz`. The other 14 triangle tables fail the pentagon. The class counts here are **intersections with ambient orbits**: all 16 comparisons are allowed on the ambient tables, not all preserve the triangle. For example, the comparison with only `01` set takes strict to mask `0xaa`, whose `001` entry violates the triangle. This does not violate readout invariance.

### Standalone Rust replay

Bit index \(4x+2y+z\) codes the carrier action at `false`, so the strict and `xyz` masks are `0x00` and `0x80`. The proposed tests compare the literal predicates, comparison reachability, and the exact counts; they do not by themselves check the path-to-bit correspondence.

```rust
const BS: [u32; 2] = [0, 1];
const XYZ: u8 = 0x80;

fn append(i: u32, b: u32) -> u32 {
    assert!(b <= 1);
    i.checked_mul(2).expect("index overflow")
        .checked_add(b).expect("index overflow")
}

fn key(x: u32, y: u32, z: u32) -> u32 {
    append(append(x, y), z)
}

fn bit(m: u8, i: u32) -> u8 {
    m.checked_shr(i).expect("invalid bit index") & 1
}

fn a3(a: u8, x: u32, y: u32, z: u32) -> u8 {
    bit(a, key(x, y, z))
}

fn a2(g: u8, x: u32, y: u32) -> u8 {
    bit(g, append(x, y))
}

fn pentagon(a: u8) -> bool {
    for w in BS {
        for x in BS {
            for y in BS {
                for z in BS {
                    let l = a3(a, w ^ x, y, z) ^ a3(a, w, x, y ^ z);
                    let r = a3(a, x, y, z) ^ (a3(a, w, x ^ y, z) ^ a3(a, w, x, y));
                    if l != r {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn triangle(a: u8) -> bool {
    for x in BS {
        for z in BS {
            if a3(a, x, 0, z) != 0 {
                return false;
            }
        }
    }
    true
}

fn readout(a: u8) -> u8 {
    a3(a, 1, 1, 1) ^ a3(a, 1, 0, 1)
}

fn move_by(a: u8, g: u8) -> u8 {
    let mut out = 0u8;
    for x in BS {
        for y in BS {
            for z in BS {
                let v = a3(a, x, y, z) ^ a2(g, y, z) ^ a2(g, x ^ y, z)
                    ^ a2(g, x, y ^ z) ^ a2(g, x, y);
                out |= v.checked_shl(key(x, y, z)).expect("invalid bit index");
            }
        }
    }
    out
}

fn bump(n: &mut u16) {
    *n = (*n).checked_add(1).expect("count overflow");
}

#[test]
fn checked_controls() {
    assert!(pentagon(0) && triangle(0));
    assert!(pentagon(XYZ) && triangle(XYZ));
    assert_eq!((readout(0), readout(XYZ)), (0, 1));
    assert!(!pentagon(1) && !triangle(1));
    assert!(!pentagon(4) && triangle(4));
    assert_eq!(move_by(0, 2), 0xaa);
    assert_eq!(move_by(0xaa, 2), 0);
    assert!(pentagon(0xaa) && !triangle(0xaa));
}

#[test]
fn checked_census() {
    let mut tables = 0u16;
    let mut pairs = 0u16;
    let mut coherent = Vec::new();
    let mut both = Vec::new();
    let mut nt = 0u16;
    let mut p_by_bit = [0u16; 2];
    let mut both_by_bit = [0u16; 2];

    for code in 0u16..=255 {
        let a = u8::try_from(code).expect("table conversion refused");
        bump(&mut tables);
        let p = pentagon(a);
        let t = triangle(a);
        let r = readout(a);
        let i = usize::try_from(r).expect("index conversion refused");
        let mut to_strict = false;
        let mut to_xyz = false;
        for g in 0u8..16 {
            bump(&mut pairs);
            let m = move_by(a, g);
            assert_eq!(readout(m), r);
            assert_eq!(pentagon(m), p);
            assert_eq!(move_by(m, g), a);
            to_strict |= m == 0;
            to_xyz |= m == XYZ;
        }
        assert_eq!(to_strict, p && r == 0);
        assert_eq!(to_xyz, p && r == 1);
        if p {
            coherent.push(a);
            bump(&mut p_by_bit[i]);
        }
        if t {
            bump(&mut nt);
        }
        if p && t {
            both.push(a);
            bump(&mut both_by_bit[i]);
        }
    }
    assert_eq!((tables, pairs), (256, 4096));
    assert_eq!(coherent, vec![0, 42, 90, 112, 128, 170, 218, 240]);
    assert_eq!(nt, 16);
    assert_eq!(both, vec![0, XYZ]);
    assert_eq!(p_by_bit, [4, 4]);
    assert_eq!(both_by_bit, [1, 1]);
}
```

### Standalone core candidate

To make the formal correspondence inspectable, the block uses carrier **and** result bijections with an observation law, not a bit in place of a path or an assumed codec. `triangle_census` uses the actual path classification proved in the block: it exhibits inverse maps between the subtype of triangle families and a row type with a duplicate-free exhaustive list of length 16. `Z2Associator` inside the block restates the bit formulas locally. These standalone definitions are not repository imports; correspondence with the named repository declarations remains a separate review.

```lean
namespace HC3

def bx : Bool → Bool → Bool
  | false, y => y
  | true, y => !y

structure Bij (A B : Type) where
  fwd : A → B
  bwd : B → A
  bf : ∀ x, bwd (fwd x) = x
  fb : ∀ y, fwd (bwd y) = y

variable {A B C : Type}

private theorem bij_ext {u v : Bij A B} (h : ∀ x, u.fwd x = v.fwd x) : u = v := by
  have k : ∀ y, u.bwd y = v.bwd y := by
    intro y
    calc
      u.bwd y = u.bwd (v.fwd (v.bwd y)) := congrArg u.bwd (v.fb y).symm
      _ = u.bwd (u.fwd (v.bwd y)) := congrArg u.bwd (h _).symm
      _ = v.bwd y := u.bf _
  have hf := funext h
  have hb := funext k
  cases u
  cases v
  cases hf
  cases hb
  rfl

def biId (D : Type) : Bij D D :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

def biInv (i : Bij A B) : Bij B A := ⟨i.bwd, i.fwd, i.fb, i.bf⟩

def biComp (i : Bij A B) (j : Bij B C) : Bij A C :=
  ⟨fun x => j.fwd (i.fwd x), fun z => i.bwd (j.bwd z),
   fun x => (congrArg i.bwd (j.bf _)).trans (i.bf x),
   fun z => (congrArg j.fwd (i.fb _)).trans (j.fb z)⟩

structure Pres where
  Car : Type
  Res : Type
  obs : Car → Car → Res

structure WPath (P Q : Pres) where
  car : Bij P.Car Q.Car
  res : Bij P.Res Q.Res
  ok : ∀ x y, res.fwd (P.obs x y) = Q.obs (car.fwd x) (car.fwd y)

variable {P Q R : Pres}

def idPath (D : Pres) : WPath D D := ⟨biId _, biId _, fun _ _ => rfl⟩

def compPath (k : WPath P Q) (l : WPath Q R) : WPath P R :=
  ⟨biComp k.car l.car, biComp k.res l.res,
   fun x y => (congrArg l.res.fwd (k.ok x y)).trans (l.ok _ _)⟩

def invPath (k : WPath P Q) : WPath Q P :=
  ⟨biInv k.car, biInv k.res, by
    intro x y
    have h := k.ok (k.car.bwd x) (k.car.bwd y)
    simp only [k.car.fb] at h
    exact (congrArg k.res.bwd h).symm.trans (k.res.bf _)⟩

private theorem path_ext {k l : WPath P Q}
    (h : ∀ x, k.car.fwd x = l.car.fwd x)
    (j : ∀ y, k.res.fwd y = l.res.fwd y) : k = l := by
  have hc := bij_ext h
  have hr := bij_ext j
  cases k
  cases l
  cases hc
  cases hr
  rfl

structure WPath2 (k l : WPath P Q) : Type where
  car_htpy : ∀ x, k.car.fwd x = l.car.fwd x
  res_htpy : ∀ y, k.res.fwd y = l.res.fwd y

theorem wpath2_nonempty_iff_eq (k l : WPath P Q) :
    Nonempty (WPath2 k l) ↔ k = l := by
  constructor
  · rintro ⟨h⟩
    exact path_ext h.car_htpy h.res_htpy
  · rintro rfl
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩⟩

def xorPres : Pres := ⟨Bool, Bool, bx⟩
abbrev Aut := WPath xorPres xorPres

private def negBij : Bij Bool Bool :=
  ⟨fun x => !x, fun x => !x, by intro x; cases x <;> rfl,
    by intro x; cases x <;> rfl⟩

def xorNegPath : Aut :=
  ⟨negBij, biId Bool, by intro x y; cases x <;> cases y <;> rfl⟩

def isoOfBit : Bool → Aut
  | false => idPath xorPres
  | true => xorNegPath

def bitOfIso (k : Aut) : Bool := k.car.fwd false

theorem isoOfBit_false : isoOfBit false = idPath xorPres := rfl

theorem isoOfBit_xor (u v : Bool) :
    isoOfBit (bx u v) = compPath (isoOfBit u) (isoOfBit v) := by
  cases u <;> cases v <;> apply path_ext <;> intro x <;> cases x <;> rfl

theorem isoOfBit_inv (u : Bool) : invPath (isoOfBit u) = isoOfBit u := by
  cases u <;> apply path_ext <;> intro x <;> cases x <;> rfl

theorem bitOfIso_isoOfBit (u : Bool) : bitOfIso (isoOfBit u) = u := by
  cases u <;> rfl

theorem isoOfBit_injective {u v : Bool} (h : isoOfBit u = isoOfBit v) : u = v := by
  simpa only [bitOfIso_isoOfBit] using congrArg bitOfIso h

private theorem act (k : Aut) (x : Bool) : k.car.fwd x = bx (bitOfIso k) x := by
  have hn : k.car.fwd false ≠ k.car.fwd true := by
    intro h
    have hh : false = true :=
      (k.car.bf false).symm.trans ((congrArg k.car.bwd h).trans (k.car.bf true))
    cases hh
  change k.car.fwd x = bx (k.car.fwd false) x
  cases x with
  | false => cases k.car.fwd false <;> rfl
  | true =>
    cases h : k.car.fwd false <;> cases j : k.car.fwd true <;> simp_all [bx]

private theorem res_act (k : Aut) (x : Bool) : k.res.fwd x = x := by
  calc
    k.res.fwd x = bx (bitOfIso k) (k.car.fwd x) := k.ok false x
    _ = bx (bitOfIso k) (bx (bitOfIso k) x) := congrArg (bx (bitOfIso k)) (act k x)
    _ = x := by cases bitOfIso k <;> cases x <;> rfl

private theorem iso_car (u x : Bool) : (isoOfBit u).car.fwd x = bx u x := by
  cases u <;> rfl

private theorem iso_res (u x : Bool) : (isoOfBit u).res.fwd x = x := by
  cases u <;> rfl

theorem every_wpath_xorPres_eq_isoOfBit (k : Aut) : k = isoOfBit (bitOfIso k) :=
  path_ext (fun x => (act k x).trans (iso_car _ x).symm)
    (fun x => (res_act k x).trans (iso_res _ x).symm)

private theorem represented (k : Aut) : ∃ u, k = isoOfBit u :=
  ⟨_, every_wpath_xorPres_eq_isoOfBit k⟩

private theorem bit_comp (k l : Aut) :
    bitOfIso (compPath k l) = bx (bitOfIso k) (bitOfIso l) := by
  obtain ⟨u, rfl⟩ := represented k
  obtain ⟨v, rfl⟩ := represented l
  simp only [← isoOfBit_xor, bitOfIso_isoOfBit]

private theorem bit_inv (k : Aut) : bitOfIso (invPath k) = bitOfIso k := by
  obtain ⟨u, rfl⟩ := represented k
  rw [isoOfBit_inv]

private theorem path_eq_bits (k l : Aut) : k = l ↔ bitOfIso k = bitOfIso l :=
  ⟨congrArg bitOfIso, fun h => (every_wpath_xorPres_eq_isoOfBit k).trans
    ((congrArg isoOfBit h).trans (every_wpath_xorPres_eq_isoOfBit l).symm)⟩

namespace Z2Associator
abbrev T2 := Bool → Bool → Bool
abbrev T3 := Bool → Bool → Bool → Bool

def Coherent (a : T3) : Prop := ∀ w x y z,
  bx (a (bx w x) y z) (a w x (bx y z)) =
    bx (a x y z) (bx (a w (bx x y) z) (a w x y))

def xyz : T3 := fun x y z => x && y && z

def cob (g : T2) : T3 := fun x y z =>
  bx (g y z) (bx (g (bx x y) z) (bx (g x (bx y z)) (g x y)))

def IsCoboundary (a : T3) : Prop := ∃ g : T2, a = cob g
end Z2Associator

abbrev Family := Bool → Bool → Bool → Aut
abbrev Comparison := Bool → Bool → Aut

def isoAssociator (a : Z2Associator.T3) : Family := fun x y z => isoOfBit (a x y z)
def strictAssociator : Family := fun _ _ _ => idPath xorPres
def xyzAssociator := isoAssociator Z2Associator.xyz

theorem family_rep (a : Family) :
    a = isoAssociator (fun x y z => bitOfIso (a x y z)) := by
  funext x y z
  exact every_wpath_xorPres_eq_isoOfBit _

def leftSide (a : Family) (w x y z : Bool) :=
  compPath (a (bx w x) y z) (a w x (bx y z))

def rightSide (a : Family) (w x y z : Bool) :=
  compPath (a x y z) (compPath (a w (bx x y) z) (a w x y))

def PentagonXor (a : Family) : Prop := ∀ w x y z, leftSide a w x y z = rightSide a w x y z
def Pentagon2Xor (a : Family) : Prop :=
  ∀ w x y z, Nonempty (WPath2 (leftSide a w x y z) (rightSide a w x y z))
def TriangleXor (a : Family) : Prop := ∀ x z, a x false z = idPath xorPres

theorem pentagon2_iff (a : Family) : Pentagon2Xor a ↔ PentagonXor a := by
  simp only [Pentagon2Xor, PentagonXor, wpath2_nonempty_iff_eq]

theorem pentagonXor_isoAssociator_iff (a : Z2Associator.T3) :
    PentagonXor (isoAssociator a) ↔ Z2Associator.Coherent a := by
  simp only [PentagonXor, leftSide, rightSide, path_eq_bits, bit_comp,
    isoAssociator, bitOfIso_isoOfBit, Z2Associator.Coherent]

theorem triangleXor_isoAssociator_iff (a : Z2Associator.T3) :
    TriangleXor (isoAssociator a) ↔ ∀ x z, a x false z = false := by
  simp only [TriangleXor, path_eq_bits, isoAssociator, bitOfIso_isoOfBit,
    bitOfIso, idPath, biId]

theorem xyzAssociator_pentagon_and_triangle :
    PentagonXor xyzAssociator ∧ TriangleXor xyzAssociator := by
  constructor
  · apply (pentagonXor_isoAssociator_iff Z2Associator.xyz).2
    intro w x y z
    cases w <;> cases x <;> cases y <;> cases z <;> rfl
  · apply (triangleXor_isoAssociator_iff Z2Associator.xyz).2
    intro x z
    cases x <;> cases z <;> rfl

def rebracketAssociator (g : Comparison) (a : Family) : Family := fun x y z =>
  compPath (a x y z) (compPath (g y z) (compPath (invPath (g (bx x y) z))
    (compPath (g x (bx y z)) (invPath (g x y)))))

private theorem rebracket_bits (g : Comparison) (a : Family) (x y z : Bool) :
    bitOfIso (rebracketAssociator g a x y z) =
      bx (bitOfIso (a x y z)) (Z2Associator.cob (fun i j => bitOfIso (g i j)) x y z) := by
  simp only [rebracketAssociator, bit_comp, bit_inv, Z2Associator.cob]

theorem rebracket_iso (g : Comparison) (a : Z2Associator.T3) :
    rebracketAssociator g (isoAssociator a) = isoAssociator (fun x y z =>
      bx (a x y z) (Z2Associator.cob (fun i j => bitOfIso (g i j)) x y z)) := by
  funext x y z
  apply (path_eq_bits _ _).2
  simp only [rebracket_bits, isoAssociator, bitOfIso_isoOfBit]

def MonoidalEquiv (a b : Family) : Prop := ∃ g, rebracketAssociator g a = b
def Strictifiable (a : Family) : Prop := MonoidalEquiv a strictAssociator

private theorem bx_zero (p q : Bool) : bx p q = false ↔ p = q := by
  cases p <;> cases q <;> decide

theorem strictifiable_iff_coboundary (a : Z2Associator.T3) :
    Strictifiable (isoAssociator a) ↔ Z2Associator.IsCoboundary a := by
  constructor
  · rintro ⟨g, h⟩
    refine ⟨fun i j => bitOfIso (g i j), ?_⟩
    funext x y z
    have e := congrArg (fun f : Family => bitOfIso (f x y z)) h
    change bitOfIso (rebracketAssociator g (isoAssociator a) x y z) = false at e
    simp only [rebracket_bits, isoAssociator, bitOfIso_isoOfBit] at e
    exact (bx_zero _ _).1 e
  · rintro ⟨t, h⟩
    let g : Comparison := fun i j => isoOfBit (t i j)
    refine ⟨g, ?_⟩
    funext x y z
    apply (path_eq_bits _ _).2
    change bitOfIso (rebracketAssociator g (isoAssociator a) x y z) = false
    simp only [rebracket_bits, g, isoAssociator, bitOfIso_isoOfBit]
    exact (bx_zero _ _).2 (congrArg (fun f : Z2Associator.T3 => f x y z) h)

def monoidalParityReadout (a : Family) :=
  bx (bitOfIso (a true true true)) (bitOfIso (a true false true))

private theorem cob_pair (t : Z2Associator.T2) :
    Z2Associator.cob t true true true = Z2Associator.cob t true false true := by
  change bx (t true true) (bx (t false true) (bx (t true false) (t true true))) =
    bx (t false true) (bx (t true true) (bx (t true true) (t true false)))
  cases t true true <;> cases t false true <;> cases t true false <;> rfl

private theorem cancel_pair (p q s : Bool) : bx (bx p s) (bx q s) = bx p q := by
  cases p <;> cases q <;> cases s <;> rfl

theorem monoidalParityReadout_rebracket_eq (g : Comparison) (a : Family) :
    monoidalParityReadout (rebracketAssociator g a) = monoidalParityReadout a := by
  simp only [monoidalParityReadout, rebracket_bits, cob_pair, cancel_pair]

theorem strict_readout : monoidalParityReadout strictAssociator = false := rfl
theorem xyz_readout : monoidalParityReadout xyzAssociator = true := rfl

private theorem strictifiable_readout {a : Family} (h : Strictifiable a) :
    monoidalParityReadout a = false := by
  obtain ⟨g, hg⟩ := h
  exact (monoidalParityReadout_rebracket_eq g a).symm.trans
    ((congrArg monoidalParityReadout hg).trans strict_readout)

theorem xyzAssociator_not_strictifiable : ¬ Strictifiable xyzAssociator := by
  intro h
  have hh : true = false := strictifiable_readout h
  cases hh

theorem strictification_must_change_readout (a : Family) (h : Strictifiable a) :
    monoidalParityReadout a ≠ monoidalParityReadout xyzAssociator := by
  rw [strictifiable_readout h, xyz_readout]
  decide

abbrev Normal := {a : Family // TriangleXor a}

structure Four where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool
  deriving DecidableEq

def atRow (q : Four) : Bool → Bool → Bool
  | false, false => q.ff
  | false, true => q.ft
  | true, false => q.tf
  | true, true => q.tt

def pack (n : Normal) : Four :=
  ⟨bitOfIso (n.val false true false), bitOfIso (n.val false true true),
   bitOfIso (n.val true true false), bitOfIso (n.val true true true)⟩

def unpack (q : Four) : Normal :=
  ⟨fun x y z => if y then isoOfBit (atRow q x z) else idPath xorPres,
   by intro x z; rfl⟩

private theorem back_row (q : Four) : pack (unpack q) = q := by
  cases q
  simp [pack, unpack, atRow, bitOfIso_isoOfBit]

private theorem back_family (n : Normal) : unpack (pack n) = n := by
  apply Subtype.ext
  funext x y z
  cases y with
  | false => exact (n.property x z).symm
  | true => cases x <;> cases z <;> exact (every_wpath_xorPres_eq_isoOfBit _).symm

def rows : List Four := do
  let a ← [false, true]
  let b ← [false, true]
  let c ← [false, true]
  let d ← [false, true]
  pure (Four.mk a b c d)

theorem triangle_census :
    (∀ n : Normal, unpack (pack n) = n) ∧
    (∀ q : Four, pack (unpack q) = q) ∧
    (∀ q : Four, q ∈ rows) ∧ rows.Nodup ∧ rows.length = 16 ∧ rows.length ≠ 64 := by
  refine ⟨back_family, back_row, ?_, ?_⟩
  · intro q
    cases q with
    | mk a b c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide
  · decide

end HC3
```

**Terms and run status.** The obstruction concerns only the specified Bool grading, `xorPres` fibers, and unrestricted two-table comparisons; it says nothing against ungraded strictness or strictification in a larger comparison class. The 1-paths and 2-paths above are witnessed data, not a quotient. Neither revised file was run here. There is no observed test pass, Lean elaboration, axiom audit, or repository correspondence check for these blocks. The mathematical refutation is the incompatibility between two required conjuncts, not a conclusion inferred from those checks.

**Statement (under 500 characters).** The triangle fixes four of eight path bits, leaving 16 tables, not 64. The pentagon leaves three free bits, giving 8 tables split 4/4 by parity. Only strict and xyz satisfy both laws. Every comparison preserves parity on the ambient tables, though not every comparison preserves the triangle. The strictification obstruction survives; the frozen census does not.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Frozen HC3 together with its census, on all Bool^3 -> WPath xorPres xorPres families with xor grading, identity unitors, and all Bool^2 -> WPath xorPres xorPres comparisons.",
  "counterexample": "Part 1 gives exactly two self-paths including the identity. Restricting a triangle family to y=true bijects such families with four-bit rows, since its y=false slice must be all identities. This gives exactly 16, contradicting the required 64. The pentagon count is 8 and the joint count is 2.",
  "lean_theorems": [
    "HC3.wpath2_nonempty_iff_eq",
    "HC3.isoOfBit_false",
    "HC3.isoOfBit_xor",
    "HC3.isoOfBit_inv",
    "HC3.bitOfIso_isoOfBit",
    "HC3.isoOfBit_injective",
    "HC3.every_wpath_xorPres_eq_isoOfBit",
    "HC3.family_rep",
    "HC3.pentagon2_iff",
    "HC3.pentagonXor_isoAssociator_iff",
    "HC3.triangleXor_isoAssociator_iff",
    "HC3.xyzAssociator_pentagon_and_triangle",
    "HC3.rebracket_iso",
    "HC3.strictifiable_iff_coboundary",
    "HC3.monoidalParityReadout_rebracket_eq",
    "HC3.strict_readout",
    "HC3.xyz_readout",
    "HC3.xyzAssociator_not_strictifiable",
    "HC3.strictification_must_change_readout",
    "HC3.triangle_census"
  ],
  "terms": [
    "Counts are of total functions before comparison.",
    "The triangle fixes the entire middle-false slice.",
    "Class counts for normalized tables are intersections with ambient comparison orbits.",
    "Readout is the xor of the two specified carrier actions at false."
  ],
  "blockers": [
    "Revised Rust and Lean files were not executed; no elaboration or selected-declaration axiom audit is reported.",
    "The standalone Lean file reconstructs the path structures and Z2Associator formulas locally. Its correspondence to the actual repository declarations has not been machine-checked or independently audited."
  ],
  "statement500": "The triangle fixes four of eight path bits, leaving 16 tables, not 64. The pentagon leaves three free bits, giving 8 tables split 4/4 by parity. Only strict and xyz satisfy both laws. Every comparison preserves parity on the ambient tables, though not every comparison preserves the triangle. The strictification obstruction survives; the frozen census does not."
}
```