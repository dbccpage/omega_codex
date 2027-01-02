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

#check HC3.wpath2_nonempty_iff_eq
#print axioms HC3.wpath2_nonempty_iff_eq
#check HC3.isoOfBit_false
#print axioms HC3.isoOfBit_false
#check HC3.isoOfBit_xor
#print axioms HC3.isoOfBit_xor
#check HC3.isoOfBit_inv
#print axioms HC3.isoOfBit_inv
#check HC3.bitOfIso_isoOfBit
#print axioms HC3.bitOfIso_isoOfBit
#check HC3.isoOfBit_injective
#print axioms HC3.isoOfBit_injective
#check HC3.every_wpath_xorPres_eq_isoOfBit
#print axioms HC3.every_wpath_xorPres_eq_isoOfBit
#check HC3.family_rep
#print axioms HC3.family_rep
#check HC3.pentagon2_iff
#print axioms HC3.pentagon2_iff
#check HC3.pentagonXor_isoAssociator_iff
#print axioms HC3.pentagonXor_isoAssociator_iff
#check HC3.triangleXor_isoAssociator_iff
#print axioms HC3.triangleXor_isoAssociator_iff
#check HC3.xyzAssociator_pentagon_and_triangle
#print axioms HC3.xyzAssociator_pentagon_and_triangle
#check HC3.rebracket_iso
#print axioms HC3.rebracket_iso
#check HC3.strictifiable_iff_coboundary
#print axioms HC3.strictifiable_iff_coboundary
#check HC3.monoidalParityReadout_rebracket_eq
#print axioms HC3.monoidalParityReadout_rebracket_eq
#check HC3.strict_readout
#print axioms HC3.strict_readout
#check HC3.xyz_readout
#print axioms HC3.xyz_readout
#check HC3.xyzAssociator_not_strictifiable
#print axioms HC3.xyzAssociator_not_strictifiable
#check HC3.strictification_must_change_readout
#print axioms HC3.strictification_must_change_readout
#check HC3.triangle_census
#print axioms HC3.triangle_census
