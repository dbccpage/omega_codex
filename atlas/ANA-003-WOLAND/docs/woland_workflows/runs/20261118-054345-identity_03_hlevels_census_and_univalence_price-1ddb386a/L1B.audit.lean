namespace I3

structure Bij (X Y : Type) where
  fwd : X → Y
  bwd : Y → X
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

def Bij.refl (X : Type) : Bij X X :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Bij.symm (p : Bij X Y) : Bij Y X :=
  ⟨p.bwd, p.fwd, p.bwd_fwd, p.fwd_bwd⟩

def Bij.trans (p : Bij X Y) (q : Bij Y Z) : Bij X Z where
  fwd x := q.fwd (p.fwd x)
  bwd z := p.bwd (q.bwd z)
  fwd_bwd z :=
    (congrArg q.fwd (p.fwd_bwd (q.bwd z))).trans (q.fwd_bwd z)
  bwd_fwd x :=
    (congrArg p.bwd (q.bwd_fwd (p.fwd x))).trans (p.bwd_fwd x)

theorem Bij.eqOfFwd {p q : Bij X Y} (h : ∀ x, p.fwd x = q.fwd x) :
    p = q := by
  cases p with
  | mk f g t s =>
    cases q with
    | mk f' g' t' s' =>
      have ef : f = f' := funext h
      cases ef
      have eg : g = g' := funext fun y =>
        (congrArg g (t' y)).symm.trans (s (g' y))
      cases eg
      rfl

structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ x y, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ x y z, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

structure PresIso (P : DiffObs X R) (Q : DiffObs Y S) where
  car : Bij X Y
  res : Bij R S
  delta_transport : ∀ x y, res.fwd (P.delta x y) = Q.delta (car.fwd x) (car.fwd y)
  zero_transport : ∀ r, P.Zero r ↔ Q.Zero (res.fwd r)

namespace PresIso

variable {X R Y S Z T : Type}
variable {P : DiffObs X R} {Q : DiffObs Y S} {U : DiffObs Z T}

def refl (D : DiffObs X R) : PresIso D D :=
  ⟨Bij.refl X, Bij.refl R, fun _ _ => rfl, fun _ => Iff.rfl⟩

def symm (k : PresIso P Q) : PresIso Q P where
  car := k.car.symm
  res := k.res.symm
  delta_transport x y := by
    have e := congrArg k.res.bwd (k.delta_transport (k.car.bwd x) (k.car.bwd y))
    simpa only [Bij.symm, k.car.fwd_bwd, k.res.bwd_fwd] using e.symm
  zero_transport r := by
    simpa only [Bij.symm, k.res.fwd_bwd] using (k.zero_transport (k.res.bwd r)).symm

def trans (k : PresIso P Q) (l : PresIso Q U) : PresIso P U where
  car := k.car.trans l.car
  res := k.res.trans l.res
  delta_transport x y :=
    (congrArg l.res.fwd (k.delta_transport x y)).trans (l.delta_transport _ _)
  zero_transport r := (k.zero_transport r).trans (l.zero_transport _)

theorem eqOfFwds {k l : PresIso P Q}
    (c : ∀ x, k.car.fwd x = l.car.fwd x)
    (r : ∀ x, k.res.fwd x = l.res.fwd x) : k = l := by
  cases k with
  | mk a b t z =>
    cases l with
    | mk a' b' t' z' =>
      have ea : a = a' := Bij.eqOfFwd c
      have eb : b = b' := Bij.eqOfFwd r
      cases ea
      cases eb
      rfl

end PresIso

structure Pres where
  X : Type
  R : Type
  obs : DiffObs X R

abbrev WPath (A B : Pres) := PresIso A.obs B.obs

structure WPath2 {A B : Pres} (k l : WPath A B) : Type where
  car_htpy : ∀ x, k.car.fwd x = l.car.fwd x
  res_htpy : ∀ r, k.res.fwd r = l.res.fwd r

def IsPropPath (A B : Pres) : Prop :=
  ∀ k l : WPath A B, Nonempty (WPath2 (A := A) (B := B) k l)

def IsSetPres (A : Pres) : Prop := IsPropPath A A

theorem isSetPres_iff_aut_trivial (A : Pres) :
    IsSetPres A ↔ ∀ k : PresIso A.obs A.obs, k = PresIso.refl A.obs := by
  constructor
  · intro h k
    obtain ⟨v⟩ := h k (PresIso.refl _)
    exact PresIso.eqOfFwds v.car_htpy v.res_htpy
  · intro h k l
    have e := (h k).trans (h l).symm
    cases e
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩⟩

private theorem along {A B : Pres} (k : WPath A B) (h : IsSetPres A) :
    IsSetPres B := by
  apply (isSetPres_iff_aut_trivial B).mpr
  intro l
  have e := (isSetPres_iff_aut_trivial A).mp h ((k.trans l).trans k.symm)
  apply PresIso.eqOfFwds
  · intro y
    have v := congrArg (fun w : PresIso A.obs A.obs =>
      k.car.fwd (w.car.fwd (k.car.bwd y))) e
    simpa only [PresIso.trans, PresIso.refl, PresIso.symm, Bij.trans, Bij.refl,
      Bij.symm, id_eq, k.car.fwd_bwd] using v
  · intro y
    have v := congrArg (fun w : PresIso A.obs A.obs =>
      k.res.fwd (w.res.fwd (k.res.bwd y))) e
    simpa only [PresIso.trans, PresIso.refl, PresIso.symm, Bij.trans, Bij.refl,
      Bij.symm, id_eq, k.res.fwd_bwd] using v

theorem isSetPres_invariant {A B : Pres} (k : WPath A B) :
    IsSetPres A ↔ IsSetPres B :=
  ⟨along (A := A) (B := B) k, along (A := B) (B := A) k.symm⟩

def one : Pres :=
  ⟨Unit, Unit, ⟨fun _ _ => (), fun _ => True, fun _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩⟩

theorem one_set : IsSetPres one :=
  (isSetPres_iff_aut_trivial one).mpr fun _ =>
    PresIso.eqOfFwds (fun _ => Subsingleton.elim (_ : Unit) _)
                     (fun _ => Subsingleton.elim (_ : Unit) _)

def xd (x y : Bool) : Bool := if x then !y else y

def xorObs : DiffObs Bool Bool where
  delta := xd
  Zero r := r = false
  zero_refl x := by cases x <;> decide
  zero_symm x y := by cases x <;> cases y <;> decide
  zero_trans x y z := by cases x <;> cases y <;> cases z <;> decide

def xorPres : Pres := ⟨Bool, Bool, xorObs⟩
def idPath (A : Pres) : WPath A A := PresIso.refl _
def negIso : WPath xorPres xorPres where
  car := ⟨Bool.not, Bool.not, fun x => by cases x <;> rfl,
    fun x => by cases x <;> rfl⟩
  res := Bij.refl _
  delta_transport x y := by cases x <;> cases y <;> rfl
  zero_transport _ := Iff.rfl

theorem neg_ne_id : negIso ≠ idPath xorPres := by
  intro h
  have e := congrArg (fun k : WPath xorPres xorPres => k.car.fwd false) h
  change true = false at e
  cases e

theorem xor_complete (k : WPath xorPres xorPres) :
    k = PresIso.refl xorObs ∨ k = negIso := by
  have diff : k.car.fwd false ≠ k.car.fwd true := by
    intro h
    have e := congrArg k.car.bwd h
    rw [k.car.bwd_fwd, k.car.bwd_fwd] at e
    cases e
  cases a : k.car.fwd false <;> cases b : k.car.fwd true
  · exact False.elim (diff (a.trans b.symm))
  · left
    apply PresIso.eqOfFwds
    · intro x
      cases x
      · exact a
      · exact b
    · intro r
      cases r <;>
        simpa [xorPres, xorObs, xd, a, b, PresIso.refl, Bij.refl] using
          (k.delta_transport false _)
  · right
    apply PresIso.eqOfFwds
    · intro x
      cases x
      · exact a
      · exact b
    · intro r
      cases r
      · have e := k.delta_transport false false
        change k.res.fwd false = xd (k.car.fwd false) (k.car.fwd false) at e
        rw [a] at e
        exact e
      · have e := k.delta_transport false true
        change k.res.fwd true = xd (k.car.fwd false) (k.car.fwd true) at e
        rw [a,b] at e
        exact e
  · exact False.elim (diff (a.trans b.symm))

theorem xor_not_set : ¬ IsSetPres xorPres :=
  fun h => neg_ne_id ((isSetPres_iff_aut_trivial xorPres).mp h negIso)

private abbrev Four := Bool × Bool
private def sw (a b x : Four) := if x = a then b else if x = b then a else x

private theorem sw2 (a b : Four) (d : a ≠ b) (x : Four) :
    sw a b (sw a b x) = x := by
  by_cases u : x = a
  · subst x
    simp [sw,d,Ne.symm d]
  · by_cases v : x = b
    · subst x
      simp [sw,d,Ne.symm d]
    · simp [sw,u,v]

private theorem noSwap (P : DiffObs Unit Four) (s : IsSetPres ⟨Unit,Four,P⟩)
    (a b : Four) (ab : a ≠ b) (da : P.delta () () ≠ a) (db : P.delta () () ≠ b)
    (hz : P.Zero a ↔ P.Zero b) : False := by
  let k : PresIso P P := {
    car := Bij.refl Unit
    res := ⟨sw a b, sw a b, sw2 a b ab, sw2 a b ab⟩
    delta_transport := by
      intro x y
      cases x
      cases y
      change sw a b (P.delta () ()) = P.delta () ()
      simp [sw,da,db]
    zero_transport := by
      intro x
      change P.Zero x ↔ P.Zero (sw a b x)
      by_cases u : x = a
      · subst x
        simpa [sw] using hz
      · by_cases v : x = b
        · subst x
          simpa [sw,u] using hz.symm
        · simp [sw,u,v]
  }
  have e := (isSetPres_iff_aut_trivial ⟨Unit,Four,P⟩).mp s k
  have f := congrArg (fun w : PresIso P P => w.res.fwd a) e
  change sw a b a = a at f
  exact ab (by simpa [sw] using f.symm)

private theorem noThree {p q r : Prop} (a : ¬ (p ↔ q))
    (b : ¬ (p ↔ r)) (c : ¬ (q ↔ r)) : False := by
  have np : ¬p := by
    intro hp
    have nq : ¬q := fun hq => a ⟨fun _ => hq, fun _ => hp⟩
    have nr : ¬r := fun hr => b ⟨fun _ => hr, fun _ => hp⟩
    exact c ⟨fun hq => (nq hq).elim, fun hr => (nr hr).elim⟩
  have nq : ¬q := by
    intro hq
    have nr : ¬r := fun hr => c ⟨fun _ => hr, fun _ => hq⟩
    exact b ⟨fun hp => (np hp).elim, fun hr => (nr hr).elim⟩
  exact a ⟨fun hp => (np hp).elim, fun hq => (nq hq).elim⟩

theorem unitFour_not_set (P : DiffObs Unit (Bool × Bool)) :
    ¬ IsSetPres ⟨Unit,Bool × Bool,P⟩ := by
  intro s
  have four (d : Four) : ∃ a b c : Four,
      d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨i,j⟩ := d
    refine ⟨(!i,j),(i,!j),(!i,!j),?_⟩
    cases i <;> cases j <;> decide
  obtain ⟨a,b,c,da,db,dc,ab,ac,bc⟩ := four (P.delta () ())
  exact noThree (noSwap P s a b ab da db) (noSwap P s a c ac da dc)
                (noSwap P s b c bc db dc)

def offImageObs : DiffObs Unit (Bool × Bool) :=
  ⟨fun _ _ => (false,false), fun r => r = (false,false), fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem offImage_not_set : ¬ IsSetPres ⟨Unit,Bool × Bool,offImageObs⟩ :=
  unitFour_not_set _

def wBij (A B : Pres) : Bij (WPath A B) (PresIso A.obs B.obs) := Bij.refl _

theorem wBij_id (A : Pres) : (wBij A A).fwd (idPath A) = PresIso.refl A.obs := rfl

theorem wBij_trans {A B C : Pres} (k : WPath A B) (l : WPath B C) :
    (wBij A C).fwd (k.trans l) = ((wBij A B).fwd k).trans ((wBij B C).fwd l) := rfl

theorem wBij_symm {A B : Pres} (k : WPath A B) :
    (wBij B A).fwd k.symm = ((wBij A B).fwd k).symm := rfl

def bundledOfEq {A B : Pres} (h : A = B) : WPath A B := by
  cases h
  exact PresIso.refl _

def HostEqUnivalentAt (A B : Pres) : Prop :=
  ∀ k : WPath A B, ∃ h : A = B, bundledOfEq h = k

def HostEqUnivalenceOnClass (C : Pres → Prop) : Prop :=
  ∀ A B, C A → C B → HostEqUnivalentAt A B

theorem bundled_rfl (A : Pres) : bundledOfEq (rfl : A = A) = PresIso.refl A.obs := rfl

theorem bundled_injective {A B : Pres} (p q : A = B) :
    bundledOfEq p = bundledOfEq q → p = q := fun _ => rfl

theorem host_self_iff (A : Pres) : HostEqUnivalentAt A A ↔ IsSetPres A := by
  rw [isSetPres_iff_aut_trivial]
  constructor
  · intro h k
    obtain ⟨p,e⟩ := h k
    exact e.symm
  · intro h k
    exact ⟨rfl,(h k).symm⟩

theorem xor_not_host : ¬ HostEqUnivalentAt xorPres xorPres :=
  fun h => xor_not_set ((host_self_iff _).mp h)

theorem class_self_iff (C : Pres → Prop) :
    (∀ A, C A → HostEqUnivalentAt A A) ↔ (∀ A, C A → IsSetPres A) :=
  ⟨fun h A c => (host_self_iff A).mp (h A c),
   fun h A c => (host_self_iff A).mpr (h A c)⟩

theorem class_rigid {C : Pres → Prop} (h : HostEqUnivalenceOnClass C) :
    ∀ A, C A → IsSetPres A :=
  (class_self_iff C).mp fun A c => h A A c c

end I3

#check I3.Bij.eqOfFwd
#print axioms I3.Bij.eqOfFwd
#check I3.PresIso.eqOfFwds
#print axioms I3.PresIso.eqOfFwds
#check I3.isSetPres_iff_aut_trivial
#print axioms I3.isSetPres_iff_aut_trivial
#check I3.isSetPres_invariant
#print axioms I3.isSetPres_invariant
#check I3.one_set
#print axioms I3.one_set
#check I3.neg_ne_id
#print axioms I3.neg_ne_id
#check I3.xor_complete
#print axioms I3.xor_complete
#check I3.xor_not_set
#print axioms I3.xor_not_set
#check I3.unitFour_not_set
#print axioms I3.unitFour_not_set
#check I3.offImage_not_set
#print axioms I3.offImage_not_set
#check I3.wBij
#print axioms I3.wBij
#check I3.wBij_id
#print axioms I3.wBij_id
#check I3.wBij_trans
#print axioms I3.wBij_trans
#check I3.wBij_symm
#print axioms I3.wBij_symm
#check I3.bundled_rfl
#print axioms I3.bundled_rfl
#check I3.bundled_injective
#print axioms I3.bundled_injective
#check I3.host_self_iff
#print axioms I3.host_self_iff
#check I3.xor_not_host
#print axioms I3.xor_not_host
#check I3.class_self_iff
#print axioms I3.class_self_iff
#check I3.class_rigid
#print axioms I3.class_rigid
