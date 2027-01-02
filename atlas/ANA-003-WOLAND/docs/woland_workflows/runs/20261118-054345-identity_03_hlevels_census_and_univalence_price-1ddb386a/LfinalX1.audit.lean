namespace I3

structure Bij (X Y : Type) where
  fwd : X → Y
  bwd : Y → X
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

namespace Bij

def refl (X : Type) : Bij X X := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Bij X Y) : Bij Y X := ⟨e.bwd, e.fwd, e.bwd_fwd, e.fwd_bwd⟩

def trans (e : Bij X Y) (f : Bij Y Z) : Bij X Z where
  fwd x := f.fwd (e.fwd x)
  bwd z := e.bwd (f.bwd z)
  fwd_bwd z := (congrArg f.fwd (e.fwd_bwd (f.bwd z))).trans (f.fwd_bwd z)
  bwd_fwd x := (congrArg e.bwd (f.bwd_fwd (e.fwd x))).trans (e.bwd_fwd x)

theorem injF (e : Bij X Y) {x y : X} (h : e.fwd x = e.fwd y) : x = y :=
  (e.bwd_fwd x).symm.trans ((congrArg e.bwd h).trans (e.bwd_fwd y))

theorem extF {e f : Bij X Y} (h : e.fwd = f.fwd) : e = f := by
  cases e with
  | mk a b t s =>
    cases f with
    | mk c d u v =>
      change a = c at h
      subst c
      have k : b = d := funext fun y =>
        (congrArg b (u y)).symm.trans (s (d y))
      subst d
      rfl

end Bij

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

def trans (k : PresIso P Q) (l : PresIso Q U) : PresIso P U where
  car := k.car.trans l.car
  res := k.res.trans l.res
  delta_transport x y :=
    (congrArg l.res.fwd (k.delta_transport x y)).trans
      (l.delta_transport (k.car.fwd x) (k.car.fwd y))
  zero_transport r := (k.zero_transport r).trans (l.zero_transport (k.res.fwd r))

def symm (k : PresIso P Q) : PresIso Q P where
  car := k.car.symm
  res := k.res.symm
  delta_transport x y := by
    change k.res.bwd (Q.delta x y) = P.delta (k.car.bwd x) (k.car.bwd y)
    have h := congrArg k.res.bwd (k.delta_transport (k.car.bwd x) (k.car.bwd y))
    simpa only [k.res.bwd_fwd, k.car.fwd_bwd] using h.symm
  zero_transport r := by
    change Q.Zero r ↔ P.Zero (k.res.bwd r)
    simpa only [k.res.fwd_bwd] using (k.zero_transport (k.res.bwd r)).symm

theorem extF {k l : PresIso P Q} (a : k.car.fwd = l.car.fwd)
    (b : k.res.fwd = l.res.fwd) : k = l := by
  have ec := Bij.extF a
  have er := Bij.extF b
  cases k with
  | mk c r t z =>
    cases l with
    | mk d s u w =>
      change c = d at ec
      change r = s at er
      subst d
      subst s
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

theorem w2_eq {A B : Pres} {k l : WPath A B}
    (t : WPath2 (A := A) (B := B) k l) : k = l :=
  PresIso.extF (funext t.car_htpy) (funext t.res_htpy)

def eq_w2 {A B : Pres} {k l : WPath A B} (e : k = l) :
    WPath2 (A := A) (B := B) k l := by
  cases e
  exact ⟨fun _ => rfl, fun _ => rfl⟩

def IsPropPath (A B : Pres) : Prop :=
  ∀ k l : WPath A B, Nonempty (WPath2 (A := A) (B := B) k l)

def IsSetPres (A : Pres) : Prop := IsPropPath A A

theorem isSetPres_iff_aut_trivial (A : Pres) :
    IsSetPres A ↔ ∀ k : PresIso A.obs A.obs, k = PresIso.refl A.obs := by
  constructor
  · intro h k
    obtain ⟨t⟩ := h k (PresIso.refl A.obs)
    exact w2_eq (A := A) (B := A) t
  · intro h k l
    exact ⟨eq_w2 (A := A) (B := A) ((h k).trans (h l).symm)⟩

theorem along {A B : Pres} (p : WPath A B) (s : IsSetPres A) : IsSetPres B := by
  apply (isSetPres_iff_aut_trivial B).mpr
  intro l
  have e := (isSetPres_iff_aut_trivial A).mp s ((p.trans l).trans p.symm)
  apply PresIso.extF
  · funext y
    have h := congrArg (fun k : WPath A A => p.car.fwd (k.car.fwd (p.car.bwd y))) e
    change p.car.fwd (p.car.bwd (l.car.fwd (p.car.fwd (p.car.bwd y)))) =
      p.car.fwd (p.car.bwd y) at h
    simpa only [p.car.fwd_bwd] using h
  · funext y
    have h := congrArg (fun k : WPath A A => p.res.fwd (k.res.fwd (p.res.bwd y))) e
    change p.res.fwd (p.res.bwd (l.res.fwd (p.res.fwd (p.res.bwd y)))) =
      p.res.fwd (p.res.bwd y) at h
    simpa only [p.res.fwd_bwd] using h

theorem isSetPres_invariant {A B : Pres} (p : WPath A B) :
    IsSetPres A ↔ IsSetPres B :=
  ⟨along (A := A) (B := B) p, along (A := B) (B := A) p.symm⟩

def one : Pres :=
  ⟨Unit, Unit, ⟨fun _ _ => (), fun _ => True, fun _ => True.intro,
    fun _ _ h => h, fun _ _ _ h _ => h⟩⟩

theorem one_set : IsSetPres one := by
  apply (isSetPres_iff_aut_trivial one).mpr
  intro k
  apply PresIso.extF
  · funext x
    exact Subsingleton.elim (_ : Unit) _
  · funext r
    exact Subsingleton.elim (_ : Unit) _

theorem bool_forms (e : Bij Bool Bool) : e.fwd = id ∨ e.fwd = Bool.not := by
  cases a : e.fwd false with
  | false =>
    cases b : e.fwd true with
    | false =>
      have t : false = true := e.injF (a.trans b.symm)
      cases t
    | true =>
      left
      funext x
      cases x
      · exact a
      · exact b
  | true =>
    cases b : e.fwd true with
    | false =>
      right
      funext x
      cases x
      · exact a
      · exact b
    | true =>
      have t : false = true := e.injF (a.trans b.symm)
      cases t

theorem bool_agree (e f : Bij Bool Bool) (t : Bool) (h : e.fwd t = f.fwd t) :
    e.fwd = f.fwd := by
  rcases bool_forms e with u | u <;> rcases bool_forms f with v | v
  · exact u.trans v.symm
  · rw [u,v] at h
    cases t <;> cases h
  · rw [u,v] at h
    cases t <;> cases h
  · exact u.trans v.symm

theorem bool_car_det {P : DiffObs Bool Bool} {k l : PresIso P P}
    (h : k.car.fwd = l.car.fwd) : k = l := by
  apply PresIso.extF h
  apply bool_agree k.res l.res (P.delta false false)
  exact (k.delta_transport false false).trans
    ((congrArg (fun f : Bool → Bool => P.delta (f false) (f false)) h).trans
      (l.delta_transport false false).symm)

theorem bool_two (P : DiffObs Bool Bool) (n : PresIso P P)
    (hn : n ≠ PresIso.refl P) (k : PresIso P P) :
    k = PresIso.refl P ∨ k = n := by
  rcases bool_forms k.car with a | a
  · exact Or.inl (bool_car_det (l := PresIso.refl P) a)
  · rcases bool_forms n.car with b | b
    · exact False.elim (hn (bool_car_det (l := PresIso.refl P) b))
    · exact Or.inr (bool_car_det (a.trans b.symm))

def xd : Bool → Bool → Bool
  | false, y => y
  | true, false => true
  | true, true => false

def xorObs : DiffObs Bool Bool where
  delta := xd
  Zero r := r = false
  zero_refl x := by cases x <;> rfl
  zero_symm x y := by cases x <;> cases y <;> decide
  zero_trans x y z := by cases x <;> cases y <;> cases z <;> decide

def xorPres : Pres := ⟨Bool, Bool, xorObs⟩
def idPath (A : Pres) : WPath A A := PresIso.refl A.obs

def negIso : WPath xorPres xorPres where
  car := ⟨Bool.not, Bool.not, fun x => by cases x <;> rfl,
    fun x => by cases x <;> rfl⟩
  res := Bij.refl Bool
  delta_transport x y := by cases x <;> cases y <;> rfl
  zero_transport _ := Iff.rfl

theorem neg_ne_id : negIso ≠ idPath xorPres := by
  intro e
  have h := congrArg (fun k : WPath xorPres xorPres => k.car.fwd false) e
  change true = false at h
  cases h

theorem xor_complete (k : WPath xorPres xorPres) :
    k = PresIso.refl xorObs ∨ k = negIso :=
  bool_two xorObs negIso neg_ne_id k

theorem xor_not_set : ¬ IsSetPres xorPres :=
  fun s => neg_ne_id ((isSetPres_iff_aut_trivial xorPres).mp s negIso)

abbrev Four := Bool × Bool
def swapAt (a b x : Four) := if x = a then b else if x = b then a else x

theorem swap_twice (a b : Four) (ab : a ≠ b) (x : Four) :
    swapAt a b (swapAt a b x) = x := by
  have ba : b ≠ a := fun e => ab e.symm
  by_cases u : x = a
  · subst x
    simp [swapAt,ba]
  · by_cases v : x = b
    · subst x
      simp [swapAt,ba]
    · simp [swapAt,u,v]

theorem no_swap (P : DiffObs Unit Four) (s : IsSetPres ⟨Unit,Four,P⟩)
    (a b : Four) (ab : a ≠ b) (da : P.delta () () ≠ a) (db : P.delta () () ≠ b)
    (hz : P.Zero a ↔ P.Zero b) : False := by
  let k : PresIso P P := {
    car := Bij.refl Unit
    res := ⟨swapAt a b, swapAt a b, swap_twice a b ab, swap_twice a b ab⟩
    delta_transport := by
      intro x y
      cases x
      cases y
      change swapAt a b (P.delta () ()) = P.delta () ()
      simp [swapAt,da,db]
    zero_transport := by
      intro x
      change P.Zero x ↔ P.Zero (swapAt a b x)
      by_cases u : x = a
      · subst x
        simpa [swapAt] using hz
      · by_cases v : x = b
        · subst x
          simpa [swapAt,u] using hz.symm
        · simp [swapAt,u,v]
  }
  have e := (isSetPres_iff_aut_trivial ⟨Unit,Four,P⟩).mp s k
  have f := congrArg (fun w : PresIso P P => w.res.fwd a) e
  change swapAt a b a = a at f
  exact ab (by simpa [swapAt] using f.symm)

theorem no_three {p q r : Prop} (a : ¬ (p ↔ q))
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

theorem unitFour_not_set (P : DiffObs Unit Four) : ¬ IsSetPres ⟨Unit,Four,P⟩ := by
  intro s
  have aux (d : Four) : ∃ a b c : Four,
      d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨i,j⟩ := d
    refine ⟨(!i,j),(i,!j),(!i,!j),?_⟩
    cases i <;> cases j <;> decide
  obtain ⟨a,b,c,da,db,dc,ab,ac,bc⟩ := aux (P.delta () ())
  exact no_three (no_swap P s a b ab da db) (no_swap P s a c ac da dc)
                 (no_swap P s b c bc db dc)

def offImageObs : DiffObs Unit Four :=
  ⟨fun _ _ => (false,false), fun r => r = (false,false), fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem offImage_not_set : ¬ IsSetPres ⟨Unit,Bool × Bool,offImageObs⟩ :=
  unitFour_not_set offImageObs

def wBij (A B : Pres) : Bij (WPath A B) (PresIso A.obs B.obs) :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem wBij_id (A : Pres) : (wBij A A).fwd (idPath A) = PresIso.refl A.obs := rfl

theorem wBij_trans {A B C : Pres} (k : WPath A B) (l : WPath B C) :
    (wBij A C).fwd (k.trans l) = ((wBij A B).fwd k).trans ((wBij B C).fwd l) := rfl

theorem wBij_symm {A B : Pres} (k : WPath A B) :
    (wBij B A).fwd k.symm = ((wBij A B).fwd k).symm := rfl

def bundledOfEq {A B : Pres} (h : A = B) : WPath A B := by
  cases h
  exact PresIso.refl A.obs

def HostEqUnivalentAt (A B : Pres) : Prop :=
  ∀ k : WPath A B, ∃ h : A = B, bundledOfEq h = k

def HostEqUnivalenceOnClass (C : Pres → Prop) : Prop :=
  ∀ A B, C A → C B → HostEqUnivalentAt A B

theorem bundled_rfl (A : Pres) :
    bundledOfEq (rfl : A = A) = PresIso.refl A.obs := rfl

theorem bundled_injective {A B : Pres} {p q : A = B}
    (_ : bundledOfEq p = bundledOfEq q) : p = q := rfl

theorem bundled_self {A : Pres} (p : A = A) :
    bundledOfEq p = PresIso.refl A.obs := by
  have e : p = (rfl : A = A) := rfl
  exact (congrArg (fun h : A = A => bundledOfEq h) e).trans (bundled_rfl A)

theorem host_self_iff (A : Pres) : HostEqUnivalentAt A A ↔ IsSetPres A := by
  constructor
  · intro h
    apply (isSetPres_iff_aut_trivial A).mpr
    intro k
    obtain ⟨p,e⟩ := h k
    exact e.symm.trans (bundled_self p)
  · intro s k
    exact ⟨rfl,(bundled_rfl A).trans (((isSetPres_iff_aut_trivial A).mp s k).symm)⟩

theorem xor_not_host : ¬ HostEqUnivalentAt xorPres xorPres :=
  fun h => xor_not_set ((host_self_iff xorPres).mp h)

theorem class_self_iff (C : Pres → Prop) :
    (∀ A, C A → HostEqUnivalentAt A A) ↔ (∀ A, C A → IsSetPres A) :=
  ⟨fun h A c => (host_self_iff A).mp (h A c),
   fun h A c => (host_self_iff A).mpr (h A c)⟩

theorem class_rigid {C : Pres → Prop} (h : HostEqUnivalenceOnClass C) :
    ∀ A, C A → IsSetPres A :=
  (class_self_iff C).mp fun A c => h A A c c

end I3

#check I3.Bij.extF
#print axioms I3.Bij.extF
#check I3.PresIso.extF
#print axioms I3.PresIso.extF
#check I3.WPath
#print axioms I3.WPath
#check I3.WPath2
#print axioms I3.WPath2
#check I3.IsPropPath
#print axioms I3.IsPropPath
#check I3.IsSetPres
#print axioms I3.IsSetPres
#check I3.w2_eq
#print axioms I3.w2_eq
#check I3.eq_w2
#print axioms I3.eq_w2
#check I3.isSetPres_iff_aut_trivial
#print axioms I3.isSetPres_iff_aut_trivial
#check I3.along
#print axioms I3.along
#check I3.isSetPres_invariant
#print axioms I3.isSetPres_invariant
#check I3.one_set
#print axioms I3.one_set
#check I3.bool_car_det
#print axioms I3.bool_car_det
#check I3.bool_two
#print axioms I3.bool_two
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
#check I3.bundledOfEq
#print axioms I3.bundledOfEq
#check I3.HostEqUnivalentAt
#print axioms I3.HostEqUnivalentAt
#check I3.HostEqUnivalenceOnClass
#print axioms I3.HostEqUnivalenceOnClass
#check I3.bundled_rfl
#print axioms I3.bundled_rfl
#check I3.bundled_injective
#print axioms I3.bundled_injective
#check I3.bundled_self
#print axioms I3.bundled_self
#check I3.host_self_iff
#print axioms I3.host_self_iff
#check I3.xor_not_host
#print axioms I3.xor_not_host
#check I3.class_self_iff
#print axioms I3.class_self_iff
#check I3.class_rigid
#print axioms I3.class_rigid
