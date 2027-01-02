namespace DER14302

structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ x y, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ x y z, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

structure Bij (A B : Type) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ b, fwd (bwd b) = b
  bwd_fwd : ∀ a, bwd (fwd a) = a

namespace Bij

def refl (A : Type) : Bij A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm {A B : Type} (e : Bij A B) : Bij B A :=
  ⟨e.bwd, e.fwd, e.bwd_fwd, e.fwd_bwd⟩

def trans {A B C : Type} (e : Bij A B) (f : Bij B C) : Bij A C where
  fwd x := f.fwd (e.fwd x)
  bwd z := e.bwd (f.bwd z)
  fwd_bwd z := (congrArg f.fwd (e.fwd_bwd (f.bwd z))).trans (f.fwd_bwd z)
  bwd_fwd x := (congrArg e.bwd (f.bwd_fwd (e.fwd x))).trans (e.bwd_fwd x)

theorem fwd_inj {A B : Type} (e : Bij A B) {x y : A}
    (h : e.fwd x = e.fwd y) : x = y :=
  (e.bwd_fwd x).symm.trans ((congrArg e.bwd h).trans (e.bwd_fwd y))

theorem ext {A B : Type} {e f : Bij A B} (h : e.fwd = f.fwd) : e = f := by
  cases e with
  | mk ef eb er el =>
    cases f with
    | mk ff fb fr fl =>
      change ef = ff at h
      subst ff
      have k : eb = fb := funext (fun y =>
        (congrArg eb (fr y)).symm.trans (el (fb y)))
      subst fb
      rfl

end Bij

structure PresIso {X R Y S : Type} (P : DiffObs X R) (Q : DiffObs Y S) where
  car : Bij X Y
  res : Bij R S
  delta_transport : ∀ x y, res.fwd (P.delta x y) = Q.delta (car.fwd x) (car.fwd y)
  zero_transport : ∀ r, P.Zero r ↔ Q.Zero (res.fwd r)

namespace PresIso

def refl {X R : Type} (P : DiffObs X R) : PresIso P P where
  car := Bij.refl X
  res := Bij.refl R
  delta_transport := fun _ _ => rfl
  zero_transport := fun _ => Iff.rfl

def trans {X R Y S Z T : Type}
    {P : DiffObs X R} {Q : DiffObs Y S} {U : DiffObs Z T}
    (K : PresIso P Q) (L : PresIso Q U) : PresIso P U where
  car := K.car.trans L.car
  res := K.res.trans L.res
  delta_transport x y :=
    (congrArg L.res.fwd (K.delta_transport x y)).trans
      (L.delta_transport (K.car.fwd x) (K.car.fwd y))
  zero_transport r := (K.zero_transport r).trans (L.zero_transport (K.res.fwd r))

def symm {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : PresIso Q P where
  car := K.car.symm
  res := K.res.symm
  delta_transport := by
    intro x y
    change K.res.bwd (Q.delta x y) = P.delta (K.car.bwd x) (K.car.bwd y)
    calc
      K.res.bwd (Q.delta x y) =
          K.res.bwd (Q.delta (K.car.fwd (K.car.bwd x))
                             (K.car.fwd (K.car.bwd y))) := by
        simp only [K.car.fwd_bwd]
      _ = K.res.bwd (K.res.fwd (P.delta (K.car.bwd x) (K.car.bwd y))) :=
        congrArg K.res.bwd (K.delta_transport (K.car.bwd x) (K.car.bwd y)).symm
      _ = P.delta (K.car.bwd x) (K.car.bwd y) := K.res.bwd_fwd _
  zero_transport := by
    intro r
    change Q.Zero r ↔ P.Zero (K.res.bwd r)
    simpa only [K.res.fwd_bwd] using (K.zero_transport (K.res.bwd r)).symm

theorem ext {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    {K L : PresIso P Q} (hc : K.car.fwd = L.car.fwd)
    (hr : K.res.fwd = L.res.fwd) : K = L := by
  have ec : K.car = L.car := Bij.ext hc
  have er : K.res = L.res := Bij.ext hr
  cases K with
  | mk kc kr kd kz =>
    cases L with
    | mk lc lr ld lz =>
      change kc = lc at ec
      change kr = lr at er
      subst lc
      subst lr
      rfl

theorem trans_assoc {X R Y S Z T V W : Type}
    {P : DiffObs X R} {Q : DiffObs Y S} {U : DiffObs Z T} {V' : DiffObs V W}
    (K : PresIso P Q) (L : PresIso Q U) (M : PresIso U V') :
    (K.trans L).trans M = K.trans (L.trans M) :=
  PresIso.ext rfl rfl

theorem refl_trans {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : (refl P).trans K = K :=
  PresIso.ext rfl rfl

theorem trans_refl {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.trans (refl Q) = K :=
  PresIso.ext rfl rfl

theorem trans_symm {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.trans K.symm = refl P :=
  PresIso.ext (funext K.car.bwd_fwd) (funext K.res.bwd_fwd)

theorem symm_trans {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.symm.trans K = refl Q :=
  PresIso.ext (funext K.car.fwd_bwd) (funext K.res.fwd_bwd)

theorem symm_symm {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.symm.symm = K :=
  PresIso.ext rfl rfl

end PresIso

structure Pres where
  X : Type
  R : Type
  obs : DiffObs X R

abbrev WPath (A B : Pres) := PresIso A.obs B.obs

structure WPath2 {A B : Pres} (K L : WPath A B) where
  car_htpy : ∀ x, K.car.fwd x = L.car.fwd x
  res_htpy : ∀ r, K.res.fwd r = L.res.fwd r

theorem wpath2_to_eq {A B : Pres} {K L : WPath A B}
    (h : WPath2 (A := A) (B := B) K L) : K = L :=
  PresIso.ext (funext h.car_htpy) (funext h.res_htpy)

def eq_to_wpath2 {A B : Pres} {K L : WPath A B} (h : K = L) :
    WPath2 (A := A) (B := B) K L := by
  cases h
  exact ⟨fun _ => rfl, fun _ => rfl⟩

def IsPropPath (A B : Pres) : Prop :=
  ∀ K L : WPath A B, Nonempty (WPath2 (A := A) (B := B) K L)

def IsSetPres (A : Pres) : Prop := IsPropPath A A

theorem isSetPres_iff_aut_trivial (A : Pres) :
    IsSetPres A ↔ (∀ K : PresIso A.obs A.obs, K = PresIso.refl A.obs) := by
  constructor
  · intro h K
    have h' : IsPropPath A A := h
    obtain ⟨t⟩ := h' K (PresIso.refl A.obs)
    exact wpath2_to_eq (A := A) (B := A) t
  · intro h
    change IsPropPath A A
    intro K L
    exact ⟨eq_to_wpath2 (A := A) (B := A) ((h K).trans (h L).symm)⟩

theorem isSetPres_transport {A B : Pres} (p : WPath A B) (hA : IsSetPres A) :
    IsSetPres B := by
  apply (isSetPres_iff_aut_trivial B).mpr
  intro L
  have h := (isSetPres_iff_aut_trivial A).mp hA ((p.trans L).trans p.symm)
  apply PresIso.ext
  · funext y
    have t := congrArg (fun K : WPath A A => p.car.fwd (K.car.fwd (p.car.bwd y))) h
    change p.car.fwd (p.car.bwd (L.car.fwd (p.car.fwd (p.car.bwd y)))) =
      p.car.fwd (p.car.bwd y) at t
    simpa only [p.car.fwd_bwd] using t
  · funext r
    have t := congrArg (fun K : WPath A A => p.res.fwd (K.res.fwd (p.res.bwd r))) h
    change p.res.fwd (p.res.bwd (L.res.fwd (p.res.fwd (p.res.bwd r)))) =
      p.res.fwd (p.res.bwd r) at t
    simpa only [p.res.fwd_bwd] using t

theorem isSetPres_invariant {A B : Pres} (p : WPath A B) :
    IsSetPres A ↔ IsSetPres B :=
  ⟨isSetPres_transport (A := A) (B := B) p,
   isSetPres_transport (A := B) (B := A) p.symm⟩

theorem not_isSetPres_of_ne_refl {A : Pres} (K : WPath A A)
    (h : K ≠ PresIso.refl A.obs) : ¬ IsSetPres A :=
  fun s => h ((isSetPres_iff_aut_trivial A).mp s K)

def unitObs : DiffObs Unit Unit where
  delta := fun _ _ => ()
  Zero := fun _ => True
  zero_refl := fun _ => True.intro
  zero_symm := fun _ _ h => h
  zero_trans := fun _ _ _ h _ => h

def unitPres : Pres := ⟨Unit, Unit, unitObs⟩

theorem unit_isSetPres : IsSetPres unitPres := by
  apply (isSetPres_iff_aut_trivial unitPres).mpr
  intro K
  apply PresIso.ext
  · funext x
    exact Subsingleton.elim _ _
  · funext r
    exact Subsingleton.elim _ _

def bxor : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

def xorObs : DiffObs Bool Bool where
  delta := bxor
  Zero r := r = false
  zero_refl := by
    intro x
    cases x <;> rfl
  zero_symm := by
    intro x y
    cases x <;> cases y <;> simp [bxor]
  zero_trans := by
    intro x y z h k
    cases x <;> cases y <;> cases z <;> simp_all [bxor]

def xorPres : Pres := ⟨Bool, Bool, xorObs⟩

def negBij : Bij Bool Bool :=
  ⟨Bool.not, Bool.not, by intro x; cases x <;> rfl, by intro x; cases x <;> rfl⟩

def idPath : WPath xorPres xorPres := PresIso.refl xorObs

def negIso : WPath xorPres xorPres where
  car := negBij
  res := Bij.refl Bool
  delta_transport := by
    intro x y
    cases x <;> cases y <;> rfl
  zero_transport := fun _ => Iff.rfl

theorem negIso_ne_idPath : negIso ≠ idPath := by
  intro h
  have t := congrArg (fun K : WPath xorPres xorPres => K.car.fwd false) h
  change true = false at t
  cases t

theorem bool_fwd_cases (e : Bij Bool Bool) : e.fwd = id ∨ e.fwd = Bool.not := by
  cases h0 : e.fwd false with
  | false =>
    cases h1 : e.fwd true with
    | false =>
      have h : false = true := e.fwd_inj (h0.trans h1.symm)
      cases h
    | true =>
      left
      funext x
      cases x
      · exact h0
      · exact h1
  | true =>
    cases h1 : e.fwd true with
    | false =>
      right
      funext x
      cases x
      · exact h0
      · exact h1
    | true =>
      have h : false = true := e.fwd_inj (h0.trans h1.symm)
      cases h

theorem xor_paths (K : WPath xorPres xorPres) :
    K = PresIso.refl xorObs ∨ K = negIso := by
  have h0 : K.res.fwd false = false := (K.zero_transport false).mp rfl
  have hr : K.res.fwd = id := by
    rcases bool_fwd_cases K.res with h | h
    · exact h
    · have t := congrFun h false
      change K.res.fwd false = true at t
      have a : false = true := h0.symm.trans t
      cases a
  rcases bool_fwd_cases K.car with h | h
  · exact Or.inl (PresIso.ext h hr)
  · exact Or.inr (PresIso.ext h hr)

theorem xor_not_isSetPres : ¬ IsSetPres xorPres :=
  not_isSetPres_of_ne_refl (A := xorPres) negIso negIso_ne_idPath

def offImageObs : DiffObs Unit (Bool × Bool) where
  delta := fun _ _ => (false, false)
  Zero r := r = (false, false)
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h
  zero_trans := fun _ _ _ h _ => h

def offImagePres : Pres := ⟨Unit, Bool × Bool, offImageObs⟩

def swapReadout (r : Bool × Bool) : Bool × Bool := (r.2, r.1)

theorem swapReadout_invol (r : Bool × Bool) : swapReadout (swapReadout r) = r := by
  cases r
  rfl

def offImageSwap : WPath offImagePres offImagePres where
  car := Bij.refl Unit
  res := ⟨swapReadout, swapReadout, swapReadout_invol, swapReadout_invol⟩
  delta_transport := fun _ _ => rfl
  zero_transport := by
    intro r
    change (r = (false, false)) ↔ (swapReadout r = (false, false))
    constructor
    · intro h
      cases h
      rfl
    · intro h
      exact (swapReadout_invol r).symm.trans (congrArg swapReadout h)

theorem offImageSwap_ne_refl : offImageSwap ≠ PresIso.refl offImageObs := by
  intro h
  have t := congrArg
    (fun K : WPath offImagePres offImagePres => (K.res.fwd (false, true)).1) h
  change true = false at t
  cases t

theorem offImage_not_isSetPres : ¬ IsSetPres offImagePres :=
  not_isSetPres_of_ne_refl (A := offImagePres) offImageSwap offImageSwap_ne_refl

namespace WPath

def refl (A : Pres) : WPath A A := PresIso.refl A.obs

def trans {A B C : Pres} (K : WPath A B) (L : WPath B C) : WPath A C :=
  PresIso.trans K L

def symm {A B : Pres} (K : WPath A B) : WPath B A := PresIso.symm K

end WPath

def witnessedBij (A B : Pres) : Bij (WPath A B) (PresIso A.obs B.obs) :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem witnessedBij_refl (A : Pres) :
    (witnessedBij A A).fwd (WPath.refl A) = PresIso.refl A.obs := rfl

theorem witnessedBij_trans {A B C : Pres} (K : WPath A B) (L : WPath B C) :
    (witnessedBij A C).fwd (WPath.trans (A := A) (B := B) (C := C) K L) =
      PresIso.trans ((witnessedBij A B).fwd K) ((witnessedBij B C).fwd L) := rfl

theorem witnessedBij_symm {A B : Pres} (K : WPath A B) :
    (witnessedBij B A).fwd (WPath.symm (A := A) (B := B) K) =
      PresIso.symm ((witnessedBij A B).fwd K) := rfl

def bundledOfEq {A B : Pres} (h : A = B) : WPath A B := by
  cases h
  exact PresIso.refl A.obs

def HostEqUnivalentAt (A B : Pres) : Prop :=
  ∀ K : WPath A B, ∃ h : A = B, bundledOfEq h = K

def HostEqUnivalenceOnClass (C : Pres → Prop) : Prop :=
  ∀ A B, C A → C B → HostEqUnivalentAt A B

theorem bundledOfEq_rfl (A : Pres) :
    bundledOfEq (rfl : A = A) = PresIso.refl A.obs := rfl

theorem bundledOfEq_injective {A B : Pres} {h1 h2 : A = B}
    (_ : bundledOfEq h1 = bundledOfEq h2) : h1 = h2 :=
  Subsingleton.elim _ _

theorem bundledOfEq_self {A : Pres} (h : A = A) :
    bundledOfEq h = PresIso.refl A.obs := by
  have t : h = rfl := Subsingleton.elim _ _
  exact (congrArg (fun a : A = A => bundledOfEq a) t).trans (bundledOfEq_rfl A)

theorem hostEqUnivalentAt_self_iff (A : Pres) :
    HostEqUnivalentAt A A ↔ IsSetPres A := by
  constructor
  · intro h
    apply (isSetPres_iff_aut_trivial A).mpr
    intro K
    obtain ⟨e, he⟩ := h K
    exact he.symm.trans (bundledOfEq_self e)
  · intro s K
    exact ⟨rfl, (bundledOfEq_rfl A).trans
      (((isSetPres_iff_aut_trivial A).mp s K).symm)⟩

theorem xor_not_hostEqUnivalentAt : ¬ HostEqUnivalentAt xorPres xorPres :=
  fun h => xor_not_isSetPres ((hostEqUnivalentAt_self_iff xorPres).mp h)

theorem class_diagonal_iff (C : Pres → Prop) :
    (∀ A, C A → HostEqUnivalentAt A A) ↔ (∀ A, C A → IsSetPres A) :=
  ⟨fun h A ha => (hostEqUnivalentAt_self_iff A).mp (h A ha),
   fun h A ha => (hostEqUnivalentAt_self_iff A).mpr (h A ha)⟩

theorem class_hostEq_forces_rigid (C : Pres → Prop)
    (h : HostEqUnivalenceOnClass C) : ∀ A, C A → IsSetPres A :=
  (class_diagonal_iff C).mp (fun A ha => h A A ha ha)

end DER14302

#check DER14302.DiffObs
#print axioms DER14302.DiffObs
#check DER14302.Bij
#print axioms DER14302.Bij
#check DER14302.Bij.refl
#print axioms DER14302.Bij.refl
#check DER14302.Bij.symm
#print axioms DER14302.Bij.symm
#check DER14302.Bij.trans
#print axioms DER14302.Bij.trans
#check DER14302.Bij.fwd_inj
#print axioms DER14302.Bij.fwd_inj
#check DER14302.Bij.ext
#print axioms DER14302.Bij.ext
#check DER14302.PresIso
#print axioms DER14302.PresIso
#check DER14302.PresIso.refl
#print axioms DER14302.PresIso.refl
#check DER14302.PresIso.trans
#print axioms DER14302.PresIso.trans
#check DER14302.PresIso.symm
#print axioms DER14302.PresIso.symm
#check DER14302.PresIso.ext
#print axioms DER14302.PresIso.ext
#check DER14302.PresIso.trans_assoc
#print axioms DER14302.PresIso.trans_assoc
#check DER14302.PresIso.refl_trans
#print axioms DER14302.PresIso.refl_trans
#check DER14302.PresIso.trans_refl
#print axioms DER14302.PresIso.trans_refl
#check DER14302.PresIso.trans_symm
#print axioms DER14302.PresIso.trans_symm
#check DER14302.PresIso.symm_trans
#print axioms DER14302.PresIso.symm_trans
#check DER14302.PresIso.symm_symm
#print axioms DER14302.PresIso.symm_symm
#check DER14302.Pres
#print axioms DER14302.Pres
#check DER14302.WPath
#print axioms DER14302.WPath
#check DER14302.WPath2
#print axioms DER14302.WPath2
#check DER14302.wpath2_to_eq
#print axioms DER14302.wpath2_to_eq
#check DER14302.eq_to_wpath2
#print axioms DER14302.eq_to_wpath2
#check DER14302.IsPropPath
#print axioms DER14302.IsPropPath
#check DER14302.IsSetPres
#print axioms DER14302.IsSetPres
#check DER14302.isSetPres_iff_aut_trivial
#print axioms DER14302.isSetPres_iff_aut_trivial
#check DER14302.isSetPres_transport
#print axioms DER14302.isSetPres_transport
#check DER14302.isSetPres_invariant
#print axioms DER14302.isSetPres_invariant
#check DER14302.not_isSetPres_of_ne_refl
#print axioms DER14302.not_isSetPres_of_ne_refl
#check DER14302.unitObs
#print axioms DER14302.unitObs
#check DER14302.unitPres
#print axioms DER14302.unitPres
#check DER14302.unit_isSetPres
#print axioms DER14302.unit_isSetPres
#check DER14302.bxor
#print axioms DER14302.bxor
#check DER14302.xorObs
#print axioms DER14302.xorObs
#check DER14302.xorPres
#print axioms DER14302.xorPres
#check DER14302.negBij
#print axioms DER14302.negBij
#check DER14302.idPath
#print axioms DER14302.idPath
#check DER14302.negIso
#print axioms DER14302.negIso
#check DER14302.negIso_ne_idPath
#print axioms DER14302.negIso_ne_idPath
#check DER14302.bool_fwd_cases
#print axioms DER14302.bool_fwd_cases
#check DER14302.xor_paths
#print axioms DER14302.xor_paths
#check DER14302.xor_not_isSetPres
#print axioms DER14302.xor_not_isSetPres
#check DER14302.offImageObs
#print axioms DER14302.offImageObs
#check DER14302.offImagePres
#print axioms DER14302.offImagePres
#check DER14302.swapReadout
#print axioms DER14302.swapReadout
#check DER14302.swapReadout_invol
#print axioms DER14302.swapReadout_invol
#check DER14302.offImageSwap
#print axioms DER14302.offImageSwap
#check DER14302.offImageSwap_ne_refl
#print axioms DER14302.offImageSwap_ne_refl
#check DER14302.offImage_not_isSetPres
#print axioms DER14302.offImage_not_isSetPres
#check DER14302.WPath.refl
#print axioms DER14302.WPath.refl
#check DER14302.WPath.trans
#print axioms DER14302.WPath.trans
#check DER14302.WPath.symm
#print axioms DER14302.WPath.symm
#check DER14302.witnessedBij
#print axioms DER14302.witnessedBij
#check DER14302.witnessedBij_refl
#print axioms DER14302.witnessedBij_refl
#check DER14302.witnessedBij_trans
#print axioms DER14302.witnessedBij_trans
#check DER14302.witnessedBij_symm
#print axioms DER14302.witnessedBij_symm
#check DER14302.bundledOfEq
#print axioms DER14302.bundledOfEq
#check DER14302.HostEqUnivalentAt
#print axioms DER14302.HostEqUnivalentAt
#check DER14302.HostEqUnivalenceOnClass
#print axioms DER14302.HostEqUnivalenceOnClass
#check DER14302.bundledOfEq_rfl
#print axioms DER14302.bundledOfEq_rfl
#check DER14302.bundledOfEq_injective
#print axioms DER14302.bundledOfEq_injective
#check DER14302.bundledOfEq_self
#print axioms DER14302.bundledOfEq_self
#check DER14302.hostEqUnivalentAt_self_iff
#print axioms DER14302.hostEqUnivalentAt_self_iff
#check DER14302.xor_not_hostEqUnivalentAt
#print axioms DER14302.xor_not_hostEqUnivalentAt
#check DER14302.class_diagonal_iff
#print axioms DER14302.class_diagonal_iff
#check DER14302.class_hostEq_forces_rigid
#print axioms DER14302.class_hostEq_forces_rigid
