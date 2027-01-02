namespace DER14701

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Bij (X : Type) where
  f : X → X
  i : X → X
  li : ∀ x, i (f x) = x
  ri : ∀ x, f (i x) = x

namespace Bij

def one {X : Type} : Bij X := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm {X : Type} (A : Bij X) : Bij X := ⟨A.i, A.f, A.ri, A.li⟩

def trans {X : Type} (A B : Bij X) : Bij X where
  f := fun x => B.f (A.f x)
  i := fun x => A.i (B.i x)
  li := by
    intro x
    change A.i (B.i (B.f (A.f x))) = x
    rw [B.li, A.li]
  ri := by
    intro x
    change B.f (A.f (A.i (B.i x))) = x
    rw [A.ri, B.ri]

end Bij

variable {X : Type}

private theorem eqB {A B : Bij X} (hf : A.f = B.f) (hi : A.i = B.i) :
    A = B := by
  cases A
  cases B
  cases hf
  cases hi
  rfl

@[simp] private theorem idL (A : Bij X) : Bij.one.trans A = A := rfl
@[simp] private theorem idR (A : Bij X) : A.trans Bij.one = A := rfl
@[simp] private theorem invId : (Bij.one : Bij X).symm = Bij.one := rfl
@[simp] private theorem invInv (A : Bij X) : A.symm.symm = A := rfl
private theorem assocB (A B C : Bij X) :
    (A.trans B).trans C = A.trans (B.trans C) := rfl

@[simp] private theorem cancelF (A : Bij X) : A.trans A.symm = Bij.one :=
  eqB (funext A.li) (funext A.li)

@[simp] private theorem cancelB (A : Bij X) : A.symm.trans A = Bij.one :=
  eqB (funext A.ri) (funext A.ri)

@[simp] private theorem cutF (A B : Bij X) :
    A.trans (A.symm.trans B) = B := by
  rw [← assocB, cancelF, idL]

structure Graph (n m : Nat) where
  src : Fin m → Fin n
  tgt : Fin m → Fin n

inductive Dir {n m : Nat} (G : Graph n m) : Fin n → Fin n → Type where
  | pos (e : Fin m) : Dir G (G.src e) (G.tgt e)
  | neg (e : Fin m) : Dir G (G.tgt e) (G.src e)

inductive Walk {n m : Nat} (G : Graph n m) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk G u u
  | cons {u v w : Fin n} (d : Dir G u v) (t : Walk G v w) : Walk G u w

structure FrameGraph {n m : Nat} (G : Graph n m) (X : Type) where
  stepBij : Fin m → Bij X

abbrev FrameGauge (n : Nat) (X : Type) := Fin n → Bij X

variable {n m : Nat} {G : Graph n m} {u v w : Fin n}

def flipD (d : Dir G u v) : Dir G v u :=
  match d with
  | .pos e => .neg e
  | .neg e => .pos e

def appendW (p : Walk G u v) (q : Walk G v w) : Walk G u w :=
  match p with
  | .nil _ => q
  | .cons d t => .cons d (appendW t q)

def reverseW (p : Walk G u v) : Walk G v u :=
  match p with
  | .nil a => .nil a
  | .cons d t => appendW (reverseW t) (.cons (flipD d) (.nil _))

def dirBij (F : FrameGraph G X) (d : Dir G u v) : Bij X :=
  match d with
  | .pos e => F.stepBij e
  | .neg e => (F.stepBij e).symm

def walkBij (F : FrameGraph G X) (p : Walk G u v) : Bij X :=
  match p with
  | .nil _ => .one
  | .cons d t => (dirBij F d).trans (walkBij F t)

def gaugeTransform (F : FrameGraph G X) (g : FrameGauge n X) : FrameGraph G X :=
  ⟨fun e => (g (G.src e)).symm.trans ((F.stepBij e).trans (g (G.tgt e)))⟩

private theorem flipBij (F : FrameGraph G X) (d : Dir G u v) :
    dirBij F (flipD d) = (dirBij F d).symm := by cases d <;> rfl

private theorem gaugeDir (F : FrameGraph G X) (g : FrameGauge n X) (d : Dir G u v) :
    dirBij (gaugeTransform F g) d =
      (g u).symm.trans ((dirBij F d).trans (g v)) := by cases d <;> rfl

theorem walkBij_append (F : FrameGraph G X) (p : Walk G u v) (q : Walk G v w) :
    walkBij F (appendW p q) = (walkBij F p).trans (walkBij F q) := by
  induction p with
  | nil _ => simp [appendW, walkBij]
  | cons d t ih => simp [appendW, walkBij, ih, assocB]

theorem walkBij_reverse (F : FrameGraph G X) (p : Walk G u v) :
    walkBij F (reverseW p) = (walkBij F p).symm := by
  induction p with
  | nil _ => rfl
  | cons d t ih => simp [reverseW, walkBij_append, walkBij, flipBij, ih]

theorem walkBij_gauge_covariant (F : FrameGraph G X) (g : FrameGauge n X)
    (p : Walk G u v) :
    walkBij (gaugeTransform F g) p =
      (g u).symm.trans ((walkBij F p).trans (g v)) := by
  induction p with
  | nil _ => simp [walkBij]
  | cons d t ih => simp [walkBij, ih, gaugeDir, assocB]

private theorem walkOne (F : FrameGraph G X) (h : ∀ e, F.stepBij e = Bij.one)
    (p : Walk G u v) : walkBij F p = Bij.one := by
  induction p with
  | nil _ => rfl
  | cons d t ih => cases d <;> simp [walkBij, dirBij, h, ih]

private theorem pickRoutes : {k : Nat} → {T : Fin k → Type} →
    (∀ j, Nonempty (T j)) → Nonempty ((j : Fin k) → T j)
  | 0, _, _ => ⟨fun j => Fin.elim0 j⟩
  | k+1, T, h => by
    obtain ⟨a⟩ := h 0
    obtain ⟨b⟩ := pickRoutes (k := k) (T := fun j => T j.succ) (fun j => h j.succ)
    exact ⟨Fin.cases a b⟩

theorem flat_iff_closed_loops_id (F : FrameGraph G X) (r : Fin n)
    (reaches : ∀ j, Nonempty (Walk G r j)) :
    (∃ g : FrameGauge n X, ∀ e, (gaugeTransform F g).stepBij e = Bij.one) ↔
    (∀ p : Walk G r r, walkBij F p = Bij.one) := by
  constructor
  · rintro ⟨g, hg⟩ p
    have h := walkOne (gaugeTransform F g) hg p
    rw [walkBij_gauge_covariant] at h
    have t := congrArg (fun b : Bij X => (g r).trans (b.trans (g r).symm)) h
    simpa only [assocB, cancelF, idL, idR, cutF] using t
  · intro h
    obtain ⟨P⟩ := pickRoutes reaches
    refine ⟨fun j => (walkBij F (P j)).symm, ?_⟩
    intro e
    have t := h (appendW (P (G.src e))
                    (.cons (.pos e) (reverseW (P (G.tgt e)))))
    simpa only [walkBij_append, walkBij, dirBij, walkBij_reverse,
                gaugeTransform, invInv] using t

def commutatorBij (K L : Bij X) : Bij X :=
  K.trans (L.trans (K.symm.trans L.symm))

theorem abelianShadow_vanishes_on_commutator (h : Bij X → Int)
    (law : ∀ A B, h (A.trans B) = h A + h B) (K L : Bij X) :
    h (commutatorBij K L) = 0 := by
  have h0 : h Bij.one = 0 := by
    have t := law Bij.one Bij.one
    rw [idL] at t
    omega
  have hi (A : Bij X) : h A.symm = -(h A) := by
    have t := law A A.symm
    rw [cancelF, h0] at t
    omega
  simp only [commutatorBij, law, hi] <;> omega

def xor2 (a b : Bool) : Bool := if a then !b else b

theorem abelianShadowMod2_vanishes_on_commutator (h : Bij X → Bool)
    (law : ∀ A B, h (A.trans B) = xor2 (h A) (h B)) (K L : Bij X) :
    h (commutatorBij K L) = false := by
  have z : ∀ a : Bool, a = xor2 a a → a = false := by decide
  have i : ∀ a b : Bool, false = xor2 a b → b = a := by decide
  have c : ∀ a b : Bool, xor2 a (xor2 b (xor2 a b)) = false := by decide
  have h0 : h Bij.one = false := by
    have t := law Bij.one Bij.one
    rw [idL] at t
    exact z _ t
  have hi (A : Bij X) : h A.symm = h A := by
    have t := law A A.symm
    rw [cancelF, h0] at t
    exact i _ _ t
  simp only [commutatorBij, law, hi, c]

def rose : Graph 1 2 := ⟨fun _ => 0, fun _ => 0⟩
def word : Walk rose 0 0 :=
  .cons (.pos 0) (.cons (.pos 1) (.cons (.neg 0) (.cons (.neg 1) (.nil 0))))

def mark (j : Fin m) (d : Dir G u v) : Int :=
  match d with
  | .pos e => if j = e then 1 else 0
  | .neg e => if j = e then -1 else 0

def tally (j : Fin m) (p : Walk G u v) : Int :=
  match p with
  | .nil _ => 0
  | .cons d t => mark j d + tally j t

theorem commutator_plaquette_zero_tally :
    (fun j => tally j word) = (fun _ => 0) := by
  have h : ∀ j : Fin 2, tally j word = 0 := by decide
  exact funext h

theorem commutator_plaquette_class_map {Q : Type} (cl : (Fin 2 → Int) → Q)
    (zeroClass : Q) (hz : cl (fun _ => 0) = zeroClass) :
    cl (fun j => tally j word) = zeroClass :=
  (congrArg cl commutator_plaquette_zero_tally).trans hz

def swap01 (x : Fin 5) : Fin 5 := if x = 0 then 1 else if x = 1 then 0 else x
def witness (x : Fin 5) : Fin 5 := if x = 1 then 2 else if x = 2 then 1 else x
private theorem si : ∀ x : Fin 5, swap01 (swap01 x) = x := by decide
private theorem wi : ∀ x : Fin 5, witness (witness x) = x := by decide

def swap01Bij : Bij (Fin 5) := ⟨swap01, swap01, si, si⟩
def z5WitnessBij : Bij (Fin 5) := ⟨witness, witness, wi, wi⟩
def Affine5 (f : Fin 5 → Fin 5) : Prop :=
  ∃ a b : Fin 5, ∀ x : Fin 5, f x = a*x+b

theorem swap01_not_affine : ¬ Affine5 swap01Bij.f := by unfold Affine5; decide
theorem z5Witness_not_affine : ¬ Affine5 z5WitnessBij.f := by unfold Affine5; decide

theorem commutator_cycle :
    let C := commutatorBij swap01Bij z5WitnessBij
    C.f 0 = 1 ∧ C.f 1 = 2 ∧ C.f 2 = 0 ∧ C.f 3 = 3 ∧ C.f 4 = 4 := by decide

structure V4 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def fold01Bij : Bij V4 where
  f := fun v => ⟨-v.b, v.a, v.c, v.d⟩
  i := fun v => ⟨v.b, -v.a, v.c, v.d⟩
  li := by rintro ⟨a,b,c,d⟩; simp
  ri := by rintro ⟨a,b,c,d⟩; simp

def fold02Bij : Bij V4 where
  f := fun v => ⟨-v.c, v.b, v.a, v.d⟩
  i := fun v => ⟨v.c, v.b, -v.a, v.d⟩
  li := by rintro ⟨a,b,c,d⟩; simp
  ri := by rintro ⟨a,b,c,d⟩; simp

theorem coord_commutator_moves :
    let e : V4 := ⟨0,1,0,0⟩
    let v := (commutatorBij fold01Bij fold02Bij).f e
    v = ⟨-1,0,0,0⟩ ∧ v ≠ e := by decide

theorem independent_end_relabel_trivializes_z5Witness (k x u : Fin 5) :
    k*x*z5WitnessBij.f (z5WitnessBij.i u) = k*x*u := by rw [z5WitnessBij.ri]

private theorem mulOne5 : ∀ x : Fin 5, x*1 = x := by decide
private theorem oneMul5 : ∀ x : Fin 5, 1*x = x := by decide

private theorem affineFrom (f : Fin 5 → Fin 5) (j q : Fin 5) (hq : q ≠ 0)
    (h : ∀ x, (f x - f 0)*j = q*x) :
    ∃ a b : Fin 5, a ≠ 0 ∧ ∀ x, f x = a*x+b := by
  have solve : ∀ j q : Fin 5, q ≠ 0 → (∃ w : Fin 5, w*j = q) →
      ∃ a : Fin 5, a ≠ 0 ∧ ∀ x z b : Fin 5, (z-b)*j = q*x → z = a*x+b := by
    decide
  have t := h 1
  rw [mulOne5] at t
  obtain ⟨a, ha, hh⟩ := solve j q hq ⟨_, t⟩
  exact ⟨a, f 0, ha, fun x => hh x _ _ (h x)⟩

theorem shared_mixed_obstruction (s : Fin 5 → Fin 5) (k q : Fin 5) (hq : q ≠ 0) :
    ¬ (∀ x u, k*((s x - s 0)*(witness (s u) - witness (s 0))) = q*(x*u)) := by
  intro H
  let v := fun x => witness (s x)
  have R : ∀ t a b : Fin 5, t*(a*b) = a*(t*b) := by decide
  have C : ∀ t a b : Fin 5, t*(a*b) = b*(t*a) := by decide
  have row (x : Fin 5) : (s x - s 0)*(k*(v 1 - v 0)) = q*x := by
    have t := H x 1
    rw [R k (s x - s 0) (v 1 - v 0), mulOne5] at t
    exact t
  have col (u : Fin 5) : (v u - v 0)*(k*(s 1 - s 0)) = q*u := by
    have t := H 1 u
    rw [C k (s 1 - s 0) (v u - v 0), oneMul5] at t
    exact t
  obtain ⟨a,b,ha,hs⟩ := affineFrom s _ q hq row
  obtain ⟨c,d,_,hv⟩ := affineFrom v _ q hq col
  have sep : ∀ a b c d : Fin 5, a ≠ 0 →
      ¬ (∀ x : Fin 5, witness (a*x+b) = c*x+d) := by decide
  apply sep a b c d ha
  intro x
  rw [← hs x]
  exact hv x

end DER14701

#check DER14701.walkBij_append
#print axioms DER14701.walkBij_append
#check DER14701.walkBij_reverse
#print axioms DER14701.walkBij_reverse
#check DER14701.walkBij_gauge_covariant
#print axioms DER14701.walkBij_gauge_covariant
#check DER14701.flat_iff_closed_loops_id
#print axioms DER14701.flat_iff_closed_loops_id
#check DER14701.abelianShadow_vanishes_on_commutator
#print axioms DER14701.abelianShadow_vanishes_on_commutator
#check DER14701.abelianShadowMod2_vanishes_on_commutator
#print axioms DER14701.abelianShadowMod2_vanishes_on_commutator
#check DER14701.commutator_plaquette_zero_tally
#print axioms DER14701.commutator_plaquette_zero_tally
#check DER14701.commutator_plaquette_class_map
#print axioms DER14701.commutator_plaquette_class_map
#check DER14701.swap01_not_affine
#print axioms DER14701.swap01_not_affine
#check DER14701.z5Witness_not_affine
#print axioms DER14701.z5Witness_not_affine
#check DER14701.commutator_cycle
#print axioms DER14701.commutator_cycle
#check DER14701.coord_commutator_moves
#print axioms DER14701.coord_commutator_moves
#check DER14701.independent_end_relabel_trivializes_z5Witness
#print axioms DER14701.independent_end_relabel_trivializes_z5Witness
#check DER14701.shared_mixed_obstruction
#print axioms DER14701.shared_mixed_obstruction
