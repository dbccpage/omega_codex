namespace DER14502Finite

inductive C3 where
  | zero | mid | top

def c3Neg : C3 → C3
  | .zero => .top
  | _ => .zero

def c3Join : C3 → C3 → C3
  | .top, _ => .top
  | _, .top => .top
  | .mid, _ => .mid
  | _, .mid => .mid
  | .zero, .zero => .zero

theorem chain3_wlem (p : C3) :
    c3Join (c3Neg p) (c3Neg (c3Neg p)) = .top := by
  cases p <;> rfl

inductive C4 where
  | zero | lo | hi | top

def c4Neg : C4 → C4
  | .zero => .top
  | _ => .zero

def c4Join : C4 → C4 → C4
  | .top, _ => .top
  | _, .top => .top
  | .hi, _ => .hi
  | _, .hi => .hi
  | .lo, _ => .lo
  | _, .lo => .lo
  | .zero, .zero => .zero

theorem chain4_wlem (p : C4) :
    c4Join (c4Neg p) (c4Neg (c4Neg p)) = .top := by
  cases p <;> rfl

def diamondNeg (p : Bool × Bool) : Bool × Bool :=
  (!p.1, !p.2)

def diamondJoin (p q : Bool × Bool) : Bool × Bool :=
  (p.1 || q.1, p.2 || q.2)

theorem diamond4_wlem (p : Bool × Bool) :
    diamondJoin (diamondNeg p) (diamondNeg (diamondNeg p)) = (true, true) := by
  cases p with
  | mk x y => cases x <;> cases y <;> rfl

inductive Fork5 where
  | zero | left | right | both | top

def forkNeg : Fork5 → Fork5
  | .zero => .top
  | .left => .right
  | .right => .left
  | .both => .zero
  | .top => .zero

def forkJoin : Fork5 → Fork5 → Fork5
  | .top, _ => .top
  | _, .top => .top
  | .zero, y => y
  | x, .zero => x
  | .left, .left => .left
  | .right, .right => .right
  | _, _ => .both

theorem fork5_wlem_fails :
    forkJoin (forkNeg .left) (forkNeg (forkNeg .left)) = .both ∧
      forkJoin (forkNeg .left) (forkNeg (forkNeg .left)) ≠ .top := by
  constructor
  · rfl
  · intro h
    cases h

end DER14502Finite

namespace DER14502Sign

private theorem bit_ne_neg (x : Bool) : x ≠ !x := by
  cases x <;> intro h <;> cases h

abbrev ApartPair := {q : Bool × Bool // q.1 ≠ q.2}

def pairOf (x : Bool) : ApartPair := ⟨(x, !x), bit_ne_neg x⟩

theorem pairOf_first (q : ApartPair) : pairOf q.val.1 = q := by
  apply Subtype.ext
  cases q with
  | mk q h =>
    cases q with
    | mk x y =>
      cases x <;> cases y
      · exact False.elim (h rfl)
      · rfl
      · rfl
      · exact False.elim (h rfl)

inductive SignWitness (p : Prop) : Type where
  | pos : p → SignWitness p
  | neg : (¬ p) → SignWitness p

def act {p : Prop} (q : SignWitness p) (x : Bool) : Bool :=
  match q with
  | .pos _ => x
  | .neg _ => !x

private theorem act_invol {p : Prop} (q : SignWitness p) (x : Bool) :
    act q (act q x) = x := by
  cases q <;> cases x <;> rfl

private theorem act_eq {p : Prop} (q r : SignWitness p) (x : Bool) :
    act q x = act r x := by
  cases q with
  | pos hp =>
    cases r with
    | pos hr => rfl
    | neg hn => exact False.elim (hn hp)
  | neg hn =>
    cases r with
    | pos hp => exact False.elim (hn hp)
    | neg hr => rfl

abbrev HSec := Bool → Bool

def HIsNatural {p : Prop} (s : HSec) : Prop :=
  ∀ q : SignWitness p, s true = act q (s false)

inductive Walk (p : Prop) : Bool → Bool → Type where
  | nil (a : Bool) : Walk p a a
  | fwd {b : Bool} : SignWitness p → Walk p true b → Walk p false b
  | rev {b : Bool} : SignWitness p → Walk p false b → Walk p true b

def walkAct {p : Prop} {a b : Bool} (w : Walk p a b) (x : Bool) : Bool :=
  match w with
  | .nil _ => x
  | .fwd q t => walkAct t (act q x)
  | .rev q t => walkAct t (act q x)

theorem natural_walk {p : Prop} {s : HSec} (h : HIsNatural (p := p) s)
    {a b : Bool} (w : Walk p a b) : walkAct w (s a) = s b := by
  induction w with
  | nil a => rfl
  | fwd q t ih =>
    exact (congrArg (walkAct t) (h q).symm).trans ih
  | rev q t ih =>
    have hq : act q (s true) = s false :=
      (congrArg (act q) (h q)).trans (act_invol q (s false))
    exact (congrArg (walkAct t) hq).trans ih

def fromFalse {p : Prop} (q : SignWitness p) (x : Bool) : HSec
  | false => x
  | true => act q x

private theorem fromFalse_natural {p : Prop} (q : SignWitness p) (x : Bool) :
    HIsNatural (fromFalse q x) :=
  fun r => act_eq q r x

theorem loop_transport {p : Prop} {a : Bool} (w : Walk p a a) (x : Bool) :
    walkAct w x = x := by
  cases w with
  | nil => rfl
  | fwd q t =>
    exact natural_walk (fromFalse_natural q x) (.fwd q t)
  | rev q t =>
    have h := natural_walk (fromFalse_natural q (act q x)) (Walk.rev q t)
    change walkAct (Walk.rev q t) (act q (act q x)) = act q (act q x) at h
    rw [act_invol q x] at h
    exact h

def LocalLoopPairs (p : Prop) : Prop :=
  ∀ a : Bool, ∃ x : Bool, ∀ w : Walk p a a, walkAct w x = x

theorem signPropFamily_localLoopPairs (p : Prop) : LocalLoopPairs p :=
  fun _ => ⟨false, fun w => loop_transport w false⟩

def SignGluing : Prop :=
  ∀ p : Prop, LocalLoopPairs p → ∃ s : HSec, HIsNatural (p := p) s

def WLEM : Prop := ∀ p : Prop, ¬ p ∨ ¬ ¬ p

theorem unrestrictedGluing_on_signFamilies_iff_wlem : SignGluing ↔ WLEM := by
  constructor
  · intro glue p
    obtain ⟨s, hn⟩ := glue p (signPropFamily_localLoopPairs p)
    cases (inferInstance : Decidable (s true = s false)) with
    | isTrue he =>
      exact Or.inr (fun np => bit_ne_neg (s false) (he.symm.trans (hn (.neg np))))
    | isFalse he =>
      exact Or.inl (fun hp => he (hn (.pos hp)))
  · intro wlem p _
    cases wlem p with
    | inl np =>
      refine ⟨fun a => a, ?_⟩
      intro q
      cases q with
      | pos hp => exact False.elim (np hp)
      | neg h => rfl
    | inr nnp =>
      refine ⟨fun _ => false, ?_⟩
      intro q
      cases q with
      | pos h => rfl
      | neg np => exact False.elim (nnp np)

def LoopObstruction (p : Prop) : Type :=
  Σ a : Bool, {w : Walk p a a // ∀ x : Bool, walkAct w x ≠ x}

theorem sign_loop_obstruction_absurd (p : Prop) (o : LoopObstruction p) : False :=
  o.2.property false (loop_transport o.2.val false)

theorem sign_loop_completeness_implies_wlem
    (complete : ∀ p : Prop, (LoopObstruction p → Empty) →
      ∃ s : HSec, HIsNatural (p := p) s) : WLEM :=
  unrestrictedGluing_on_signFamilies_iff_wlem.mp
    (fun p _ => complete p (fun o => False.elim (sign_loop_obstruction_absurd p o)))

end DER14502Sign

#check DER14502Finite.chain3_wlem
#print axioms DER14502Finite.chain3_wlem
#check DER14502Finite.chain4_wlem
#print axioms DER14502Finite.chain4_wlem
#check DER14502Finite.diamond4_wlem
#print axioms DER14502Finite.diamond4_wlem
#check DER14502Finite.fork5_wlem_fails
#print axioms DER14502Finite.fork5_wlem_fails
#check DER14502Sign.pairOf_first
#print axioms DER14502Sign.pairOf_first
#check DER14502Sign.natural_walk
#print axioms DER14502Sign.natural_walk
#check DER14502Sign.loop_transport
#print axioms DER14502Sign.loop_transport
#check DER14502Sign.signPropFamily_localLoopPairs
#print axioms DER14502Sign.signPropFamily_localLoopPairs
#check DER14502Sign.unrestrictedGluing_on_signFamilies_iff_wlem
#print axioms DER14502Sign.unrestrictedGluing_on_signFamilies_iff_wlem
#check DER14502Sign.sign_loop_obstruction_absurd
#print axioms DER14502Sign.sign_loop_obstruction_absurd
#check DER14502Sign.sign_loop_completeness_implies_wlem
#print axioms DER14502Sign.sign_loop_completeness_implies_wlem
