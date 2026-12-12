/-!
# Aleph.«0.4.4.0.67.InvolutionPrimitiveTrial»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/InvolutionPrimitiveTrial.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
/-!
Trial file, not a repo slice. Lean 4.33 core only.
Involution as candidate primitive: what it gives, what it needs.
-/
namespace InvolutionTrial

/-- An involution on a carrier: s ∘ s = id, pointwise. -/
structure Invol (X : Type) where
  s : X → X
  invol : ∀ x, s (s x) = x

/-- 1. The laws alone do not force nontriviality: the one-point carrier with the
identity is a model. -/
def trivialModel : Invol Unit := ⟨id, fun _ => rfl⟩

theorem trivialModel_is_id : ∀ x, trivialModel.s x = x := fun _ => rfl

/-- Any involution on a subsingleton carrier is the identity: nontriviality needs two points. -/
theorem subsingleton_invol_id {X : Type} (h : ∀ a b : X, a = b) (I : Invol X) :
    ∀ x, I.s x = x := fun _ => h _ _

/-- A moved point yields two distinct relata. -/
theorem moved_gives_two {X : Type} (I : Invol X) {x : X} (hx : I.s x ≠ x) :
    ∃ a b : X, a ≠ b := ⟨I.s x, x, hx⟩

/-- s ≠ id (as functions) is equivalent to ¬ ∀ x, s x = x; getting a moved point
from it is the constructive gap (needs decidability, see `moved_of_ne_id_list`). -/
theorem ne_id_iff {X : Type} (s : X → X) : s ≠ id ↔ ¬ ∀ x, s x = x := by
  constructor
  · intro h hall; exact h (funext hall)
  · intro h heq; exact h (fun x => by rw [heq]; rfl)

/-- Decided split on a list: some listed point moves, or all listed points are fixed. -/
theorem moved_or_fixed {X : Type} [DecidableEq X] (s : X → X) :
    ∀ L : List X, (∃ x, x ∈ L ∧ s x ≠ x) ∨ (∀ x, x ∈ L → s x = x)
  | [] => Or.inr (fun _ hx => absurd hx List.not_mem_nil)
  | a :: as =>
    if ha : s a = a then
      match moved_or_fixed s as with
      | Or.inl ⟨x, hx, hm⟩ => Or.inl ⟨x, List.mem_cons_of_mem _ hx, hm⟩
      | Or.inr hall => Or.inr (fun x hx => by
          rcases List.mem_cons.mp hx with h | h
          · subst h; exact ha
          · exact hall x h)
    else Or.inl ⟨a, List.mem_cons_self .., ha⟩

/-- With decidable equality and a listed carrier, s ≠ id gives a moved point. -/
theorem moved_of_ne_id_list {X : Type} [DecidableEq X] (L : List X) (hL : ∀ x, x ∈ L)
    (s : X → X) (h : s ≠ id) : ∃ x, s x ≠ x :=
  match moved_or_fixed s L with
  | Or.inl ⟨x, _, hm⟩ => ⟨x, hm⟩
  | Or.inr hall => absurd (funext fun x => hall x (hL x)) h

/-! ## 2. Involution → WIR: the moved-pair relation -/

/-- Irreflexive relation read off an involution: y is the image of x, and differs. -/
def Moves {X : Type} (I : Invol X) (x y : X) : Prop := y = I.s x ∧ x ≠ y

theorem moves_irrefl {X : Type} (I : Invol X) : ∀ x, ¬ Moves I x x :=
  fun _ h => h.2 rfl

theorem moves_symm {X : Type} (I : Invol X) {x y : X} (h : Moves I x y) : Moves I y x := by
  refine ⟨?_, fun e => h.2 e.symm⟩
  rw [h.1, I.invol]

/-- Witnessed: a moved point inhabits the relation. -/
theorem moves_witnessed {X : Type} (I : Invol X) {x : X} (hx : I.s x ≠ x) :
    ∃ a b, Moves I a b := ⟨x, I.s x, rfl, fun e => hx e.symm⟩

/-! ## 3. WIR → involution: the transposition, with decidable equality -/

def transp {X : Type} [DecidableEq X] (a b : X) (x : X) : X :=
  if x = a then b else if x = b then a else x

theorem transp_invol {X : Type} [DecidableEq X] (a b : X) (x : X) :
    transp a b (transp a b x) = x := by
  unfold transp
  by_cases hxa : x = a
  · subst hxa
    by_cases hba : b = x
    · subst hba; simp
    · simp [hba]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

theorem transp_moves {X : Type} [DecidableEq X] {a b : X} (hab : a ≠ b) :
    transp a b a ≠ a := by
  unfold transp; simp; exact fun e => hab e.symm

def transpInvol {X : Type} [DecidableEq X] (a b : X) : Invol X :=
  ⟨transp a b, transp_invol a b⟩

/-- WIR (a ≠ b) plus decidable equality yields a non-identity involution. -/
theorem wir_gives_invol {X : Type} [DecidableEq X] {a b : X} (hab : a ≠ b) :
    ∃ I : Invol X, I.s ≠ id :=
  ⟨transpInvol a b, fun e => transp_moves hab (by
    show transp a b a = a; exact congrFun e a)⟩

/-! ## 4. Orientation is lost: an oriented witnessed relation preserved by no
non-identity map (so it is not the graph of the involution). -/

def D2 (x y : Bool) : Prop := x = false ∧ y = true

theorem D2_irrefl : ∀ x, ¬ D2 x x := by
  intro x ⟨h1, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2

theorem D2_witnessed : D2 false true := ⟨rfl, rfl⟩

theorem D2_preserver_is_id (f : Bool → Bool)
    (hf : ∀ x y, D2 x y → D2 (f x) (f y)) : ∀ x, f x = x := by
  have h := hf false true D2_witnessed
  intro x; cases x
  · exact h.1
  · exact h.2

/-- The graph of any involution is symmetric; D2 is not. -/
theorem D2_not_symm : ¬ (∀ x y, D2 x y → D2 y x) :=
  fun h => Bool.noConfusion (h false true D2_witnessed).1

/-! ## 5. Carrier-free presentation ⟨s | ss = ε⟩: words over one letter.
Normal form is length mod 2; exactly two normal forms. -/

abbrev Word := List Unit

def nf (w : Word) : Nat := w.length % 2

theorem cross_twice (w : Word) : nf (() :: () :: w) = nf w := by
  unfold nf; simp [List.length_cons]; omega

theorem once_is_a_difference : nf [()] ≠ nf [] := by decide

theorem nf_two_values (w : Word) : nf w = 0 ∨ nf w = 1 := by unfold nf; omega

/-! ## 6. Characters: the sign is not forced. -/

def IsChar (c : Int) : Prop := c * c = 1

theorem char_classification (c : Int) (h : IsChar c) : c = 1 ∨ c = -1 :=
  by
  unfold IsChar at h
  have h2 : c.natAbs * c.natAbs = 1 := by rw [← Int.natAbs_mul, h]; rfl
  have h3 : c.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h2
  rcases Int.natAbs_eq c with e | e
  · left; rw [e, h3]; rfl
  · right; rw [e, h3]; rfl

theorem both_characters : IsChar 1 ∧ IsChar (-1) := by
  unfold IsChar; decide


/-! ## 7. "Again" does not factor through the involution. -/

/-- No readout of the reduced form recovers how many times s occurred. -/
theorem again_not_decodable :
    ¬ ∃ g : Nat → Nat, ∀ w : Word, g (nf w) = w.length := by
  intro ⟨g, hg⟩
  have h0 := hg []
  have h2 := hg [(), ()]
  have : nf ([] : Word) = nf [(), ()] := by decide
  rw [this] at h0; rw [h0] at h2; exact Nat.noConfusion h2

/-- Recognition as an s-invariant readout collapses the difference it recognises. -/
theorem invariant_recognition_collapses {R : Type} (f : Bool → R)
    (hf : ∀ x, f (!x) = f x) : f false = f true := (hf false).symm


/-! ## 8. One generator: a right inverse of s is s itself (given associativity). -/

theorem right_inverse_is_s {M : Type} (mul : M → M → M) (e s x : M)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (unit_left : ∀ a, mul e a = a) (unit_right : ∀ a, mul a e = a)
    (hss : mul s s = e) (hsx : mul s x = e) : x = s := by
  have h1 : mul (mul s s) x = mul s (mul s x) := assoc s s x
  rw [hss, hsx, unit_left, unit_right] at h1
  exact h1

/-- The initial model is finite: the two normal forms with XOR, nontrivial. -/
def nfMul (a b : Bool) : Bool := xor a b
theorem nf_model_law : nfMul true true = false := rfl
theorem nf_model_nontrivial : (true : Bool) ≠ false := by decide

end InvolutionTrial

#print axioms InvolutionTrial.wir_gives_invol
#print axioms InvolutionTrial.moved_of_ne_id_list
#print axioms InvolutionTrial.char_classification
#print axioms InvolutionTrial.D2_preserver_is_id
#print axioms InvolutionTrial.cross_twice
#print axioms InvolutionTrial.moves_symm
#print axioms InvolutionTrial.again_not_decodable
#print axioms InvolutionTrial.invariant_recognition_collapses
#print axioms InvolutionTrial.right_inverse_is_s
