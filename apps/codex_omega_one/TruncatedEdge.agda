{-# OPTIONS --safe --cubical #-}

module TruncatedEdge where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (i0; primINeg; primTransp)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (⊤; tt)

data Empty : Set where

data _⊎_ (A B : Set) : Set where
  left  : A → A ⊎ B
  right : B → A ⊎ B
infixr 3 _⊎_

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p i = p (primINeg i)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans {x = x} p q = primTransp (λ i → x ≡ q i) i0 p

-- The path constructor makes inhabitation a proposition. Neither operation
-- below projects a point of A from its truncation.
data ∥_∥ (A : Set) : Set where
  ∣_∣    : A → ∥ A ∥
  squash : (x y : ∥ A ∥) → x ≡ y

map∥ : {A B : Set} → (A → B) → ∥ A ∥ → ∥ B ∥
map∥ f ∣ x ∣ = ∣ f x ∣
map∥ f (squash x y i) = squash (map∥ f x) (map∥ f y) i

empty-prop : (x y : Empty) → x ≡ y
empty-prop ()

refute∥ : {A : Set} → (A → Empty) → ∥ A ∥ → Empty
refute∥ f ∣ x ∣ = f x
refute∥ f (squash x y i) = empty-prop (refute∥ f x) (refute∥ f y) i

-- An unpointed U0 presentation has a supplied swap and a merely inhabited
-- covering orbit. The presentation exports no choice of a first occupant.
Cover : {X : Set} → X → X → Set
Cover {X} a b = (x : X) → ∥ (x ≡ a) ⊎ (x ≡ b) ∥

record U0 (X : Set) : Set where
  field
    swap       : X → X
    involutive : (x : X) → swap (swap x) ≡ x
    free       : (x : X) → swap x ≡ x → Empty
    one-orbit  : ∥ Σ X (λ a → Cover a (swap a)) ∥

record DistinctEdge (X : Set) (R : X → X → Set) : Set where
  constructor edge
  field
    a b   : X
    apart : a ≡ b → Empty
    link  : R a b

record LocalEdge (X : Set) (R : X → X → Set) : Set where
  constructor local
  field
    reverse  : ∀ {x y} → R x y → R y x
    irreflex : ∀ x → R x x → Empty
    witnessed : ∥ DistinctEdge X R ∥

module Forget {X : Set} (u : U0 X) where
  open U0 u

  Graph : X → X → Set
  Graph x y = swap x ≡ y

  reverse-graph : ∀ {x y} → Graph x y → Graph y x
  reverse-graph {x} p = trans (sym (cong swap p)) (involutive x)

  -- The local result uses only mere inhabitation from one-orbit. Both
  -- ordered endpoints appear only under the truncation of the output.
  from-orbit : Σ X (λ a → Cover a (swap a)) → DistinctEdge X Graph
  from-orbit (a , _) = edge a (swap a) (λ p → free a (sym p)) refl

  local-graph : LocalEdge X Graph
  local-graph = local reverse-graph free (map∥ from-orbit one-orbit)

  -- This variant also makes every relation value proposition-valued,
  -- even when X has not been supplied with a proof that it is a set.
  Rel : X → X → Set
  Rel x y = ∥ Graph x y ∥

  local-relation : LocalEdge X Rel
  local-relation = local (map∥ reverse-graph) (λ x → refute∥ (free x))
    (map∥ (λ { (a , _) → edge a (swap a) (λ p → free a (sym p)) ∣ refl ∣ }) one-orbit)

-- Two related endpoints and an isolated third occupant refute the converse
-- on the same carrier, for *any* proposed global swap.
module ThreePoint where
  data Three : Set where
    first second hidden : Three

  Code : Three → Three → Set
  Code first  first  = ⊤
  Code second second = ⊤
  Code hidden hidden = ⊤
  Code _      _      = Empty

  same : (x : Three) → Code x x
  same first  = tt
  same second = tt
  same hidden = tt

  encode : {x y : Three} → x ≡ y → Code x y
  encode {x} p = primTransp (λ i → Code x (p i)) i0 (same x)

  data Link : Three → Three → Set where
    out  : Link first second
    back : Link second first

  rev : ∀ {x y} → Link x y → Link y x
  rev out  = back
  rev back = out

  no-loop : (x : Three) → Link x x → Empty
  no-loop first ()
  no-loop second ()
  no-loop hidden ()

  local-only : LocalEdge Three Link
  local-only = local rev no-loop ∣ edge first second encode out ∣

  record Gap (a b : Three) : Set where
    constructor gap
    field
      other : Three
      away₁ : other ≡ a → Empty
      away₂ : other ≡ b → Empty

  missing : (a b : Three) → Gap a b
  missing first  first  = gap hidden encode encode
  missing first  second = gap hidden encode encode
  missing first  hidden = gap second encode encode
  missing second first  = gap hidden encode encode
  missing second second = gap hidden encode encode
  missing second hidden = gap first encode encode
  missing hidden first  = gap second encode encode
  missing hidden second = gap first encode encode
  missing hidden hidden = gap first encode encode

  no-cover : (a b : Three) → Cover a b → Empty
  no-cover a b covers with missing a b
  ... | gap other p q = refute∥ (λ { (left eq) → p eq ; (right eq) → q eq }) (covers other)

  no-U0 : U0 Three → Empty
  no-U0 u = refute∥ (λ { (a , covers) → no-cover a (U0.swap u a) covers }) (U0.one-orbit u)
