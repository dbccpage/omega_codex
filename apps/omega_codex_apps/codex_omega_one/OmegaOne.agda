{-# OPTIONS --safe --without-K #-}

module OmegaOne where

-- No library imports. Endpoints, edge witnesses, and paths are data in Set.
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
infix 4 _≡_

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

data Empty : Set where

absurd : {A : Set} → Empty → A
absurd ()

data _⊎_ (A B : Set) : Set where
  left  : A → A ⊎ B
  right : B → A ⊎ B
infixr 3 _⊎_

data Bit : Set where
  zero one : Bit

-- This witness names the two endpoints in order. In particular, it can
-- supply a chosen orientation. An assertion of mere existence cannot be
-- passed as this record without a rule extracting those endpoints.
record Edge (X : Set) (R : X → X → Set) : Set where
  constructor edge
  field
    first second : X
    witnessed    : R first second

data Walk {X : Set} (R : X → X → Set) (start : X) : X → Set where
  stay : Walk R start start
  step : {u v : X} → Walk R start u → R u v → Walk R start v

distinct-edge : {X : Set} {R : X → X → Set} →
                (∀ x → R x x → Empty) → {x y : X} → R x y → x ≡ y → Empty
distinct-edge irrefl {x} r refl = irrefl x r

module Matching {X : Set} (R : X → X → Set)
                (irrefl : ∀ x → R x x → Empty)
                (reverse : ∀ {x y} → R x y → R y x)
                (unique-neighbour : ∀ {x y z} → R x y → R x z → y ≡ z)
                (seed : Edge X R) where

  open Edge seed renaming (first to a; second to b; witnessed to ab)

  apart : a ≡ b → Empty
  apart = distinct-edge {R = R} irrefl ab

  -- A path is inspected one edge at a time. Its end is always one of the
  -- two endpoints of the seed, even in a disconnected carrier.
  reachable-end : ∀ {x} → Walk R a x → (x ≡ a) ⊎ (x ≡ b)
  reachable-end stay = left refl
  reachable-end (step path next) with reachable-end path
  ... | left refl  = right (unique-neighbour next ab)
  ... | right refl = left (unique-neighbour next (reverse ab))

  -- Conversely each named endpoint is reachable from a.
  walk-to-end : ∀ {x} → (x ≡ a) ⊎ (x ≡ b) → Walk R a x
  walk-to-end (left refl)  = stay
  walk-to-end (right refl) = step stay ab

  -- Connecting the *declared* carrier supplies data for every occupant.
  -- Without this input the preceding statements concern only the component.
  module Connected (connect : ∀ x → Walk R a x) where

    cover : ∀ x → (x ≡ a) ⊎ (x ≡ b)
    cover x = reachable-end (connect x)

    name : X → Bit
    name x with cover x
    ... | left  _ = zero
    ... | right _ = one

    occupant : Bit → X
    occupant zero = a
    occupant one  = b

    occupant-name : ∀ x → occupant (name x) ≡ x
    occupant-name x with cover x
    ... | left  at-a = sym at-a
    ... | right at-b = sym at-b

    name-occupant : ∀ bit → name (occupant bit) ≡ bit
    name-occupant zero with cover a
    ... | left  _    = refl
    ... | right at-b = absurd (apart at-b)
    name-occupant one with cover b
    ... | left  at-a = absurd (apart (sym at-a))
    ... | right _    = refl

-- The zero of name is the first endpoint supplied in seed. The theorem
-- concerns an interpreted relation and paths; it takes no byte receipt and
-- supplies no rule interpreting occurrence of "<>" as any of those data.

-- Dropping connectivity retains a second disjoint two-cycle. All other
-- terms hold and each vertex has an actual partner.
module TwoCycles where

  data Vertex : Set where
    vertex : Bit → Bit → Vertex

  flip : Vertex → Vertex
  flip (vertex component zero) = vertex component one
  flip (vertex component one)  = vertex component zero

  Link : Vertex → Vertex → Set
  Link x y = flip x ≡ y

  irreflexive : ∀ x → Link x x → Empty
  irreflexive (vertex _ zero) ()
  irreflexive (vertex _ one)  ()

  reversible : ∀ {x y} → Link x y → Link y x
  reversible {vertex _ zero} refl = refl
  reversible {vertex _ one}  refl = refl

  unique : ∀ {x y z} → Link x y → Link x z → y ≡ z
  unique refl refl = refl

  first-edge : Edge Vertex Link
  first-edge = edge (vertex zero zero) (vertex zero one) refl

  second-edge : Edge Vertex Link
  second-edge = edge (vertex one zero) (vertex one one) refl

  module First = Matching Link irreflexive reversible unique first-edge

  misses-second : Walk Link (Edge.first first-edge) (Edge.first second-edge) → Empty
  misses-second path with First.reachable-end path
  ... | left ()
  ... | right ()
