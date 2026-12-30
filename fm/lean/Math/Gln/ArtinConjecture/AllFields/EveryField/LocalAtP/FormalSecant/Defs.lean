import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open Gal
variable (κ : Type) [Field κ]

structure ArtinLocalAlgebra where
  S : Type
  [ring : CommRing S] [alg : Algebra κ S] [fin : Module.Finite κ S] [loc : IsLocalRing S]
  r : S →ₐ[κ] κ
attribute [instance] ArtinLocalAlgebra.ring ArtinLocalAlgebra.alg ArtinLocalAlgebra.fin ArtinLocalAlgebra.loc
instance : CoeSort (ArtinLocalAlgebra κ) Type := ⟨ArtinLocalAlgebra.S⟩

structure Fn where
  X : ArtinLocalAlgebra κ → Type
  map : ∀ {S R : ArtinLocalAlgebra κ}, (S →ₐ[κ] R) → X S → X R
  map_id : ∀ {S} (x : X S), map (.id κ S) x = x
  map_map : ∀ {S R U : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (g : R →ₐ[κ] U) (x), map g (map f x) = map (g.comp f) x

variable {κ} {A B : Type} [CommRing A] [CommRing B]

def Fn.Nat (F : Fn κ) (P : ∀ S, F.X S → Prop) (G : ∀ S, F.X S → S) : Prop :=
  ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (x), P S x → G R (F.map f x) = f (G S x)

@[ext] structure TwoLegCoordinates (A : Type) where
  t : A
  T : Mat 1 A
  m : Mat 1 A

namespace TwoLegCoordinates
variable (k : ℕ) (c : TwoLegCoordinates A)
@[simps] def map (f : A → B) : TwoLegCoordinates B := ⟨f c.t, c.T.map f, c.m.map f⟩
def ent {n} (M : Mat n A) : Ideal A := .span {x | ∃ i j, M i j = x}
structure Ok : Prop where
  t : IsNilpotent c.t
  T : ent c.T ^ (k + 1) = ⊥
  m : (ent c.T ⊔ ent c.m) * ent c.m = ⊥
def turn (t ζ : A) (M : Mat 1 A) : Mat 1 A := triangularAlgebraMul (fun _ => t) !![1, 0; ζ, 1] (triangularAlgebraMul (fun _ => t) M !![1, 0; -ζ, 1])
@[simps] def act (ζ : A) : TwoLegCoordinates A := ⟨c.t, turn c.t ζ c.T, turn c.t ζ c.m⟩
structure Crit (i : Fin 2) : Prop where
  low : c.T 1 0 = 0 ∧ c.m 1 0 = 0
  other : c.T (i + 1) (i + 1) = 0 ∧ c.m (i + 1) (i + 1) = 0
  arc : c.m i i = c.T i i ^ k
def secant (t ζ y : A) : TwoLegCoordinates A := ⟨t, y • !![t * ζ, 1; 0, 0], (y ^ k * (t * ζ) ^ (k - 1)) • !![t * ζ, 1; 0, 0]⟩
def corner (t y : A) : TwoLegCoordinates A := ⟨t, 0, !![0, y; 0, 0]⟩
end TwoLegCoordinates

variable (κ) in
structure Pair (k : ℕ) extends Fn κ where
  co : ∀ {S}, X S → TwoLegCoordinates S
  co_map : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (x), co (map f x) = (co x).map f
  ok : ∀ {S} (x : X S), (co x).Ok k
  lift : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R), Function.Surjective f → ∀ (c : TwoLegCoordinates S) (x), c.Ok k → c.map f = co x → ∃ y, co y = c ∧ map f y = x
  Par : ∀ S, X S → Prop
  par_map : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (x), Par S x → Par R (map f x)
  par_m : ∀ S x, Par S x → (co x).m = 0
  par_lift : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R), Function.Surjective f → ∀ (c : TwoLegCoordinates S) (x), c.Ok k → c.m = 0 → c.map f = co x → Par R x →
    ∃ y, Par S y ∧ co y = c ∧ map f y = x
  act : ∀ {S : ArtinLocalAlgebra κ}, S → X S → X S
  act_zero : ∀ {S} (x : X S), act 0 x = x
  map_act : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (ζ x), IsNilpotent ζ → map f (act ζ x) = act (f ζ) (map f x)
  co_act : ∀ {S} (ζ) (x : X S), IsNilpotent ζ → co (act ζ x) = (co x).act ζ
  par_act : ∀ S ζ x, IsNilpotent ζ → Par S x → Par S (act ζ x)

def Pair.Flat {k} (P : Pair κ k) (G : ∀ S, P.X S → S) : Prop :=
  ∀ (R S : ArtinLocalAlgebra κ) (x : P.X R), (P.co x).T = 0 → Algebra.adjoin κ (insert (P.co x).t {a | ∃ i j, (P.co x).m i j = a}) = ⊤ →
    ∀ (f g : R →ₐ[κ] S) (t ζ y : S), t ^ 2 = 0 → ζ ^ 2 = 0 → (P.co x).map f = .corner t y → ((P.co x).map g).act ζ = .corner t y →
      G S (P.act ζ (P.map g x)) = G S (P.map f x)

def tmul (s : Fin 3 → A) (y z : Mat 2 A) : Mat 2 A :=
  .of fun i k => ∑ j, (if j = i ∨ j = k then 1 else if i = k then s i * s j else s j) * y i j * z j k
def low (n : Fin 3 → A) : Mat 2 A := !![1, 0, 0; n 0, 1, 0; n 2, n 1, 1]
def Upper (m : Mat 2 A) : Prop := ∀ i j, j ≤ i → m i j = 0

variable (κ) in
structure Tripod extends Fn κ where
  s : ∀ {S}, X S → Fin 3 → S
  m : ∀ {S}, X S → Mat 2 S
  s_map : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (x), s (map f x) = f ∘ s x
  m_map : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (x), m (map f x) = (m x).map f
  lift : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R), Function.Surjective f → ∀ (a : Fin 3 → S) (b : Mat 2 S) (x), IsNilpotent a → TwoLegCoordinates.ent b ^ 2 = ⊥ →
    f ∘ a = s x → b.map f = m x → ∃ y, s y = a ∧ m y = b ∧ map f y = x
  act : ∀ {S : ArtinLocalAlgebra κ}, (Fin 3 → S) → X S → X S
  act_zero : ∀ {S} (x : X S), act 0 x = x
  act_act : ∀ {S} (a b c) (x : X S), IsNilpotent a → IsNilpotent b → tmul (s x) (low a) (low b) = low c → act b (act a x) = act c x
  map_act : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (n x), IsNilpotent n → map f (act n x) = act (f ∘ n) (map f x)
  s_act : ∀ {S} (n) (x : X S), IsNilpotent n → s (act n x) = s x
  m_act : ∀ {S} (n) (x : X S), IsNilpotent n → tmul (s x) (low n) (m (act n x)) = tmul (s x) (m x) (low n)
  G : ∀ S, X S → S
  nat : toFn.Nat (fun _ x => Upper (m x)) G
  flag : ∀ S (x : X S) (i : Fin 2) (a), IsNilpotent a → Upper (m x) → m x i.castSucc i.succ = 0 → G S (act (Pi.single i.castSucc a) x) = G S x
  good : ∀ S (x : X S), Upper (m x) → s x 0 = 0 ∨ s x 1 = 0 ∧ m x 0 1 = 0 → G S x = 0

def Tripod.Covers {k} (Z : Tripod κ) (P : Pair κ k) (G : ∀ S, P.X S → S) : Prop :=
  ∀ (R : ArtinLocalAlgebra κ) (x : P.X R) (a b : R), IsNilpotent a → IsNilpotent b → (P.co x).t = a * b → (P.co x).T = 0 →
    ∃ z, Z.s z = ![a, b, 0] ∧ Z.m z = !![(P.co x).m 0 0, (P.co x).m 0 1, 0; (P.co x).m 1 0, (P.co x).m 1 1, 0; 0, 0, 0] ∧
      ∀ (S : ArtinLocalAlgebra κ) (f : R →ₐ[κ] S) (t ζ y : S), IsNilpotent ζ → ((P.co x).map f).act ζ = .corner t y →
        Z.G S (Z.act ![-ζ, 0, 0] (Z.map f z)) = G S (P.act ζ (P.map f x))

end ArtinAllFields.EF.LocalAtP
