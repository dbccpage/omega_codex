import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Defs

namespace ArthurParameters.Spectator

open RamanujanBound Variety Function Module Filter
open scoped TensorProduct Polynomial

noncomputable section

variable (k : Type) [Field k] (q : ℕ)

def Herm : Type := AdjoinRoot (.X ^ (q + 1) - .C (.X ^ q + .X) : k[X][X])

instance : CommRing (Herm k q) := inferInstanceAs (CommRing (AdjoinRoot _))
instance : Algebra k (Herm k q) := inferInstanceAs (Algebra k (AdjoinRoot _))

def Herm.u : Herm k q := AdjoinRoot.root _
def Herm.y : Herm k q := AdjoinRoot.of _ .X

def Herm.F (j : ℤ) : Submodule k (Herm k q) := .span k {f | ∃ a b : ℕ, a + b ≤ j ∧ f = Herm.u k q ^ a * Herm.y k q ^ b}

structure Curve (p q κ m : ℕ) where
  O : Type
  [ring : CommRing O]
  [algebra : Algebra k O]
  F : ℤ → Submodule k O
  [graded : SetLike.GradedMonoid F]
  one_mem : 1 ∈ F 1
  neg : F (-1) = ⊥
  finite (j) : (F j).FG
  exhaustive (f) : ∃ j, f ∈ F j
  w : O
  saturated (j f) : w * f ∈ F (j + 1) ↔ f ∈ F j
  large : ∀ᶠ j in atTop, ∀ f ∈ F (j + 1), ∃ g ∈ F j, f - w * g ∈ F j
  τ : O →+ O
  τ_one : τ 1 = 1
  τ_mul (a f) : τ (a ^ p * f) = a * τ f
  τ_mem (j : ℤ) (f) : f ∈ F (p * j) → τ f ∈ F (j + κ)
  S : Type
  [fintype : Fintype S]
  ε : S → O
  complete : CompleteOrthogonalIdempotents ε
  domain (s) (a b : O) : ε s * (a * b) = 0 → ε s * a = 0 ∨ ε s * b = 0
  ne_zero (s) : ε s ≠ 0
  (u y : Fin m → O)
  equation (i) : y i ^ q + y i = u i ^ (q + 1)
  integral (i) : IsIntegral (Algebra.adjoin k {u i}) w
  associated (i j) : Associated (u i ^ q ^ 2 - u i) (u j ^ q ^ 2 - u j)
  distinct (s) : Injective fun i => ε s * u i

attribute [instance] Curve.ring Curve.algebra Curve.graded Curve.fintype

variable {k}

structure Rees {r : ℕ} (𝔅 : (base k r).Alg) {S : Type} [CommRing S] [Algebra k S] (F : ℤ → Submodule k S) (t : Fin (r + 1) → S) where
  hom : 𝔅.B →ₐ[k] S
  bijOn (j : ℤ) : Set.BijOn hom (𝔅.deg j) (F j)
  hom_coord (i) : hom (coord 𝔅 i) = t i

section
variable {O : Type} [CommRing O] [Algebra k O]

def segre (F : ℤ → Submodule k O) (j : ℤ) : Submodule k (O ⊗[k] Herm k q) := .map₂ (TensorProduct.mk k _ _) (F j) (Herm.F k q j)

variable (k) in
def segreCoord (w b : O) : Fin (5 + 1) → O ⊗[k] Herm k q := ![1, 1 ⊗ₜ Herm.y k q, w ⊗ₜ 1, w ⊗ₜ Herm.y k q, b ⊗ₜ 1, b ⊗ₜ Herm.y k q]

end

def HasBall {r : ℕ} (ℜ : (base k r).Alg) (c n : ℕ) : Prop := ∃ θ : Fin n → Bundle ℜ →₀ ℝ, IsRound c θ ∧
  ∀ N : BimoduleSheaf ℜ ℜ, (∀ x m, N.right x m = x • m) → ∀ d : ℝ, 0 < d → (∀ᶠ j : ℕ in atTop, d * j ^ 2 ≤ finrank k (N.mod.deg (j : ℤ))) →
    ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 → ∃ w : Bundle ℜ →₀ ℝ, IsBoundedBundleCombination c w ∧
      ∀ i, ∀ᶠ j : ℤ in atTop, (w.sum fun V a => (θ i).sum fun W a' => a * a' * finrank k (N.sections V W j)) = d * u i

variable (k) in
def Round.Claim (p q κ : ℕ) : Prop := ∃ c, ∀ n, ∃ m, ∀ (C : Curve k p q κ m) (ℜ : (base k 5).Alg),
  Rees ℜ (segre q C.F) (segreCoord k q C.w 0) → Bounded ℜ c ∧ HasBall ℜ c n

end

end ArthurParameters.Spectator
