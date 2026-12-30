import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
namespace ArtinSoluble.G
open Matrix Charts
variable {σ ι κ R R' K : Type} [CommRing R] [CommRing R'] [Field K]

def Spec (x : σ → R) (x' : σ → R') : Prop :=
  ∀ f : MvPolynomial σ ℤ, MvPolynomial.aeval x f = 0 → MvPolynomial.aeval x' f = 0

def Dom (x x' : σ → R) : Prop := ∀ f : MvPolynomial σ ℤ, MvPolynomial.aeval x f ∣ MvPolynomial.aeval x' f

def ev [Fintype ι] (a : Finset ι → R) (t : ι → R) : R := ∑ J, a J * ∏ i ∈ J, t i

def shift [Fintype ι] [DecidableEq ι] (a : Finset ι → R) (t : ι → R) (J : Finset ι) : R :=
  ∑ J' ∈ Jᶜ.powerset, a (J ∪ J') * ∏ i ∈ J', t i

noncomputable def slope [Fintype ι] [DecidableEq ι] (a : Finset ι → R) (t : ι → R) (J : Finset ι) : R :=
  Ring.inverse (ev a t) * shift a t J

def part [DecidableEq ι] (f : κ → ι) (a : Finset ι → R) (J : Finset κ) : R := a (J.image f)

def br [DecidableEq ι] (a : Finset ι → R) (i j : ι) : R := a {i, j} - a {i} * a {j}

def tripleBracket [DecidableEq ι] (a : Finset ι → R) (i j k : ι) : R :=
  a {i, j, k} - a {i} * a {j, k} - a {j} * a {i, k} - a {k} * a {i, j} + 2 * a {i} * a {j} * a {k}

def disc [DecidableEq ι] (a : Finset ι → R) (i j k : ι) : R := tripleBracket a i j k ^ 2 + 4 * br a i j * br a j k * br a i k

def Connected [DecidableEq ι] (a : Finset ι → R) : Prop :=
  ∀ X : Finset ι, (∀ J, a J = a (J ∩ X) * a (J \ X)) → ∀ i ∈ X, ∀ j, j ∈ X

noncomputable def matrixResolventSlope [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) (t : ι → R) : Matrix ι ι R :=
  G * (1 + diagonal t * G)⁻¹

def dagger (c : ι → ι) (G : Matrix ι ι R) : Matrix ι ι R := of fun a b => -G (c b) (c a)

def wedge (c : ι → ι) (x y : ι → R) : Matrix ι ι R := of fun a b => x a * y (c b) - y a * x (c b)

def gauge (d : ι → K) (G : Matrix ι ι K) : Matrix ι ι K := of fun a b => d a * G a b / d b

def Irred (G : Matrix ι ι R) : Prop := ∀ X : Set ι, X.Nonempty → Xᶜ.Nonempty → ∃ a ∈ X, ∃ b ∉ X, G a b ≠ 0

def Thin (G : Matrix ι ι R) (X : Set ι) : Prop := ∀ a ∈ X, ∀ a' ∈ X, ∀ b ∉ X, ∀ b' ∉ X, G a b * G a' b' = G a b' * G a' b

structure Rigid (G : Matrix ι ι R) : Prop where
  four : 4 ≤ Nat.card ι
  no_cut : ∀ X : Set ι, X.Nontrivial → Xᶜ.Nontrivial → ¬ Thin G X

def Pushes [Fintype ι] [DecidableEq κ] (π : ι → κ) (G : Matrix ι ι R) (g : Matrix κ κ R) : Prop :=
  ∀ a q, ∑ b with π b = q, G a b = g (π a) q

abbrev Pair (ι R : Type) : Type := Bool → Matrix ι ι R

def ents (G : Pair ι R) (x : Bool × ι × ι) : R := G x.1 x.2.1 x.2.2

def polys [DecidableEq ι] (G : Pair ι R) (x : Bool × Finset ι) : R := pminor (G x.1) x.2

def diff (G : Pair ι R) : Matrix ι ι R := G false - G true

def Equivalent (G H : Pair ι K) : Prop :=
  ∃ d : ι → K, (∀ i, d i ≠ 0) ∧ ((∀ e, H e = gauge d (G e)) ∨ ∀ e, H e = gauge d (G e)ᵀ)

def enough (r : ℕ) : ℕ := 1000 * (r + 1)

variable [Fintype ι] [DecidableEq ι]

structure SkewPair (c : ι → ι) (r : ℕ) (G : Pair ι K) : Prop where
  skew : ∀ e, IsSkew c (G e)
  rank : (diff G).rank ≤ r

structure IsUniv (c : ι → ι) (r : ℕ) (G : Pair ι K) : Prop extends SkewPair c r G where
  spec : ∀ H : Pair ι K, SkewPair c r H → Spec (ents G) (ents H)

def Full (c : ι → ι) (r : ℕ) (a : Bool × Finset ι → K) : Prop := ∀ H : Pair ι K, SkewPair c r H → Spec a (polys H)

def InC (r : ℕ) (a : Bool × Finset ι → R) : Prop :=
  ∀ f : MvPolynomial (Bool × Finset ι) ℤ,
    (∀ (k : Type) [Field k] (G : Pair ι k), (diff G).rank ≤ r → MvPolynomial.aeval (polys G) f = 0) → MvPolynomial.aeval a f = 0

structure General (r : ℕ) (H : Pair ι K) : Prop where
  rigid : ∀ e, Rigid (H e)
  rank_le : (diff H).rank ≤ r
  spec : ∃ (k B : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : Uncountable k) (_ : Fintype B)
      (c : B → B) (π : ι → B) (I : Finset B) (H₀ : Pair ι k),
    (2 : k) ≠ 0 ∧ Function.Involutive c ∧ Function.Surjective π ∧ (∀ i ∈ I, c i = i) ∧ enough r ≤ I.card ∧
    (∀ C : Matrix B B k, IsSkew c C → Spec (ents H) (ents fun e => H₀ e + C.submatrix π π)) ∧
    ∀ X ⊆ I, X.card = r → ∃ a b : Fin r → ι, (∀ i, π (a i) ∈ X ∧ π (b i) ∈ X) ∧ ((diff H₀).submatrix a b).det ≠ 0

end ArtinSoluble.G
