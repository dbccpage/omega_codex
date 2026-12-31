import Gln.GaussianModel.Cohomology.GenericBundles.KoszulPieces
import Gln.GaussianModel.Cohomology.Formula.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

namespace GaussianCohomology.Angles

open Formula GaussianFoundations GaussianFoundations.Laurent Matrix

structure Resolution (k : Type) [CommRing k] (r L : ℕ) where
  ι : ℕ → Type
  [fintype (n : ℕ) : Fintype (ι n)]
  finite : ∃ N, ∀ n ≥ N, IsEmpty (ι n)
  twist {n : ℕ} : ι n → ℕ
  twist_le {n : ℕ} (a : ι n) : twist a ≤ L
  d (n : ℕ) : Matrix (ι (n + 1)) (ι n) (MvPolynomial (Fin (r + 1)) k)
  homogeneous (n : ℕ) (a : ι (n + 1)) (b : ι n) : (d n a b).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (twist b - twist a)
  sq (n : ℕ) : d (n + 1) * d n = 0
  exact (n : ℕ) (u : ι (n + 1) → MvPolynomial (Fin (r + 1)) k) : u ᵥ* d n = 0 → ∀ i, ∃ (m : ℕ) (w : _), w ᵥ* d (n + 1) = (.X i ^ m : MvPolynomial (Fin (r + 1)) k) • u

attribute [instance] Resolution.fintype

variable {k R : Type} [CommRing k] {r L : ℕ}

def Resolution.value [Ring R] [Algebra k R] (F : Resolution k r L) (v : ℕ → R) (poly : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) (n : ℕ) :
    Matrix (F.ι (n + 1)) (F.ι n) R := .of fun a b => v (F.twist a) * poly (F.d n a b)

structure IsWindow [Ring R] (L : ℕ) (v : ℕ → R) (x : Fin (r + 1) → R) : Prop where
  idem : OrthogonalIdempotents v
  zero {t : ℕ} : L < t → v t = 0
  next (t : ℕ) (i : Fin (r + 1)) : v t * x i = x i * v (t + 1)
  first (i : Fin (r + 1)) : x i * v 0 = 0
  commute (i j : Fin (r + 1)) : Commute (x i) (x j)

variable [OpField R] [Algebra k R]

variable (k R r L) in
structure GenericBundleRepresentationTester where
  {J : Type}
  [finite : Finite J]
  z : J → R
  S : Set Site
  (pos neg : R)
  rep : IsRep S z pos neg
  v : ℕ → R
  poly : MvPolynomial (Fin (r + 1)) k →ₐ[k] R
  arrows : IsWindow L v (poly <| .X ·)
  v_mem (t : ℕ) : v t ∈ Subring.closure (.range z)
  poly_mem (i : Fin (r + 1)) : poly (.X i) ∈ Subring.closure (.range z)
  e : ℕ → R
  x : Fin (r + 1) → R
  homs : IsWindow L e x
  commute_e (j : J) (a : ℕ) : Commute (z j) (e a)
  commute_x (j : J) (i : Fin (r + 1)) : Commute (z j) (x i)
  (down up : ℕ → R)
  v_down (t a : ℕ) : v t * down a = down a * v (t + a)
  e_down (a : ℕ) : e a * down a = down a
  down_e (a : ℕ) : down a * e 0 = down a
  poly_down (i : Fin (r + 1)) (a : ℕ) : poly (.X i) * down a = down a * poly (.X i)
  x_down (i : Fin (r + 1)) (a : ℕ) : x i * down (a + 1) = down a * poly (.X i)
  down_up {t a : ℕ} : t + a ≤ L → v t * down a * up a = v t * e a
  up_down {t a : ℕ} : t + a ≤ L → up a * v t * down a = v (t + a) * e 0
  lies_e (a : ℕ) : Lies S (e a)
  lies_x (i : Fin (r + 1)) : Lies S (x i)
  lies_down (a : ℕ) : Lies S (down a)
  lies_up (a : ℕ) : Lies S (up a)
  hilbert : Polynomial ℝ
  natDegree_le : hilbert.natDegree ≤ r
  coeff_pos : 0 < hilbert.coeff r
  rank_e {t a : ℕ} : t ≤ L → a ≤ L → ‖v t * e a‖ = hilbert.eval (t + a : ℝ)
  rank_add (t : ℕ) : ‖v t * pos‖ + ‖v t * neg‖ = ‖v t * e 1‖
  exact (F : Resolution k r L) (n : ℕ) (u : F.ι (n + 1) → R) : (∀ a, u a * v (F.twist a) = u a) → u ᵥ* F.value v poly n = 0 →
    ∃ w, w ᵥ* F.value v poly (n + 1) = u
  moderate (F : Resolution k r L) (b : F.ι 0) : (∀ a, a = b) → Moderate (words z (lying R Sᶜ)) pos neg 6 0 (R ∙ v (F.twist b)) (⨆ a, R ∙ F.value v poly 0 a b)
  regular : ∃ C : ℝ, 0 ≤ C ∧ ∀ {U V : Submodule R R} {p q : R} {M ε : ℝ}, 0 ≤ ε → IsFormula (words z (lying R Sᶜ)) U V → Presents U V p q →
    Moderate (words z (lying R Sᶜ)) pos neg M ε U V → ‖p * e 1 * q‖ ≤ ‖p * pos * q‖ + ‖p * neg * q‖ + ε →
    ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [Unique γ] {ρ : Fin (r + 1) → Matrix α β ℤ} {τ : Fin (r + 1) → Matrix β γ ℤ}, IsPiece ρ τ → ∀ L' ≤ L,
      (∀ a, a + 2 ≤ L' → mrank (linear ρ fun i => p * (e a * x i) * q) + ‖p * e (a + 2) * q‖ ≤ Fintype.card β * ‖p * e (a + 1) * q‖ + ε) →
    ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ] {φ : Fin (r + 1) → Matrix ι κ ℤ} {ψ : Fin (r + 1) → Matrix κ μ ℤ}, IsPiece φ ψ → ∀ a, a + 2 ≤ L' →
      Fintype.card κ * ‖p * e (a + 1) * q‖ ≤ mrank (linear φ fun i => p * (e a * x i) * q) + mrank (linear ψ fun i => p * (e (a + 1) * x i) * q) +
        C * (Fintype.card α + 2 * Fintype.card β + 1) ^ L * (Fintype.card ι + Fintype.card κ + Fintype.card μ) * ε

attribute [instance] GenericBundleRepresentationTester.finite

end GaussianCohomology.Angles
