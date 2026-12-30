import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.PartSteps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix Family Motives Reduction.Fock

section
variable {K : Type} [NormedField K] (ι : ℂ →+* K)

def ThetaIsBounded : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω →
    0 < thetaSup ι Ω ∧ (∀ x, thetaAbs ι Ω x ≤ thetaSup ι Ω) ∧
      ∃ n : Fin (g + g) → ℤ, thetaAbs ι Ω ((6⁻¹ : ℚ) • (Int.cast ∘ n)) = thetaSup ι Ω

def GoodReductionTestOnNineTorsion₂ : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω →
    (∀ x y : Fin (g + g) → ℤ, ∃ n : Fin (g + g) → ℤ, thetaAbs ι Ω ((9⁻¹ : ℚ) • (Int.cast ∘ y)) ≤
      thetaAbs ι Ω ((9⁻¹ : ℚ) • (Int.cast ∘ x) + (3⁻¹ : ℚ) • (Int.cast ∘ n))) → GoodReduction ι Ω

def GoodReductionOfConjugate : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ) (σ : ℂ ≃+* ℂ), IsPeriodMatrix Ω → IsPeriodMatrix Ω' →
    (∀ z, ‖ι (σ z)‖ = ‖ι z‖) → IsConjugate σ Ω Ω' → (GoodReduction ι Ω ↔ GoodReduction ι Ω')

def GoodReductionOfQuotient : Prop :=
  ∀ (g g' : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin g') (Fin g') ℂ) α, IsPeriodMatrix Ω →
    IsPeriodMatrix Ω' → Reduction.Rosati.IsRationalHom Ω Ω' α → α.mulVec.Surjective →
    GoodReduction ι Ω → GoodReduction ι Ω'

structure IsNeronWeight {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (N : (Fin (g + g) → ℝ) → ℝ) : Prop where
  pos : ∀ x, 0 < N x
  toReal_eq : ∀ x, N (toReal x) = 1
  parallelogram : ∀ x y, N (x + y) * N (x - y) = N x ^ 2 * N y ^ 2
  norm_le : ∀ a x, ‖ι (weylTheta Ω a x)‖ ≤ thetaSup ι Ω * N x
  exists_norm_eq : ∀ m : ℕ, 1 < m → ‖(m : K)‖ = 1 → ∀ a x, ∃ n : Fin (g + g) → ℤ,
    ‖ι (weylTheta Ω (a + (m⁻¹ : ℚ) • (Int.cast ∘ n)) x)‖ = thetaSup ι Ω * N x
  maximum : ∀ (k D m : ℕ), D ≠ 0 → k * (2 * D) ^ 2 < m ^ 2 → 1 < m → ‖(m : K)‖ = 1 →
    ∀ f ∈ sections Ω (k • riemannForm ℚ g), IsInvariant (k • riemannForm ℚ g) D f →
    ∀ x y, ∃ n : Fin (g + g) → ℤ,
      ‖ι (f x)‖ ≤ ‖ι (f (toReal (y + (D / m ^ 2 : ℚ) • (Int.cast ∘ n))))‖ * N x ^ k

def NeronWeightIsQuadratic : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω → GoodReduction ι Ω →
    IsNeronWeight ι Ω (neronWeight ι Ω)

end

def PartsHaveGoodReduction : Prop :=
  ∀ (ι : ℂ ≃+* ℂ_[2]) (j : PadicAlgCl 2 →+* ℂ) (S : Set (PadicAlgCl 2))
    (V : Type) [AddCommGroup V] [Module (PadicAlgCl 2) V]
    (R : (PadicAlgCl 2 ≃+* PadicAlgCl 2) → Module.End (PadicAlgCl 2) V) (A : Part j S R),
    (∀ c, ι (j c) = (c : ℂ_[2])) → 1 < Module.finrank (PadicAlgCl 2) V →
    (∀ s ∈ localGalois 2, Submodule.span (PadicAlgCl 2) (R '' s) = ⊤) →
    GoodReduction ι.toRingHom A.Ω

end MainClauses.AnabelianReciprocity.ProP.Two
