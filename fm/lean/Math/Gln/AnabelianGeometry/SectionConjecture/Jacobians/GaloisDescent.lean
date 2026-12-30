import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.WeilRestriction.AffineNeighbourhood
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.WeilRestriction.SemilinearQuotient
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.WeilRestriction.GaloisDescent
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.SemilinearAction₂
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms

def zero {K : Type} [Field K] (A : AbelianVariety K) : Spec (.of K) ⟶ A.X.left := (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X).left

theorem galois_descent {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (A : AbelianVariety L)
    (ρ : Gal(L/K) → (A.X.left ⟶ A.X.left)) (one : ρ 1 = 𝟙 _) (mul : ∀ σ τ, ρ (σ * τ) = ρ σ ≫ ρ τ)
    (comm : ∀ σ, ρ σ ≫ A.X.hom = A.X.hom ≫ spec (σ : L →+* L)) (orig : ∀ σ, zero A ≫ ρ σ = spec (σ : L →+* L) ≫ zero A) :
    ∃ (A₀ : AbelianVariety K) (q : A.X.left ⟶ A₀.X.left), IsBaseChange (algebraMap K L) A₀.X A.X q ∧ ∀ σ, ρ σ ≫ q = q := by
  obtain ⟨N, ν, q, rq, hq⟩ := AbelianMotives.ClassicalResults₂.WeilRes.quotient K L _ A.X.hom ρ inferInstance
    (AbelianMotives.ClassicalResults₂.WeilRes.affine L { X := A.X }) ⟨one, mul, comm⟩
  obtain ⟨B, e, he, add⟩ := AbelianMotives.ClassicalResults₂.WeilRes.descend K L { X := A.X } N ν q hq fun σ => by
    change spec (σ : L →+* L) ≫ zero A ≫ q = zero A ≫ q
    rw [← Category.assoc, ← orig, Category.assoc, rq]
  refine ⟨{ X := B.X }, q ≫ e, ⟨he, fun T x y x' y' hx hy => add T.left T.hom _ x y x' y' hx hy⟩, fun σ => ?_⟩
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) (rq σ))

end SectionsAndComplements.Jac.SemilinearAction₂
