import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.ProductsOfSections

noncomputable section

open Classical

namespace PadicSections.G.MonomialLinearIndependence

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅ PadicSections.G.IndependentSectionsStatement PadicSections.G.ThetaSectionProducts

theorem linearIndependent_monomials_of_algebraicIndependent {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {h : ℕ} (t : ℕ) {x : Fin h → A}
    (hx : AlgebraicIndependent R x) :
    LinearIndependent R (fun α : Fin h → Fin (t + 1) => ∏ i, x i ^ (α i : ℕ)) := by
  let s : (Fin h → Fin (t + 1)) → (Fin h →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))
  have hs : Function.Injective s := by
    intro a b hab
    funext i
    have := congrArg (fun f : Fin h →₀ ℕ => f i) hab
    exact Fin.ext (by simpa [s] using this)
  have h1 := (MvPolynomial.basisMonomials (Fin h) R).linearIndependent.comp s hs
  rw [MvPolynomial.coe_basisMonomials] at h1
  have h2 := h1.map' (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  have e : (fun α : Fin h → Fin (t + 1) => ∏ i, x i ^ (α i : ℕ)) =
      ⇑(MvPolynomial.aeval x).toLinearMap ∘ (fun s => (MvPolynomial.monomial s) (1 : R)) ∘ s := by
    funext α
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [s]
  rw [e]
  exact h2

end PadicSections.G.MonomialLinearIndependence
