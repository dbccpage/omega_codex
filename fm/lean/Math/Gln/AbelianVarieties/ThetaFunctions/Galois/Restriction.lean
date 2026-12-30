import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Galois.PowerFixes
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five
variable {p : Fin 6 → ℂ × ℂ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem exists_galois_restriction_ringAut (e : Qb →+* ℂ) {K : Fld} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : Gal K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ Qb := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb
  let _ : Algebra Qb ℂ := e.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : Qb →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' Qb x) := fun x =>
    (ψ.restrictNormal_commutes Qb x).symm
  exact ⟨⟨(ψ.restrictNormal' Qb).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem ringAut_comp_embedding_eq_of_fixed (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M Qb)) = e.comp (algebraMap M Qb) :=
  RingHom.ext fun z => hσ z z.2

end TorusPolarisation.T
