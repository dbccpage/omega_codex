import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Five
open scoped DualNumber Polynomial
variable {K F : Fld}
section Neron

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsExp {X : AbVar F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ AdditiveValuedPoints X σ) : Prop where
  surj : Function.Surjective u
  hol : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).mor ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).mor V s) {z | ⊤ ≤ (u z).mor ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).mor ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).mor U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end Neron

variable [NumberField F]
end ThetaGeometricPoints
