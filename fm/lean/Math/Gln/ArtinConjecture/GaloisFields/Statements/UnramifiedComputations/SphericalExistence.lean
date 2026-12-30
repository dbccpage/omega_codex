import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertWeight
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence

def SphAtEx : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : ArtinGalois.EllipticWhittakerLocal.Glob F k) (Q : ArtinGalois.EllipticWhittakerLocal.QL G) (m : ℕ) (σ : LocalCorrespondence.Irr Q.x (m + 1)) (t : Q.x.G (m + 1)),
  σ.Generic →
  (∃ a : σ.V, a ≠ 0 ∧ ∀ u : Q.x.G (m + 1), (∀ i j, ‖u.val i j‖ ≤ 1) →
    (∀ i j, ‖(u⁻¹ : Q.x.G (m + 1)).val i j‖ ≤ 1) → σ.π u a = a) →
  t.val.IsDiag →
  (∀ i j : Fin (m + 1), j.val = i.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.Dx.ψ (t.val i i * (t.val j j)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ (Q.x.q : ℝ) ∧ Q.Dx.ψ (t.val i i * (t.val j j)⁻¹ * y) ≠ 1) →
  ∃ W, ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.SphAt Q σ t W

def I4b : Prop := SphAtEx → ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I4

end ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence
