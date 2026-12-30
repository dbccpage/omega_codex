import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.NormalCovering
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.HermitianForms
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.ThomCocycle
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldEmbedding
noncomputable section
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p N : ℕ} [Fact p.Prime] {K Q H V Y 𝒜 : Type} [Field K] [NumberField K] [Group Q] [Group H] [AddCommGroup V] [Module ℝ V] [TopologicalSpace Y]
  {ρ : GeneralLinearOver K N → (Y → ZMod p) → Y → ZMod p}

def IsSphere [StableData p] [Stable p] (R : Representation ℝ H V) (L : Pic p H) : Prop := ∃ (v : (OrientedSphereDiagram.sphSys (ZMod p) R).HasMeans p) (θ : List (H × V) → ZMod p),
  v.fam.Spherical (.const p _ (ZMod p)) L (Module.finrank ℝ V) (fun _ s a => a * θ s) ∧ (∀ s, s.length ≠ Module.finrank ℝ V + 1 → θ s = 0) ∧
    OrientedSphereDiagram.IsThom fun s => θ (s.map (1, ·))

structure IsSpace (D : SystemDiagram p fun _ : SingleObj Q => (tits K N).sys ρ (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) Y)) (w : D.Tot ⥤ SingleObj H) (r : H →* OrientedSphereDiagram.semi K N)
    (α : GeneralLinearOver K N →* Equiv.Perm 𝒜) (ℓ : Y → 𝒜) : Prop where
  gal : ∀ {i j : D.Tot} (φ : i ⟶ j), ∃ σ : K ≃+* K, D.act φ.2 = ArtinAllFields.Cx.vertexEmbeddingMap (σ : K →+* K) ∧ ∀ x, (r (w.map φ)).1 x = φ.1.val.mulVec (σ ∘ x)
  base : ∀ {i j : SingleObj Q} (φ : i ⟶ j), ∃ m : Y → Y, Continuous m ∧ ∀ a y, D.map φ a y = a (m y)
  fibre : ∀ γ, ∃ m : Y → Y, Continuous m ∧ (∀ a y, ρ γ a y = a (m y)) ∧ ∀ y, α γ (ℓ (m y)) = ℓ y
  lc : IsLocallyConstant ℓ
  compact : ∀ y, IsCompact (ℓ ⁻¹' {ℓ y})
  neat : ∀ y, IsNeat (stab α [ℓ y])
  cocpt : ∃ A : Finset 𝒜, ∀ y, ∃ γ, α γ (ℓ y) ∈ A

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
