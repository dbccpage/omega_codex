import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentDimension
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentDimension.PointExistence
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentDimension.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentDimension.UniversalMap
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentDimension.CoefficientRing
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentDimension.RankComputation
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.PointLift
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Comparison
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Crystalline
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Ring
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem comp_dim : ST.comp_dim (p := p) := by
  intro C w 𝒦 _ E X ρ hX
  have hfdE : FiniteDimensional ℚ_[p] E := X.fd
  obtain ⟨k, P, j, hb⟩ := componentExistence_comparison 𝒦 inferInstance
  obtain ⟨h, hh⟩ := componentExistence_crystalline C w 𝒦 k P j inferInstance hb
  obtain ⟨x⟩ := componentDimension_exists_point 𝒦 (hodge C w) X ρ hX
  obtain ⟨E₀, hE₀, hR⟩ := componentExistence_ring C w 𝒦 k P j h inferInstance hb hh (toL (pt ρ x)) (hX.crys x) (pt_liftQ 𝒦 ρ hX.lift x)
  obtain ⟨E₀', hE₀', hK⟩ := componentDimension_coefficientRing C w 𝒦 k P j h inferInstance hb hh (componentDimension_rank C w 𝒦 k P j h inferInstance hb hh (toL (pt ρ x)) (hX.crys x) (pt_liftQ 𝒦 ρ hX.lift x))
  have := hE₀
  have := hE₀'
  have hfd1 : FiniteDimensional ℚ_[p] (E ⊔ (E₀ ⊔ E₀') : PField p) := inferInstance
  obtain ⟨X₁, ρ₁, hX₁, hd₁⟩ := componentDimension_baseChange 𝒦 (hodge C w) X ρ hX (E ⊔ (E₀ ⊔ E₀')) le_sup_left hfd1
  obtain ⟨kr⟩ := hR (E ⊔ (E₀ ⊔ E₀')) (le_sup_left.trans le_sup_right) hfd1
  obtain ⟨𝔮, h𝔮, hd⟩ := componentKisinQuotient 𝒦 (hodge C w) hfd1 kr X₁ ρ₁ hX₁
  exact (hK _ (le_sup_right.trans le_sup_right) hfd1 kr 𝔮 h𝔮).trans (hd.trans hd₁)

end ArtinAllFieldsProofs.CrystallinePath
