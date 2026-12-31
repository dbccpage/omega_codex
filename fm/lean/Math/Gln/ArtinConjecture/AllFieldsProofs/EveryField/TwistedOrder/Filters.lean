import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC Filter
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem eventually_mods_of_vis {W Z T₀ : F.Lev} {P : F.Lev → Prop}
    (common : ∀ S', Z.DeepLE S' → ∃ T₁, Z.DeepLE T₁ ∧ IsVisibleExtension W.set W.set S' T₁ ∧ IsVisibleExtension W.set W.set T₀ T₁)
    (hP : ∀ T, IsVisibleExtension W.set W.set T₀ T → P T) : ∀ᶠ T in mods W Z, P T := by
  intro S' hS'
  obtain ⟨T₁, d, v₁, v₂⟩ := common S' hS'
  exact ⟨T₁, d, v₁, fun T v => hP T (v₂.trans v)⟩

variable {B : Base p} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}

theorem often_of_base {W Z : F.Lev} {Q P : ∀ T, Retr 𝒯 W T → Prop}
    (base : ∀ᶠ T in mods W Z, ∃ r₀ : CyclotomicRetraction 𝒯 W Z T, Q T r₀.1)
    (spread : ∀ᶠ T in mods W Z, ∀ r₀ : CyclotomicRetraction 𝒯 W Z T, Q T r₀.1 → ∀ᶠ r : CyclotomicRetraction 𝒯 W Z T in residual _, P T r.1) :
    Often 𝒯 W Z P :=
  (base.and spread).mono fun _ ⟨⟨r₀, h₀⟩, s⟩ => s r₀ h₀

end ArtinAllFieldsProofs.RetractionTameTwist
