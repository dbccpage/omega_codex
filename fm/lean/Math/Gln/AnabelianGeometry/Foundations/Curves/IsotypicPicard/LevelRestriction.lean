import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.PullbackDivisionCover
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.NormalLevelRestriction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def normalLevelRestrictionHom (𝒯 : T2 K k) (hρ' : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ' g (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T' (𝒯.d g c))
    (N : Subgroup 𝒯.Pg) (hN : N.Normal) (hfx : (fx k 𝒯.ρ' N : Set 𝒯.T') = Fxd 𝒯.ρ' N) :
    ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* (fx k 𝒯.ρ' N ≃ₐ[k] fx k 𝒯.ρ' N) where
  toFun g := FixedFieldRestriction.res 𝒯.d 𝒯.ρ' hρ' N hN hfx g (by have := g.2; simpa [Sab] using this)
  map_one' := by ext z; simp [FixedFieldRestriction.res_apply]
  map_mul' := by
    intro g h; ext z
    simp only [FixedFieldRestriction.res_apply, AlgEquiv.mul_apply, Subgroup.coe_mul, map_mul]
    rfl

theorem normalLevelRestrictionHom_apply (𝒯 : T2 K k) (hρ' : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ' g (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T' (𝒯.d g c))
    (N : Subgroup 𝒯.Pg) (hN : N.Normal) (hfx : (fx k 𝒯.ρ' N : Set 𝒯.T') = Fxd 𝒯.ρ' N)
    (g : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) (z : fx k 𝒯.ρ' N) :
    ((normalLevelRestrictionHom 𝒯 hρ' N hN hfx g z : fx k 𝒯.ρ' N) : 𝒯.T') = 𝒯.ρ' g z := rfl

theorem levelFixedField_anti (𝒯 : T2 K k) {N₁ N₂ : Subgroup 𝒯.Pg} (h : N₁ ≤ N₂) : fx k 𝒯.ρ' N₂ ≤ fx k 𝒯.ρ' N₁ := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  exact IntermediateField.subset_adjoin _ _ (fun g hg => hx g (h hg))

end A

end PadicSections.G.Mv
