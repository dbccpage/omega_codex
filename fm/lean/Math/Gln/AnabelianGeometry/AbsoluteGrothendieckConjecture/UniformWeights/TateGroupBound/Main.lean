import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.Thickness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.Count

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tate_group_bound : Sig_Cut p := by
  intro G _ _ _ _ _ _ U x _ hI hFox hx
  obtain ⟨-, ch, hlc, -, hker⟩ := hI
  obtain ⟨d, a, ρ, hD, hF, h3⟩ := hFox
  let χ : G → ZMod p := fun y => Multiplicative.toAdd (ch ⟨y, Subgroup.mem_top y⟩)
  have hU : ∀ y, y ∈ U ↔ χ y = 0 := fun y => (hker ⟨y, Subgroup.mem_top y⟩).trans toAdd_eq_zero.symm
  have hc : isCharacterWithKernel₂ p U x χ := ⟨fun y z => by
    show Multiplicative.toAdd (ch (⟨y, Subgroup.mem_top y⟩ * ⟨z, Subgroup.mem_top z⟩)) = _
    rw [map_mul, toAdd_mul], hU, fun h => hx ((hU x).2 h)⟩
  have hχ : IsLocallyConstant χ := by
    have h1 : IsLocallyConstant (fun y : G => ch ⟨y, Subgroup.mem_top y⟩) :=
      hlc.comp_continuous (continuous_id.subtype_mk _)
    exact h1.comp Multiplicative.toAdd
  have hUo : IsOpen (U : Set G) := by
    have : (U : Set G) = {y | χ y = 0} := Set.ext hU
    rw [this]; exact hχ.isOpen_fiber 0
  exact ⟨tateVanishingClass p U x, tateVanishingClass_thick hc hUo a ρ hD hF h3, tate_group_count hc hUo hD hF⟩

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
