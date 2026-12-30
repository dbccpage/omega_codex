import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.VanishingOnGroup
namespace PadicSections.G
open PadicSections.G.VanishingOnGroup
theorem groupRingLogarithm_exists : PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius.G1 := by
  intro l _ O _ _ si hU Γ T _ _ _ m n hT
  obtain ⟨γ, hγ⟩ := exG hU hT
  exact ⟨γ, hγ, fun u v hu hv => ⟨g_mul hU hT hγ hu hv, g_mem hU hT hγ hu⟩⟩
end PadicSections.G
