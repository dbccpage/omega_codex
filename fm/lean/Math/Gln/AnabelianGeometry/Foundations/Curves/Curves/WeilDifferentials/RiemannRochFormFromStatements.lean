import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.ResidueStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.FormsResiduesStatements

namespace PadicSections
namespace K

open B

theorem riemannRoch_form_of_weilDifferential (h3 : WeilDifferentialDimension.{0}) (h7b : WeilDifferentialSerreDuality.{0}) (h2 : ResidueSumWeilDifferential.{0}) :
    PadicSections.V.CanonicalRiemannRochOfResidues := by
  intro hB _ hE hFD hS k F _ _ _ _ hF g hg
  obtain ⟨_, b1, b2, b3, b4, b5, b6⟩ := hB k F hF
  have base : FunctionFieldBasicFacts k F := ⟨b1, b2, b3, b4, b5⟩
  have : Nontrivial (KaehlerDifferential k F) :=
    Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨η, hη⟩ := exists_ne (0 : KaehlerDifferential k F)
  obtain ⟨K, hK⟩ := hFD k F hF η hη
  obtain ⟨ρ, hρ, hρK⟩ := h2 k F base b6 (fun V => Classical.choose (hE k F hF V))
    (fun V => Classical.choose_spec (hE k F hF V))
    (hS k F hF _ (fun V => Classical.choose_spec (hE k F hF V))) η K hK
  have hRR : ∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g := by
    intro D
    obtain ⟨hfd, hdim⟩ := h3 k F base g hg D
    have e := h7b k F base g hg ρ K hρ hρK D hfd
    rw [e] at hdim
    omega
  have hd0 : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
  have e0 := hRR 0
  have eK := hRR K
  rw [sub_zero, hd0] at e0
  rw [sub_self, b3] at eK
  rw [b3] at e0
  refine ⟨K, η, hη, hK, ?_, hRR⟩
  push_cast at e0 eK ⊢
  omega

end K
end PadicSections
