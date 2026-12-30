import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
open LocalCorrespondence
namespace ArtinGaloisProofs.bddN

theorem exPhi (x : LocalCorrespondence.LF) : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨m, d, -⟩ := WeilDeligneTheory.weil.phi M.pt
  refine ⟨M.θ.symm ⟨_, m⟩, ?_⟩
  rw [← M.deg, MulEquiv.apply_symm_apply]
  exact d

end ArtinGaloisProofs.bddN
