import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.TamePoitouTateDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Restatements
namespace ArtinSoluble.ClassicalResults
open PoitouTate₃ GreenbergWiles₃

theorem invEx : ArtinGalois.Newton.InvEx := fun p _ odd => (brauer_proof p).imp fun _ b => ⟨Glob.isInvSystem b b.counted, fun U _ _ v h =>
  have hv : ALevel p U v := ⟨h.isOpen, .inr odd, h.inj, h.over_p⟩
  Glob.globalDuality b hv (b.counted hv)⟩

theorem shaTwoB : ArtinGalois.Newton.ShaTwoAnnihilatorDuality := by
  intro p _ M M' A _ _ _ ρ ρ' B U ι _ v β odd h d t h1 c
  obtain ⟨inv, b⟩ := brauer_proof p
  have hv : ALevel p U v := ⟨h.isOpen, .inr odd, h.inj, h.over_p⟩
  exact Glob.sha_smul_eq_d1_of_locally_trivial b hv (b.counted hv) d t (b.count hv d.flip (triv_dual d t (out_eps hv))).1 h1

end ArtinSoluble.ClassicalResults
