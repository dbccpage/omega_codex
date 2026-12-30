import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.InitialFormSlopes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingDecompositionMap
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem j_comp (B : L.Base p) (g : 𝔾 p) :
    B.j.comp (toAbsoluteGalois p g).toAlgHom.toRingHom = B.toZ.emb (toAbsoluteGalois p g) := by
  rw [B.j_eq]
  refine RingHom.ext fun x => ?_
  show B.toZ.emb 1 (toAbsoluteGalois p g x) = _
  rw [← B.toZ.emb_mul, one_mul]

theorem toAbsoluteGalois_decomposition_base (B : L.Base p) (g : 𝔾 p) (s : PadicAbsoluteGaloisGroup₂ p) :
    toAbsoluteGalois p (B.dec g s) = B.toZ.loc (toAbsoluteGalois p g) s := by
  rw [L.Base.dec_apply, B.dec₀_eq, map_mul, map_mul, map_inv]
  conv_rhs => rw [← one_mul (toAbsoluteGalois p g), B.toZ.loc_mul_left]
  congr 2
  exact toAbsGaloisRat_ofAbsGaloisRat _

end ArtinAllFieldsProofs.EmbeddingDecompositionMap
