import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open ArtinGalois.EllipticWhittakerLocal

def ThetaUnipotentAverageVanishing : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ArtinGalois.SliceCentralCharacter.ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : ArtinGalois.FieldTowers.Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : ArtinGalois.SliceCentralCharacter.Sys T Tw n gc g κ O) i, ∃ w ∈ Tw.S, ∀ r, 0 < r → r < 2 * n + 1 →
      ∀ h : GL (Fin (2 * n + 1)) (w.adicCompletion k), ∃ s : Finset (RamanujanSelberg.Blk (2 * n + 1) r → w.adicCompletion k),
        s.Nonempty ∧ ∀ y, ∑ x ∈ s, g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h)) = 0

end ArtinGaloisProofs.ThetaSpectralExpansion
