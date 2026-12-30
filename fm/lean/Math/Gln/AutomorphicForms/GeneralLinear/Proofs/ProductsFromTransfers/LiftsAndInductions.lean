import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SolubleExtensions
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsAndInductions
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions

theorem main : SolubleTowerLemmas.SolubleExtensionInduction → WhittakerExponentBound.DegreeOneExtensionIsGalois → WhittakerExponentBound.ReachPrimeDegreeExtension → SolubleTowerLemmas.WeakLiftsDegreeOne → SphericalVectors.St_hI1 → WeakTransferTowers.St_hLI → WeakTransferTowers.WeakLiftsCompose → WeakTransferTowers.WeakInductionsCompose → ProductsFromTransfers.St_hLI := by
  intro hS hgal hrch hL1 hI1 hLI hgL hgI fA fL k L _ _ _ _ _ _ hR hs
  refine hS k (fun K _ _ _ => Reach K ∧ HasL k K ∧ HasWeakInductions k K) ?_ ?_ L hs
  · intro K _ _ _ h1
    have : IsGalois k K := hgal k K h1
    exact ⟨hrch k K (Or.inl h1) hR, hL1 k K h1, hI1 k K h1⟩
  · intro k1 K _ _ _ _ _ _ _ _ _ hp ⟨hr, hl, hi⟩
    have h := hLI fA fL k1 K hr hp
    exact ⟨hrch k1 K (Or.inr hp) hr, hgL k k1 K hl h.1, hgI k k1 K hi h.2⟩

end GeneralLinearForms.Proofs₂.LiftsAndInductions
