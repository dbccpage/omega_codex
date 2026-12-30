import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.CorollaryReduction
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ComponentPullback.Pullback
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem cor_good : ST.cor_good (p := p) :=
  fun _ _ _ _ _ _ _ _ _ _ _ hG hE _ _ _ _ _ _ _ _ _ _ _ _ _ _ hZ _ hN ⟨_, h0, hV, ht⟩ hf hh inj n =>
    ArtinAllFieldsProofs.DensePullback.good hG hE hZ hN h0 hV ht hf hh inj n

end ArtinAllFieldsProofs.CrystallinePath
