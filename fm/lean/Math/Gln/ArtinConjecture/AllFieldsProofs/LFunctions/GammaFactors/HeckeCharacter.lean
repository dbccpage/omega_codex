import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.HeckeCharacterStatement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.InvarianceOfFactors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsLemmas.HeckeCharacterGammaFactor
open ArtinSoluble ArtinSoluble.Z

theorem gamma_witness (π : Form) (w : RamanujanSelberg.Pl π.K) : ∃ a ε r V V' Φ ψ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧
    π.IsPar w V ∧ V.IsDual V' ∧ LocalCorrespondence.LF.deg Φ = -1 ∧ IsStdPsi w ψ ∧
    ∀ s : ℂ, π.gamma w s = V.eps ε Φ ψ (s + π.x) * V.WeilDeligneLFactorInv Φ (s + π.x) / V'.WeilDeligneLFactorInv Φ (1 - (s + π.x)) := by
  obtain ⟨a, ε, r, L⟩ := Form.FC.llc.2.2.1
  obtain ⟨V, hV⟩ := π.exists_isPar w
  obtain ⟨V', hV'⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_dual V
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  exact Classical.epsilon_spec (p := fun γ : ℂ → ℂ => ∃ a ε r V V' Φ ψ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧
      π.IsPar w V ∧ V.IsDual V' ∧ LocalCorrespondence.LF.deg Φ = -1 ∧ IsStdPsi w ψ ∧
      ∀ s : ℂ, γ s = V.eps ε Φ ψ (s + π.x) * V.WeilDeligneLFactorInv Φ (s + π.x) / V'.WeilDeligneLFactorInv Φ (1 - (s + π.x)))
    ⟨_, a, ε, r, V, V', Φ, _, L, hV, hV', hΦ, ArtinSoluble.X.D10.FactorInvariance.std w, fun _ => rfl⟩

end ArtinAllFieldsLemmas.HeckeCharacterGammaFactor

namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

theorem heckeGammaLocalLanglands_holds : ArtinAllFieldsProofs.Z.G.HeckeGammaLocalLanglands := by
  unfold ArtinAllFieldsProofs.Z.G.HeckeGammaLocalLanglands
  intro π η k h w
  obtain ⟨a, ε, r, V, V', Φ, ψ, L, hV, hV', hΦ, hψ, hs⟩ :=
    ArtinAllFieldsLemmas.HeckeCharacterGammaFactor.gamma_witness π w
  refine ⟨a, ε, r, V, V', Φ, ψ, L, fun u => ?_, hV', hΦ, hψ, hs⟩
  rw [(h.par L.1 hV).2 u, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, h.rank, pow_one]

end ArtinAllFieldsProofs.Z.G
