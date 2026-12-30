import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def HeckeGammaLocalLanglands : Prop := ∀ (π : Form) (η : AutomorphicRepresentationsGL.Hecke π.K) (k : (π.K →+* ℂ) → ℤ), π.IsHecke η k →
  ∀ w : RamanujanSelberg.Pl π.K, ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (V V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n) (Φ : (LocalCorrespondence.lf w).W)
    (ψ : AddChar (LocalCorrespondence.lf w).K Circle), LocalCorrespondence.IsLocalLanglandsData a ε r ∧
    (∀ u, (V.ρ u).det = ((Form.FC.unit η π.x).loc w (a (LocalCorrespondence.lf w) u) : ℂ)) ∧ V.IsDual V' ∧ LocalCorrespondence.LF.deg Φ = -1 ∧
    IsStdPsi w ψ ∧ ∀ s, π.gamma w s =
      V.eps ε Φ ψ (s + π.x) * V.WeilDeligneLFactorInv Φ (s + π.x) / V'.WeilDeligneLFactorInv Φ (1 - (s + π.x))

end ArtinAllFieldsProofs.Z.G
