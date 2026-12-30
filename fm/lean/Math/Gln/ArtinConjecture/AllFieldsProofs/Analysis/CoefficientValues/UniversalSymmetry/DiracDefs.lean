import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]

def HolderFunctions (F : Model 𝔈 K) (h a : ℕ) : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
  {G | ∃ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω ∧ G = algebraMap _ ℂ_[p] ∘ Ω}

def valueSideFunction (P : Par N) (F : Model 𝔈 K) (h : ℕ) (φ : GL (Fin N) K → ℂ_[p]) (w : ℂ_[p]) :
    GL (Fin N) K × GL (Fin N) K → ℂ_[p] :=
  fun k => φ k.1 * (nearCen N F h).indicator (P.hi w) k.2

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
