import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LubinTatePeriod
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]

theorem norm_per {C : Rec.Cover p K₀ Unit} {r} (h : C.IsInd f r fun _ => 1) {τ ξ} {n : ℕ} (hr : r τ = n % f) (hξ : C.IsBase (fun _ => τ) ξ)
    (hn : ‖C.D.T ξ () (ppow p n)‖ ^ (p ^ f - 1) = (p : ℝ)⁻¹ ^ p ^ f) (z : P.Roots p) :
    ‖p ^ (n / f) * C.per z ξ τ‖ * (p : ℝ)⁻¹ ^ (1 / (p - 1 : ℝ) - 1 / (p ^ f - 1 : ℝ)) = 1 :=
  LubinTatePeriod.norm_per h hr (by simpa using hξ.zeros.zero () 1) hn z

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
