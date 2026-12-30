import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Subcover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.FontainePeriod
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Logarithm
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]
open P.Phase hiding Rad ppow
open P.LubinTateResidues
variable [IsUltrametricDist Ω] [CompleteSpace Ω] {U : Unr p f K₀} {L : P.Cover B f κ} {C : Rec.Cover p K₀ Unit} {n : ℕ} (D : Bridge U C L n) (h : ℕ)

theorem Bridge.norm_per (ind : C.IsInd f U.r fun _ => 1) (z : P.Roots p) :
    ‖p ^ (n / f) * C.per z D.ξ (U.e n)‖ * (p : ℝ)⁻¹ ^ (1 / (p - 1 : ℝ) - 1 / (p ^ f - 1 : ℝ)) = 1 := by
  refine LubinTateCoverComparison.norm_per ind (U.r_e n) D.base ?_ z
  rw [← L.norm_ξ, ← D.norm_c, D.T_eq, D.x_ξ]
  exact congrArg (· ^ _) (by simpa [Y_apply] using norm_Y (B := B) (f := f) (n := n) 0 (L.c L.ξ))

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
