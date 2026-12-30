import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.EquivarianceStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.KernelDimensionBound
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sourceRankBound_holds : SourceRankBound := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  have hLo := hS.1
  obtain ⟨Pz, hmon, hmap, -⟩ := hLo.ir
  have hne : minpoly ℚ_[l] θ ≠ 0 := by rw [← hmap]; exact (hmon.map _).ne_zero
  have hint : IsIntegral ℚ_[l] θ := by
    by_contra h
    exact hne (minpoly.eq_zero h)
  have hup := PadicSections.G.RankBoundBaseChange.up_gen (L := ℂ_[l])
    (epsilon fun N : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, φ (T.b v) = T.b (N *ᵥ v))
    (minpoly ℚ_[l] θ) (minpoly.irreducible hint) θ (minpoly.aeval ℚ_[l] θ)
  have hrk := hLo.rk
  refine le_trans hup ?_
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ hrk

end PadicSections.G.LocalCurveModels
