import Gln.AutomorphicForms.GeneralLinear.SmoothVectors.Statement
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Reduction

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem sie (hb : St_bas) (hl : AllIdeleLogNormProperties) : SmoothVectors₃.SiegelSetReduction := by
  intro k _ _ _ n
  obtain ⟨K, hK, h⟩ := RamanujanBound.Cusp.reduction n k
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have e (t : ℝ) : zr k (Module.finrank ℚ k * t) = RamanujanBound.Cusp.dilate k t := Units.ext ((hb k).ext _ _
    (by rw [((hl k).zr _).2.1, mul_div_cancel_left₀ _ d.ne']; exact (RamanujanBound.Cusp.arch_dilate t).symm)
    fun v => by rw [((hl k).zr _).2.2]; exact (RamanujanBound.Cusp.ev_dilate v t).symm)
  refine ⟨K, 0, hK, fun g => ?_⟩
  obtain ⟨γ, t, a, c, hc, rfl⟩ := h g
  refine ⟨γ⁻¹, fun i => Module.finrank ℚ k * t i, fun i j l => by simpa using mul_le_mul_of_nonneg_left (a l) d.le, ?_⟩
  have f : (dg fun i => zr k (Module.finrank ℚ k * t i)) = RamanujanBound.Cusp.torus k t := Units.ext (by simp only [e]; rfl)
  have r : RamanujanBound.Cusp.global γ = (rat γ : G k n) := rfl
  rwa [f, r, map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left]

end GeneralLinearForms.Proofs₂.Round
