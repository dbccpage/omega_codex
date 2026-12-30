import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.AlgebraicEmbedding

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

private theorem isometric_ringAut_map_tsum {q : ℕ} [Fact q.Prime] (ps : RingAut ℂ_[q])
    (hn : ∀ x, ‖ps x‖ = ‖x‖) (f : ℕ → ℂ_[q]) : ps (∑' n, f n) = ∑' n, ps (f n) := by
  have hc : Continuous ps := (AddMonoidHomClass.isometry_of_norm ps hn).continuous
  have hn' : ∀ x, ‖ps.symm x‖ = ‖x‖ := fun x => by
    rw [← hn (ps.symm x), RingEquiv.apply_symm_apply]
  have hc' : Continuous ps.symm := (AddMonoidHomClass.isometry_of_norm ps.symm hn').continuous
  exact Function.LeftInverse.map_tsum (L := SummationFilter.unconditional ℕ) f hc hc'
    (fun x => ps.symm_apply_apply x)

private theorem ringAut_fixes_expansionIntegralSeries {q : ℕ} [Fact q.Prime] {Qb : Type} [Field Qb] (io : Qb →+* ℂ_[q])
    {h : ℕ} (ps : RingAut ℂ_[q]) (hn : ∀ x, ‖ps x‖ = ‖x‖) (c : Fin h → ℕ → Qb) (r : ℂ_[q])
    (hc : ∀ j n, ps (io (c j n)) = io (c j n)) (hr : ps r = r) (j : Fin h) :
    ps (ExpansionIntegralSeries io c r j) = ExpansionIntegralSeries io c r j := by
  unfold ExpansionIntegralSeries
  rw [isometric_ringAut_map_tsum ps hn]
  congr 1
  funext n
  rw [map_mul, map_mul, map_inv₀, map_natCast, hc, map_pow, hr]

theorem isometryActsOnIntegralConstants_holds : PadicSections.Y.IsometryActsOnIntegrationConstants := by
  intro q _ Qb F _ _ _ h c io Pe hu hps m hn i
  have hX : RingAutOnVector (c.geo.ps m) (((c.M0 : ℂ_[q]))⁻¹ • ∑ a, ExpansionIntegralSeries io (c.cexpQ a) (io (c.rR i a)) -
      ExpansionIntegralSeries io c.cexp0 c.tt) = ((c.M0 : ℂ_[q]))⁻¹ • ∑ a, ExpansionIntegralSeries io (c.cexpQ a) (io (c.rR i a)) -
      ExpansionIntegralSeries io c.cexp0 c.tt := by
    funext j
    simp only [RingAutOnVector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sub,
      map_mul, map_sum, map_inv₀, map_natCast]
    rw [ringAut_fixes_expansionIntegralSeries io _ hn _ _ (hps m).2.2.1 (hps m).2.2.2.2.1]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    exact ringAut_fixes_expansionIntegralSeries io _ hn _ _ ((hps m).2.1 a) ((hps m).2.2.2.1 i a) j
  rw [hu.2 i, curveChartData_mapV_mulVec, hX]
  have hT : Peᵀ.map (c.geo.ps m) = (Pe.map (c.geo.ps m))ᵀ := by
    ext a b
    rfl
  rw [hT, (hps m).2.2.2.2.2, Matrix.transpose_mul, Matrix.mulVec_mulVec]

end Y
end PadicSections
