import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.GramEntries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Eigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation


namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem gram_exists_bP_eq_X_mul_C_atEveryPrime (D : PDcAtEveryPrime p h R) {n : ℕ} {v w : Fin R → IteratedPowerSeries D.K} (hv : v ∈ eigensectionSubmoduleAtEveryPrime D n D.x True) (hw : w ∈ eigensectionSubmoduleAtEveryPrime D n D.x True) :
    ∃ c : TT D.K (D.ρ n), bP D.Bm v w = PowerSeries.X * PowerSeries.C (c : PowerSeries D.K) := by
  have h1 := Ep_bP_of_mem_eigensections_atEveryPrime D hv hw
  rw [sub_self, map_zero, zero_mul, add_zero, one_mul] at h1
  obtain ⟨c, hc, e⟩ := eq_X_mul_C_of_planeEulerOperator_eq_self_atEveryPrime D.toPBAtEveryPrime ((fr_mem_atEveryPrime _ _ _).1 (bP_mem_frA_atEveryPrime D hv.1 hw.1)) h1
  exact ⟨⟨c, (fr_TT_iff (D.ρ_pos n) _).2 hc⟩, e⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
