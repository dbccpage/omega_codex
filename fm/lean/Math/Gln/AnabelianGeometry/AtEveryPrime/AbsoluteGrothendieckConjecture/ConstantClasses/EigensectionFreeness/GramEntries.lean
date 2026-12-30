import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GramEntries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelEigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.PositiveDistance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.SpectralNorm


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem spectralNorm_sum_le_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → IteratedPowerSeries D.K} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ k, a k ∈ frAAtEveryPrime D n) (hs : ∀ k, D.sp n (a k) ≤ c) : D.sp n (∑ k ∈ s, a k) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) (0 : D.K)
    have h2 := (D.spectralNorm_eq_and_mul h1.1 ((fr_mem_atEveryPrime _ _ _).1 (zero_mem _))).1
    rw [PBAtEveryPrime.ga, h1.2, map_zero, norm_zero] at h2
    rw [Finset.sum_empty, h2]; exact hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (D.levelSpectralNorm_add_le_max ((fr_mem_atEveryPrime _ _ _).1 (ha k)) ((fr_mem_atEveryPrime _ _ _).1 (sum_mem fun k _ => ha k))).trans (max_le (hs k) ih)

theorem eventually_expConvergenceRadius_le_of_not_equiv_atEveryPrime (D : PBAtEveryPrime p h) (W : Finset D.K) : ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ y ∈ W, ∀ y' ∈ W, ¬ Eqv D.β y' y →
    ∀ a, expConvergenceRadius p ≤ ‖(y - y') - D.β a‖ * D.r n := by
  classical
  obtain ⟨n0, h0⟩ := fr_far_atEveryPrime D (((W ×ˢ W).filter fun q => ¬ Eqv D.β q.2 q.1).image fun q => q.1 - q.2) (by
    intro y hy a e
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hq).2 ⟨a, by rw [← e]; ring⟩)
  exact ⟨n0, fun n hn y hy y' hy' hE => h0 n hn _
    (Finset.mem_image.2 ⟨(y, y'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hy, hy'⟩, hE⟩, rfl⟩)⟩

theorem fr_gram_atEveryPrime (D : PlaneClassDataAtEveryPrime p h R) {n : ℕ} {v w : Fin R → IteratedPowerSeries D.K} (hv : v ∈ frEAtEveryPrime D n D.x True) (hw : w ∈ frEAtEveryPrime D n D.x True) :
    ∃ c : TT D.K (D.ρ n), bP D.Bm v w = PowerSeries.X * PowerSeries.C (c : PowerSeries D.K) := by
  have h1 := Ep_bP_of_eigensections_atEveryPrime D hv hw
  rw [sub_self, map_zero, zero_mul, add_zero, one_mul] at h1
  obtain ⟨c, hc, e⟩ := eq_X_mul_C_of_planeEulerOperator_eq_self_atEveryPrime D.toPBAtEveryPrime ((fr_mem_atEveryPrime _ _ _).1 (fr_b_A_atEveryPrime D hv.1 hw.1)) h1
  exact ⟨⟨c, (fr_TT_iff (D.ρ_pos n) _).2 hc⟩, e⟩

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
