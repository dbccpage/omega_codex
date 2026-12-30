import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GlobalEigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.OneVariableEquation


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PBAtEveryPrime p h)

theorem fr_β0_atEveryPrime : D.β 0 = 0 := by simpa using (D.β_smul 0 0).1

theorem fr_hol_atEveryPrime {T : Matrix (Fin R) (Fin R) (PowerSeries D.K)} {xs ws} (hB : EigBasis p D.β T xs ws) {n : ℕ} {y : D.K}
    (hfar : ∀ i, ¬ Eqv D.β (xs i) y → ∀ a, expConvergenceRadius p ≤ ‖(y - xs i) - D.β a‖ * D.r n)
    {v : Fin R → PowerSeries D.K} (hv : ∀ i, IsHolomorphicOverRadius D.β (D.r n) (v i))
    (hE : ∀ i, ThetaConnection T v i = (1 + PowerSeries.C y * PowerSeries.X) * v i) : v ∈ Eig D.β T y := by
  have hr := D.r_pos n
  obtain ⟨f, hf, rfl⟩ := hB.2.2.1 _ hr v (fun i => PowerSeries.derivative (R := D.K) (v i) - PowerSeries.C y * v i) hv
    (fun i => by obtain ⟨T, g, hg⟩ := hv i; exact ⟨T, _, fr_rep_der hr hg y⟩)
    (by ext1 i; have := hE i; simp only [ThetaConnection] at this
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -this)
  have h1 := eigBasis_eq_zero_of_sum_smul_eq_zero hB (fun i => PowerSeries.X * (PowerSeries.derivative (R := D.K) (f i) - PowerSeries.C (y - xs i) * f i))
    (by
      ext1 r
      have := hE r
      rw [fr_Th_sum, Finset.sum_apply, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      rw [Finset.sum_apply, Pi.zero_apply, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(isEig_of_eigBasis hB (fr_β0_atEveryPrime D) i).2 r, map_sub]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
  refine Submodule.sum_mem _ fun i _ => ?_
  have h2 : PowerSeries.derivative (R := D.K) (f i) = PowerSeries.C (y - xs i) * f i :=
    sub_eq_zero.1 ((mul_eq_zero.1 (congrFun h1 i)).resolve_left PowerSeries.X_ne_zero)
  by_cases hi : Eqv D.β (xs i) y
  · rw [solution_of_derivative_equation _ h2, (hB.2.2.2.2 y).1, ← PowerSeries.smul_eq_C_mul, smul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [fr_hol_zero_atEveryPrime D _ (hfar i hi) (hf i) h2, zero_smul]; exact Submodule.zero_mem _

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
