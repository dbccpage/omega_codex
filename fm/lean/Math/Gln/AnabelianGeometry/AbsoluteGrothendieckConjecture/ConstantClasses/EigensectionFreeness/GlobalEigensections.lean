import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.OneVariableEquation

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {p : ℕ} [Fact p.Prime] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → K} {T : Matrix (Fin R) (Fin R) (PowerSeries K)} {xs : Fin R → K}
  {ws : Fin R → Fin R → PowerSeries K}

theorem eigBasis_eq_zero_of_sum_smul_eq_zero (hB : EigBasis p β T xs ws) (f : Fin R → PowerSeries K) (hf : ∑ i, f i • ws i = 0) : f = 0 := by
  refine Matrix.eq_zero_of_vecMul_eq_zero hB.2.1 ?_
  rw [← hf]; ext1 r
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem isEig_of_eigBasis (hB : EigBasis p β T xs ws) (h0 : β 0 = 0) (i : Fin R) : IsEig β T (xs i) (ws i) := by
  obtain ⟨h1, h2, -⟩ := hB.2.2.2.2 (xs i)
  rw [← h2, h1]
  exact Submodule.subset_span ⟨i, ⟨0, by rw [h0, add_zero]⟩, by rw [sub_self, expSeries_zero₅, one_smul]⟩

theorem fr_Th_sum (f : Fin R → PowerSeries K) (r : Fin R) : ThetaConnection T (∑ i, f i • ws i) r =
    ∑ i, (PowerSeries.X * PowerSeries.derivative (R := K) (f i) * ws i r + f i * ThetaConnection T (ws i) r) := by
  simp only [ThetaConnection, Finset.sum_apply, map_sum, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, Derivation.leibniz]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fr_eig_co (hB : EigBasis p β T xs ws) {y : K} {v : Fin R → PowerSeries K} (hv : v ∈ Eig β T y) :
    ∃ c : Fin R → K, (∀ i, ¬ Eqv β (xs i) y → c i = 0) ∧
      v = ∑ i, (PowerSeries.C (c i) * es (y - xs i)) • ws i := by
  classical
  rw [(hB.2.2.2.2 y).1] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨Pi.single i 1, fun j hj => Pi.single_eq_of_ne (fun e => hj (by rw [e]; exact hi)) _, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add v v' _ _ h1 h2 =>
    obtain ⟨c, hc, rfl⟩ := h1
    obtain ⟨c', hc', rfl⟩ := h2
    refine ⟨c + c', fun i hi => by simp [hc i hi, hc' i hi], ?_⟩
    simp [add_mul, add_smul, Finset.sum_add_distrib]
  | smul a v _ h1 =>
    obtain ⟨c, hc, rfl⟩ := h1
    refine ⟨a • c, fun i hi => by simp [hc i hi], ?_⟩
    ext1 r
    simp [Finset.sum_apply, Finset.smul_sum, PowerSeries.smul_eq_C_mul, mul_assoc, Finset.mul_sum]
end

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PB p h)

theorem fr_β0 : D.β 0 = 0 := by simpa using (D.β_smul 0 0).1

theorem fr_hol {T : Matrix (Fin R) (Fin R) (PowerSeries D.K)} {xs ws} (hB : EigBasis p D.β T xs ws) {n : ℕ} {y : D.K}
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
      rw [(isEig_of_eigBasis hB (fr_β0 D) i).2 r, map_sub]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
  refine Submodule.sum_mem _ fun i _ => ?_
  have h2 : PowerSeries.derivative (R := D.K) (f i) = PowerSeries.C (y - xs i) * f i :=
    sub_eq_zero.1 ((mul_eq_zero.1 (congrFun h1 i)).resolve_left PowerSeries.X_ne_zero)
  by_cases hi : Eqv D.β (xs i) y
  · rw [solution_of_derivative_equation _ h2, (hB.2.2.2.2 y).1, ← PowerSeries.smul_eq_C_mul, smul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [fr_hol_zero D _ (hfar i hi) (hf i) h2, zero_smul]; exact Submodule.zero_mem _

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
