import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.ExponentialSums
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.WedgeMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.DivisionByPrime
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ChangeOfLevel


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem one_ne_C_prime_mul_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {π : TT D.K (D.ρ n)} (hπ : Prime π) {g : IteratedPowerSeries D.K} (hg : g ∈ frAAtEveryPrime D n)
    (e : 1 = PowerSeries.C (π : PowerSeries D.K) * g) : False := by
  have h0 : (PowerSeries.C (π : PowerSeries D.K) : IteratedPowerSeries D.K) ≠ 0 := left_ne_zero_of_mul (e ▸ one_ne_zero)
  have h1 : PlaneEulerOperator g = 0 := by
    have := congrArg PlaneEulerOperator e
    rw [planeEulerOperator_mul, eulerDerivation_C, zero_mul, zero_add, ← map_one PowerSeries.C, eulerDerivation_C] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h0
  obtain ⟨c, hc, e1⟩ := eq_X_mul_C_of_planeEulerOperator_eq_self_atEveryPrime D ((fr_mem_atEveryPrime _ _ _).1 (mul_mem (fr_X_A_atEveryPrime D n) hg))
    (by rw [planeEulerOperator_mul, eulerDerivation_X, h1, mul_zero, add_zero])
  rw [mul_left_cancel₀ PowerSeries.X_ne_zero e1, ← map_mul, ← map_one PowerSeries.C] at e
  exact hπ.not_unit (IsUnit.of_mul_eq_one (⟨c, (fr_TT_iff (D.ρ_pos n) _).2 hc⟩ : TT D.K (D.ρ n))
    (Subtype.ext (PowerSeries.C_injective e).symm))

theorem coeff_eq_zero_of_exponential_sum_dvd_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {π : TT D.K (D.ρ n)} (hπ : Prime π) (S : Finset (Fin h → ℤ_[p])) :
    ∀ c : (Fin h → ℤ_[p]) → D.K, (∃ g ∈ frAAtEveryPrime D n, ∑ a ∈ S, kC (c a) * D.br a =
      PowerSeries.C (π : PowerSeries D.K) * g) → ∀ a ∈ S, c a = 0 := by
  classical
  have hk : ∀ a : D.K, kC a ∈ frAAtEveryPrime D n := fun a => fr_T2_A_atEveryPrime _ (twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) a).1
  have hb : ∀ a, D.br a ∈ frAAtEveryPrime D n := fun a => (fr_mem_atEveryPrime _ _ _).2 (D.bracket_mem_levelRing n ⊤ a)
  induction S using Finset.induction_on with
  | empty => simp
  | insert a0 S ha ih =>
    rintro c ⟨g, hg, e⟩
    rw [Finset.sum_insert ha] at e
    have hE : ∀ (u : D.K) a, PlaneEulerOperator (kC u * D.br a) = PowerSeries.X * (kC (u * D.β a) * D.br a) := fun u a => by
      have : PlaneEulerOperator (kC u : IteratedPowerSeries D.K) = 0 := eulerDerivation_C _
      rw [planeEulerOperator_mul, this, PBAtEveryPrime.br, eulerDerivation_ex, map_mul]; ring
    have e1 := congrArg PlaneEulerOperator e
    rw [planeEulerOperator_add, planeEulerOperator_sum_atEveryPrime, planeEulerOperator_mul (PowerSeries.C _), eulerDerivation_C] at e1
    simp only [hE, ← Finset.mul_sum] at e1
    have hX := T2_X (K := D.K) (D.r_pos n) (D.ρ_pos n)
    have h1 := ih (fun a => c a * (D.β a - D.β a0)) (fr_div_A_atEveryPrime D hπ hX.1 ⟨1, one_mem _, by simp⟩
      (sum_mem fun a _ => mul_mem (hk _) (hb a))
      (g := PlaneEulerOperator g - PowerSeries.X * kC (D.β a0) * g)
      (sub_mem ((fr_mem_atEveryPrime _ _ _).2 (D.levelRing_planeEulerOperator le_top ((fr_mem_atEveryPrime _ _ _).1 hg))) (mul_mem (mul_mem (fr_X_A_atEveryPrime D n) (hk _)) hg))
      (by
        have e2 : ∑ a ∈ S, kC (c a * (D.β a - D.β a0)) * D.br a =
            ∑ a ∈ S, kC (c a * D.β a) * D.br a - kC (D.β a0) * ∑ a ∈ S, kC (c a) * D.br a := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by simp only [map_mul, map_sub]; ring
        rw [e2]; rw [map_mul] at e1
        linear_combination e1 - PowerSeries.X * kC (D.β a0) * e))
    have h2 : ∀ a ∈ S, c a = 0 := fun a h3 => (mul_eq_zero.1 (h1 a h3)).resolve_right fun h4 =>
      ha (D.β_inj (sub_eq_zero.1 h4) ▸ h3)
    rw [Finset.sum_eq_zero fun a h3 => by rw [h2 a h3, map_zero, zero_mul], add_zero] at e
    have h3 : c a0 = 0 := by
      by_contra h4
      refine one_ne_C_prime_mul_atEveryPrime D hπ (mul_mem (mul_mem (hk (c a0)⁻¹) (hb (-a0))) hg) ?_
      rw [mul_left_comm, ← e, mul_mul_mul_comm, ← map_mul, ← D.bracket_add₃, inv_mul_cancel₀ h4, neg_add_cancel,
        D.bracket_zero₂, map_one, one_mul]
    intro a h4
    rcases Finset.mem_insert.1 h4 with rfl | h4
    exacts [h3, h2 a h4]

theorem not_forall_prime_dvd_cuspVector_atEveryPrime (D : ConstantClassModuloVectorDataAtEveryPrime p h R) {n : ℕ} {π : TT D.K (D.ρ n)} (hπ : Prime π)
    (hd : ∀ r, ∃ g ∈ frAAtEveryPrime D.toPBAtEveryPrime n, D.cu r = PowerSeries.C (π : PowerSeries D.K) * g) : False := by
  obtain ⟨r, hr⟩ := exists_cu_ne_zero_atEveryPrime D
  have h1 := hd r
  rw [D.classVectorEqSum] at h1 hr
  exact hr (Finset.sum_eq_zero fun a ha => by rw [coeff_eq_zero_of_exponential_sum_dvd_atEveryPrime D.toPBAtEveryPrime hπ _ _ h1 a ha, map_zero, zero_mul])

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
