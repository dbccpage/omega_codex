import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.LevelRing

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem planeEulerOperator_sum_atEveryPrime {ι : Type} (T : Finset ι) (f : ι → IteratedPowerSeries D.K) : PlaneEulerOperator (∑ a ∈ T, f a) = ∑ a ∈ T, PlaneEulerOperator (f a) := by
  simp only [PlaneEulerOperator, map_sum, Finset.mul_sum]

theorem not_mem_levelSublattice_of_mem_representatives_atEveryPrime {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) {a : Fin h → ℤ_[p]} (ha : a ∈ Ξ)
    (h0 : a ≠ 0) : ¬ D.InLevelSublattice n a := by
  intro hT
  obtain ⟨ξ, -, hu⟩ := hΞ.2 a
  have e1 := hu a ⟨ha, by simpa using (D.Tn_zero_add_neg_act n).1⟩
  have e2 := hu 0 ⟨hΞ.1, by simpa using hT⟩
  exact h0 (e1.trans e2.symm)

theorem fr_β_zero_atEveryPrime : D.β 0 = 0 := by
  have := (D.β_smul 0 0).1
  simpa using this

theorem components_of_euler_equation_solution_atEveryPrime {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) (b : D.K) {f : IteratedPowerSeries D.K}
    (hf : D.A n ⊤ f) (hE : PlaneEulerOperator f = (1 + kC b * PowerSeries.X) * f) :
    ∃ c : (Fin h → ℤ_[p]) → PowerSeries D.K,
      f = ∑ a ∈ Ξ, D.br a * (PowerSeries.X * ex (b - D.β a) 0 * PowerSeries.C (c a)) ∧
      ∀ a ∈ Ξ, Conv (D.ρ n) (c a) ∧ (c a = 0 ∨ ‖b - D.β a‖ * D.r n < expConvergenceRadius p) := by
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  obtain ⟨g, hg⟩ := D.A_rep le_top hΞ hf
  obtain ⟨hfs, hgT⟩ := hg
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) hr hρ
  set g' : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K := fun a =>
    PlaneEulerOperator (g a) + kC (D.β a) * PowerSeries.X * g a - (1 + kC b * PowerSeries.X) * g a with hg'
  have hsum : (0 : IteratedPowerSeries D.K) = ∑ a ∈ Ξ, ex (D.β a) (D.γ a) * g' a := by
    have e1 : PlaneEulerOperator f = ∑ a ∈ Ξ, ex (D.β a) (D.γ a) * (PlaneEulerOperator (g a) + kC (D.β a) * PowerSeries.X * g a) := by
      rw [hfs, planeEulerOperator_sum_atEveryPrime]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [planeEulerOperator_mul, eulerDerivation_ex]; ring
    have e2 : (1 + kC b * PowerSeries.X) * f =
        ∑ a ∈ Ξ, ex (D.β a) (D.γ a) * ((1 + kC b * PowerSeries.X) * g a) := by
      rw [hfs, Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
    simp only [hg', mul_sub, Finset.sum_sub_distrib, ← e1, ← e2, hE, sub_self]
  have hrep : D.IsLevelDecomposition₂ n ⊤ 0 Ξ g' := by
    refine ⟨hsum, fun a ha => ⟨?_, fun i j => Subfield.mem_top _⟩⟩
    have hga := (hS _).2 (hgT a ha).1
    have hX := (hS _).2 (T2_X (K := D.K) hr hρ).1
    refine (hS _).1 (S.sub_mem (S.add_mem ((hS _).2 (twoVarTate_planeEulerOperator_and_gaussNorm_le hr hρ (hgT a ha).1).1)
      (S.mul_mem (S.mul_mem ((hS _).2 (twoVarTate_planeConst_and_gaussNorm hr hρ _).1) hX) hga))
      (S.mul_mem (S.add_mem S.one_mem (S.mul_mem ((hS _).2 (twoVarTate_planeConst_and_gaussNorm hr hρ _).1) hX)) hga))
  have h0 := D.rep_zero (D.Xi_sep hΞ) hrep
  have hEa : ∀ a ∈ Ξ, PlaneEulerOperator (g a) = (1 + kC (b - D.β a) * PowerSeries.X) * g a := by
    intro a ha
    have := h0 a ha
    simp only [hg'] at this
    rw [map_sub]
    linear_combination this
  refine ⟨fun a => PowerSeries.coeff 1 (g a), ?_, fun a ha => ⟨?_, ?_⟩⟩
  · rw [hfs]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [PBAtEveryPrime.br, ← eq_X_mul_ex_mul_C_of_ode _ (hEa a ha)]
  · exact ((T2_slice hr hρ _).1 (hgT a ha).1).1 1
  · by_cases hc : PowerSeries.coeff 1 (g a) = 0
    · exact Or.inl hc
    · right
      have hT := (hgT a ha).1
      rw [eq_X_mul_ex_mul_C_of_ode _ (hEa a ha)] at hT
      exact norm_mul_lt_expConvergenceRadius_of_converges D.norm_p hr hρ _ hc hT

theorem eq_zero_of_euler_equation_of_radius_le_atEveryPrime {n : ℕ} (b : D.K) (hb : ∀ a, expConvergenceRadius p ≤ ‖b - D.β a‖ * D.r n) {f : IteratedPowerSeries D.K}
    (hf : D.A n ⊤ f) (hE : PlaneEulerOperator f = (1 + kC b * PowerSeries.X) * f) : f = 0 := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨c, hfc, hc⟩ := components_of_euler_equation_solution_atEveryPrime D hΞ b hf hE
  rw [hfc]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  rcases (hc a ha).2 with h0 | h1
  · rw [h0, map_zero, mul_zero, mul_zero]
  · exact absurd (hb a) (not_le.2 h1)

theorem eq_X_mul_C_of_planeEulerOperator_eq_self_atEveryPrime {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hE : PlaneEulerOperator f = f) :
    ∃ c : PowerSeries D.K, Conv (D.ρ n) c ∧ f = PowerSeries.X * PowerSeries.C c := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  have hE' : PlaneEulerOperator f = (1 + kC 0 * PowerSeries.X) * f := by rw [map_zero]; simpa using hE
  obtain ⟨c, hfc, hc⟩ := components_of_euler_equation_solution_atEveryPrime D hΞ 0 hf hE'
  refine ⟨c 0, (hc 0 hΞ.1).1, ?_⟩
  rw [hfc, Finset.sum_eq_single_of_mem 0 hΞ.1]
  · rw [D.bracket_zero₂, fr_β_zero_atEveryPrime, sub_zero, ex_zero]; ring
  · intro a ha h0
    rcases (hc a ha).2 with h1 | h1
    · rw [h1, map_zero, mul_zero, mul_zero]
    · exfalso
      apply not_mem_levelSublattice_of_mem_representatives_atEveryPrime D hΞ ha h0
      simpa [PBAtEveryPrime.InLevelSublattice, mul_comm] using h1

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
