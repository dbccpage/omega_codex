import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.DivisionByVariable
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ActionInvolution

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem holomorphic_restrictYZero_of_levelRing {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : IsHolomorphicOverRadius D.β (D.r n) (restrictYZero f) := by
  obtain ⟨T, g, hg⟩ := hf
  have hg' := D.lp_rn_iff.1 hg
  refine ⟨T, fun a => restrictYZero (g a), ?_, fun a ha => converges_restrictYZero_of_twoVarTate (D.r_pos n) (D.ρ_pos n) (hg'.2 a ha).1⟩
  rw [hg'.1, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; unfold PBAtEveryPrime.br; rw [restrictYZero_planeExp]

theorem levelRing_of_fixed_by_delta {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (h : ∀ σ ∈ D.De, D.a2 σ f = f) : D.A n D.F f := by
  obtain ⟨Ξ, G, hΞ, hG, -⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hf
  have hG' := D.lp_rn_iff.1 hG
  refine ⟨Ξ, G, D.lp_rn_iff.2 ⟨hG'.1, fun ξ hξ => ⟨(hG'.2 ξ hξ).1, fun i j => D.Mem_field_of_fixed _ fun σ hσ => ?_⟩⟩⟩
  obtain ⟨hχ, hact⟩ := D.Chi_act_trivial_on_De σ hσ
  have hck : D.ck σ = 1 := by unfold PBAtEveryPrime.ck; rw [hχ]; simp
  have hsum := D.lp_a2_sum σ hG
  have hact' : ∀ a, D.act σ a = a := fun a => by rw [hact]; rfl
  simp only [hact'] at hsum
  rw [h σ hσ] at hsum
  have h0 : D.IsLevelDecomposition₂ n ⊤ 0 Ξ (fun ξ => G ξ - D.a2 σ (G ξ)) := by
    refine D.lp_rn_iff.2 ⟨?_, fun ξ hξ => D.lp_P_sub (hG'.2 ξ hξ)
      (D.lp_a2_P σ (fun c _ => Subfield.mem_top (σ • c)) (Subfield.mem_top _) (hG'.2 ξ hξ)).1⟩
    simp only [mul_sub, Finset.sum_sub_distrib, ← hG'.1, ← hsum, sub_self]
  have e := D.rep_zero (D.Xi_sep hΞ) h0 ξ hξ
  rw [sub_eq_zero] at e
  have := congrArg (fun g => co g i j) e
  unfold PBAtEveryPrime.a2 at this; rw [planeCoeff_coeffMapRescale, hck, one_pow, one_mul] at this
  exact this.symm

theorem exists_eq_y_mul_of_restrictYZero_eq_zero (g : IteratedPowerSeries D.K) (hg : restrictYZero g = 0) :
    ∃ H : IteratedPowerSeries D.K, g = PowerSeries.C PowerSeries.X * H ∧ ∀ i j, co H i j = co g i (j + 1) := by
  refine ⟨PowerSeries.mk fun i => PowerSeries.mk fun j => co g i (j + 1), ?_, fun i j => by simp [co]⟩
  apply co_ext; intro i j
  have h0 : co g i 0 = 0 := by
    have := congrArg (PowerSeries.coeff i) hg
    simpa [restrictYZero, co, PowerSeries.coeff_map] using this
  simp only [co, PowerSeries.coeff_C_mul]
  rcases j with _ | j
  · rw [PowerSeries.coeff_zero_X_mul]; exact h0
  · rw [PowerSeries.coeff_succ_X_mul]; simp

theorem A_divX {n : ℕ} {F' : Subfield D.K} (hF : D.F ≤ F') {f : IteratedPowerSeries D.K} (hf : D.A n F' f) (h0 : restrictYZero f = 0) :
    ∃ g, D.A n F' g ∧ f = PowerSeries.C PowerSeries.X * g := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨G, hG⟩ := D.A_rep hF hΞ hf
  have hG' := D.lp_rn_iff.1 hG
  have hres : ∀ ξ ∈ Ξ, restrictYZero (G ξ) = 0 := by
    obtain ⟨c, -, -, hc, hne⟩ := D.r_val n
    refine D.lp_indep (D.r_pos n) ⟨c, hc⟩ hne (D.Xi_sep hΞ)
      (fun ξ hξ => converges_restrictYZero_of_twoVarTate (D.r_pos n) (D.ρ_pos n) (hG'.2 ξ hξ).1) ?_
    rw [← h0, hG'.1, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; unfold PBAtEveryPrime.br; rw [restrictYZero_planeExp]
  choose! H hH1 hH2 using fun ξ (hξ : ξ ∈ Ξ) => D.exists_eq_y_mul_of_restrictYZero_eq_zero (G ξ) (hres ξ hξ)
  have hHP : ∀ ξ ∈ Ξ, D.lpP n F' (H ξ) := by
    intro ξ hξ
    have ht : T2 (D.r n) (D.ρ n) (PowerSeries.C PowerSeries.X * H ξ) := by
      rw [← hH1 ξ hξ]; exact (hG'.2 ξ hξ).1
    exact ⟨(T2_divX (D.r_pos n) (D.ρ_pos n)).2.1 ht, fun i j => by
      rw [hH2 ξ hξ]; exact (hG'.2 ξ hξ).2 i (j + 1)⟩
  refine ⟨∑ ξ ∈ Ξ, D.br ξ * H ξ, D.lp_A_of hF Ξ id H hHP, ?_⟩
  rw [hG'.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ hξ => by rw [hH1 ξ hξ]; ring

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
