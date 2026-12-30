import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.SeparatedDiscs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoboundaryNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.RowConnection

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open scoped Classical

theorem leafBound_finset_sum {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
    {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) (s : Finset CC)
    (F : CC → Fin R → LeafSeriesFractionField m CC) (K : ℝ) (hF : ∀ g ∈ s, L.Bd r (F g) K) : L.Bd r (∑ g ∈ s, F g) K := by
  induction s using Finset.induction_on with
  | empty => exact Bd_of_mem_W0 L (by simp) K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa using classNormLe_add L hr (hF a (by simp)) (ih fun i hi => hF i (by simp [hi]))

theorem splittingOfParts_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.SplittingOfParts p := by
  intro hBase _ hPole CC _ _ _ _ _ m h R f L r μ Γ hSt hμ hw hCh ⟨K0, hK0⟩
  obtain ⟨hh, U, hD⟩ := id hSt
  obtain ⟨⟨A, -, hA, -⟩, -, -, -, -, -, -, hTh, -, -, hnull, -, -, hMO, -⟩ := hBase CC m h R f L r hh U hD
  have hr : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  obtain ⟨G, -, hG, hc⟩ := exists_separated_subset_covering hμ Γ
  have hGΓ : ∀ (Q : CC[X]) (B : ℝ), PLe G μ Q B → PLe Γ μ Q B := fun Q B hQ =>
    (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun γ hγ => by
      obtain ⟨g, hg, hd⟩ := hc γ hγ
      have h1 := (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).1 hQ g hg
      exact discGaussNorm_le_of_norm_sub_le hμ γ g hd Q ((discGaussNorm_nonneg₃ hμ _ _).trans h1) h1
  obtain ⟨l, hl⟩ := hPole CC m h R f L r μ G hSt hμ hw hCh ⟨K0, fun Q B ψ K hQ => hK0 Q B ψ K (hGΓ Q B hQ)⟩
  set K1 := max K0 1 with hK1
  have hK1p : 0 < K1 := lt_max_of_lt_right one_pos
  have hact : ∀ (Q : CC[X]) (B : ℝ) (ψ : Fin R → LeafSeriesFractionField m CC) (K : ℝ), 0 ≤ B → 0 ≤ K → PLe G μ Q B → ψ ∈ L.W1 →
      L.Bd r ψ K → L.Bd r (aeval A Q ψ) (K1 * B * K) := fun Q B ψ K hB hK hQ hψ hb => by
    rw [hA]
    exact classNormLe_mono L (hr 0) (hK0 Q B ψ K (hGΓ Q B hQ) hψ hb) (by gcongr; exact le_max_left _ _)
  obtain ⟨P, hP⟩ := exists_approximate_indicators_of_far hμ G hG
  refine ⟨G, l, fun ψ hψ a ha => ?_⟩
  obtain ⟨K', hK'⟩ := (hMO ψ).2 ⟨a, ha⟩
  set K := max K' 1 with hK
  have hK1' : 1 ≤ K := le_max_right _ _
  have hb : L.Bd r ψ K := classNormLe_mono L (hr 0) hK' (le_max_left _ _)
  have hex : ∀ γ : CC, ∃ φ : Fin R → LeafSeriesFractionField m CC, γ ∈ G → φ ∈ L.W1 ∧ MinorsMemPowerMulHolomorphic L r φ (a - l) ∧
      EventuallyForAllEpsilon fun ε N => L.Bd r (aeval A (P γ N) ψ - φ) ε := fun γ => by
    by_cases hγ : γ ∈ G
    · obtain ⟨φ, h1, h2, h3⟩ := hl (P γ) (cauchyCondition_approximate_indicator hμ hP hγ) (derivative_approximate_indicator_small hμ hP hγ) ψ hψ a ha
      exact ⟨φ, fun _ => ⟨h1, h2, by simpa only [hA] using h3⟩⟩
    · exact ⟨0, fun h => absurd h hγ⟩
  choose φ hφ using hex
  refine ⟨φ, fun γ hγ => ⟨⟨(hφ γ hγ).1, K1 * K, fun k => ?_⟩, (hφ γ hγ).2.1⟩, hnull _ fun ε hε => ?_⟩
  · obtain ⟨Bk, hBk, h1, h2⟩ := exists_bound_X_sub_C_pow_mul_indicator hμ hP hγ k
    have he : 0 < μ ^ k / (Bk + 1) := by positivity
    have he' : Bk * (μ ^ k / (Bk + 1)) ≤ μ ^ k := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [pow_pos hμ k]
    obtain ⟨N0, hN0⟩ := (hφ γ hγ).2.2 _ he
    obtain ⟨N1, hN1⟩ := exists_forall_one_div_nat_add_one_le he
    have e0 := hN0 _ (le_max_left N0 N1)
    have e1 := hN1 _ (le_max_right N0 N1)
    set N := max N0 N1
    have hm : aeval A (P γ N) ψ - φ γ ∈ L.W1 := L.W1.sub_mem (by
      rw [hA]; exact connectionPolynomial_mem_of_stable L _ (fun x hx => nabla_mem_of_theta_stable L _ hTh hx) _ hψ) (hφ γ hγ).1
    have h3 := hact _ _ _ _ hBk he.le h1 hm e0
    have h4 := hact _ _ _ _ (by positivity) (by positivity) (h2 N) hψ hb
    have h5 := classNormLe_sub L hr h4 h3
    rw [map_mul, Module.End.mul_apply, ← map_sub, sub_sub_cancel, hA] at h5
    have h6 : max (μ ^ k) (Bk * (1 / (N + 1))) ≤ μ ^ k := max_le le_rfl (le_trans (by gcongr) he')
    refine classNormLe_mono L (hr 0) h5 (max_le ?_ ?_)
    · calc _ ≤ K1 * μ ^ k * K := by gcongr
        _ = _ := by ring
    · calc K1 * Bk * (μ ^ k / (Bk + 1)) = K1 * 1 * (Bk * (μ ^ k / (Bk + 1))) := by ring
        _ ≤ _ := by gcongr
  · have hN : ∀ γ : CC, ∃ N0 : ℕ, γ ∈ G → ∀ N, N0 ≤ N → L.Bd r (aeval A (P γ N) ψ - φ γ) ε := fun γ => by
      by_cases hγ : γ ∈ G
      · exact ((hφ γ hγ).2.2 ε hε).imp fun _ h _ => h
      · exact ⟨0, fun h => absurd h hγ⟩
    choose N0 hN0 using hN
    obtain ⟨N1, hN1⟩ := exists_forall_one_div_nat_add_one_le (e := ε / (K1 * K)) (by positivity)
    have e1 := hN1 _ (le_max_right (G.sup N0) N1)
    have e0 : ∀ γ ∈ G, L.Bd r (aeval A (P γ (max (G.sup N0) N1)) ψ - φ γ) ε := fun γ hγ =>
      hN0 γ hγ _ (le_max_of_le_left (Finset.le_sup hγ))
    set N := max (G.sup N0) N1
    have h1 := hact _ _ _ _ (by positivity) (by positivity) (polyBoundOnDiscs_one_sub_sum_indicator hμ hP N) hψ hb
    have h2 := classNormLe_add L hr h1 (leafBound_finset_sum L hr G _ ε e0)
    have e : aeval A (1 - ∑ γ ∈ G, P γ N) ψ + ∑ γ ∈ G, (aeval A (P γ N) ψ - φ γ) = ψ - ∑ γ ∈ G, φ γ := by
      rw [map_sub, map_one, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.one_apply,
        Finset.sum_sub_distrib, sub_add_sub_cancel]
    rw [e] at h2
    refine classNormLe_mono L (hr 0) h2 (max_le ?_ le_rfl)
    rw [le_div_iff₀ (by positivity)] at e1
    linarith

end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
