import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.ConstantDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.CoordinateQuotient

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open Finset AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 MvPowerSeries

theorem weightZeroOneDecomposition_of_thetaApprox (p : ℕ) [Fact p.Prime] (hTr : CharacterTranslationIsometric p) (hI : IsNormProperties p) (hLg : ThetaApproxByQuotient p) : WeightZeroOneDecomposition p := by
  intro g m G B Y H hH
  obtain ⟨N, L, o, o', σ, hσ, -, -, ho, -, hsp⟩ := Y.fin H hH
  obtain ⟨k0, h0⟩ := Function.ne_iff.1 B.c_ne
  have hL := linear_basisExponent B
  set Q := ∑ i, ‖o i‖ * (L * ‖o' i‖) with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => by positivity
  have hS1 : ∀ i, 0 ≤ (∑ l, ‖B.β i (Pi.single l 1)‖) * (p : ℝ) := fun i =>
    mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  set S := ∑ i, (∑ l, ‖B.β i (Pi.single l 1)‖) * (p : ℝ) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => hS1 i
  have h1 : 0 ≤ 2 * S * Q := by positivity
  have h2 : 0 ≤ (p : ℝ) ^ B.h * Q := by positivity
  refine ⟨1 + 2 * S * Q + (p : ℝ) ^ B.h * Q, by linarith, fun r hr => ?_⟩
  obtain ⟨m', hm'⟩ := hTr g m G B k0 h0 r hr
  refine ⟨m', fun k ν hN => ?_⟩
  have hG := hr ((m' + k : ℕ) : ℤ)
  obtain ⟨M⟩ := nonempty_isometricFieldEmbedding hI hL hG hN
  have hch := M.ch hL hG hN
  have hT := translationsIsometric_of_norm_eq M (io := G.io) (F := quotientCoefficientGenerators p B k0) (hm' k ν hN)
  have hF := constants_FF_mem_K M hLg h0 hG hN
  have hnn : ∀ f ∈ M.Rg, 0 ≤ ν f := fun f hf => (hN.1 f ((M.mem f).1 hf)).1
  refine ⟨fun u hu i => ?_, fun T u hu hT' a ha => ?_⟩
  · have hν := hnn u (M.gp _ _ hu)
    rw [← primePowMultiples_zero_eq_univ] at hu
    obtain ⟨f, hf, e⟩ := exists_eq_sum_C_mul_groupRing Y H hsp hu
    obtain ⟨D, -, hD⟩ := exists_pderiv_bound hL hG hN i
    have e1 : pderiv (R := G.CC) i u = ∑ j, C (o j) * pderiv (R := G.CC) i (f j) := by
      rw [e, map_sum]
      exact sum_congr rfl fun j _ => by rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]
    have h3 := norm_sum_C_mul_le M univ o (fun j => pderiv (R := G.CC) i (f j)) fun j =>
      (M.mem _).2 (hD _ ((M.mem _).1 (M.gp _ _ (hf j)))).1
    rw [← e1] at h3
    have h4 : ∑ j, ‖o j‖ * ν (pderiv (R := G.CC) i (f j)) ≤ 2 * S * Q * ν u := by
      rw [hQ, mul_sum, sum_mul]
      refine sum_le_sum fun j _ => ?_
      have a1 := norm_pderiv_le_fractionClosure M hL hG hN hch hT (hF 0) i (hf j)
      have a2 := norm_component_le_by_trace M Y hI hG hN hσ ho f hf j
      rw [← e] at a2
      have a3 : (∑ l, ‖B.β i (Pi.single l 1)‖) * (p : ℝ) ≤ S := single_le_sum (fun i _ => hS1 i) (mem_univ i)
      have a4 := mul_le_mul (mul_le_mul_of_nonneg_left a3 zero_le_two) a2 (hnn _ (M.gp _ _ (hf j))) (by positivity)
      exact (mul_le_mul_of_nonneg_left (a1.trans a4) (norm_nonneg _)).trans (le_of_eq (by ring))
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right (by linarith) hν))
  · have : ∀ a, ∃ f : Fin N → PS m G.CC, (∀ i, f i ∈ GroupRingImage₂ B.β (G.FF : Set G.CC) (pA p B.h k)) ∧
        (a ∈ T → u a = ∑ i, C (o i) * f i) := fun a => by
      by_cases ha : a ∈ T
      · obtain ⟨f, hf, e⟩ := exists_eq_sum_C_mul_groupRing Y H hsp (hu a ha)
        exact ⟨f, hf, fun _ => e⟩
      · exact ⟨fun _ => 0, fun _ => Subring.zero_mem _, fun h => absurd h ha⟩
    choose f hf e using this
    have hF' : ∀ i, ∑ a' ∈ T, br B.β a' * f a' i ∈ GroupRingImage₂ B.β (G.FF : Set G.CC) Set.univ := fun i =>
      Subring.sum_mem _ fun a' _ => Subring.mul_mem _ (Subring.subset_closure (Or.inr ⟨a', trivial, rfl⟩))
        (Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Set.subset_univ _))) (hf a' i))
    have e1 : ∑ a' ∈ T, br B.β a' * u a' = ∑ i, C (o i) * ∑ a' ∈ T, br B.β a' * f a' i := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a' ha' => ?_
      rw [e a' ha', mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hν : 0 ≤ ν (∑ a' ∈ T, br B.β a' * u a') :=
      hnn _ (M.Rg.sum_mem fun a' ha' => M.Rg.mul_mem (M.hb _) (M.gp _ _ (hu a' ha')))
    have h3 := norm_sum_C_mul_le M univ o (f a) fun j => M.gp _ _ (hf a j)
    rw [← e a ha] at h3
    have h4 : ∑ j, ‖o j‖ * ν (f a j) ≤ (p : ℝ) ^ B.h * Q * ν (∑ a' ∈ T, br B.β a' * u a') := by
      rw [hQ, mul_sum, sum_mul]
      refine sum_le_sum fun j _ => ?_
      have a1 := norm_component_le_fractionClosure M hL hch hT (exists_one_le_norm_sub_finset Y) (hF k) T hT' ha (fun a' => f a' j) fun a' => hf a' j
      have a2 := norm_component_le_by_trace M Y hI hG hN hσ ho _ hF' j
      rw [← e1] at a2
      have a4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ (p : ℝ) ^ B.h by positivity)
      exact (mul_le_mul_of_nonneg_left (a1.trans a4) (norm_nonneg _)).trans (le_of_eq (by ring))
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right (by linarith) hν))

theorem weightZeroOneDecomposition_of_translationIsometric (p : ℕ) [Fact p.Prime] (hTr : CharacterTranslationIsometric p) (hI : IsNormProperties p) : WeightZeroOneDecomposition p :=
  weightZeroOneDecomposition_of_thetaApprox p hTr hI (by first | exact R2.thetaApproxByQuotient_holds | exact R2.thetaApproxByQuotient_holds p | exact R2.thetaApproxByQuotient_holds hI | exact R2.thetaApproxByQuotient_holds p hI)

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
