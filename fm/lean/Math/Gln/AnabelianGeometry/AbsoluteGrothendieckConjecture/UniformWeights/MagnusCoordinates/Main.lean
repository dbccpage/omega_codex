import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MagnusCoordinates.PolynomialFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MagnusCoordinates.DualEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MagnusCoordinates.Logarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DepthFour

namespace AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {ρ : H →* MulAut V} {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem isDiagonalisableIntEigen_iff_SpT (hB : IsFreeProPContinuousAction p H V ρ b) (hμ : IsMagnusSeries₂ p b μ) (r : ℕ) (f f' : H → V)
    (Θ : W0 R r → W0 R r → ℂ_[p]) (hD : Der p ρ μ r f f' Θ) :
    isDiagonalisableIntEigen p Θ ↔ SpT p ρ f f' (r + 1) := by
  classical
  obtain ⟨H1, B, o1, l1, a1, r1, D1⟩ := hD
  constructor
  · intro hss
    obtain ⟨H', o', l', m, c, k, hc, hsp⟩ := action_eigenvectors_of_operator_eigenvectors p (W0 R r) H1 H1 B Θ hB.1 o1 le_rfl r1 D1 hss
    refine ⟨H', o', l'.trans l1, fun φ hφ => ?_⟩
    obtain ⟨d, rfl⟩ := exists_magnusCombination_eq p hB.2.2.1 hB.2.2.2.1 hμ r φ hφ
    obtain ⟨t, ht⟩ := hsp d
    rw [ht, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨magnusCombination_mem p hμ r _, k l, fun σ hσ v => ?_⟩)
    rw [← sub_eq_zero, co_defect p μ r (c l) B σ _ v _ (a1 σ (l' hσ) v), magnusCombination_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [sub_eq_zero.2 (hc l σ hσ w), zero_mul]
  · rintro ⟨H2, o2, -, hsp⟩
    refine isDiagonalisableIntEigen_of_span_rows p Θ fun d => ?_
    have h1 := hsp _ (magnusCombination_mem p hμ r d)
    have h2 := (Submodule.span_mono (t := magnusCombination p μ r '' AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors.integerLeftEigenvectors p Θ) ?_) h1
    · rw [Submodule.span_image] at h2
      obtain ⟨d', hd', he⟩ := h2
      rw [← magnusCombination_injective p hμ r he]
      exact hd'
    rintro φ ⟨hφ, k, hk⟩
    obtain ⟨c, rfl⟩ := exists_magnusCombination_eq p hB.2.2.1 hB.2.2.2.1 hμ r φ hφ
    refine ⟨c, ⟨k, funext fun j' => ?_⟩, rfl⟩
    refine covectorEigenform₂ p (W0 R r) H1 (H2 ⊓ H1) B Θ c k hB.1
      (by rw [Subgroup.coe_inf]; exact o2.inter o1) inf_le_right D1 (fun σ hσ w => ?_) j'
    have h0 : magnusCombination p μ r (fun w' => ∑ j, c j * repMatrixComplexPadic p B σ j w' - cyclotomicCharPow p σ k * (σ • c w')) =
        magnusCombination p μ r 0 := by
      funext v
      rw [map_zero, ← co_defect p μ r c B σ _ v _ (a1 ⟨σ, l1 hσ.2⟩ hσ.2 v)]
      exact sub_eq_zero.2 (hk ⟨σ, l1 hσ.2⟩ hσ.1 v)
    exact sub_eq_zero.1 (congrFun (magnusCombination_injective p hμ r h0) w)

end

theorem SSm_iff_isDiagonalisableIntEigen {R n r : ℕ} (h : r ≤ n) (Θ : W0 R n → W0 R n → ℂ_[p]) (Θr : W0 R r → W0 R r → ℂ_[p])
    (htr : ∀ u : W0 R n → ℂ_[p], infiniteMatrixMulVec p Θr (fun w => u ⟨w.1, w.2.trans h⟩) =
      fun w => infiniteMatrixMulVec p Θ u ⟨w.1, w.2.trans h⟩) :
    SSm p (infiniteMatrixMulVec p Θ) (r + 1) ↔ isDiagonalisableIntEigen p Θr := by
  constructor
  · rintro ⟨m, e, k, he, hsp⟩
    refine ⟨m, fun l w => e l ⟨w.1, w.2.trans h⟩, k, fun l => ?_, fun v => ?_⟩
    · rw [htr]
      funext w
      exact he l _ (Nat.lt_succ_of_le w.2)
    · obtain ⟨t, ht⟩ := hsp fun s => wordExtendByZero₂ v s.1
      refine ⟨t, funext fun w => ?_⟩
      have := ht ⟨w.1, w.2.trans h⟩ (Nat.lt_succ_of_le w.2)
      rw [Finset.sum_apply, ← wordExtendByZero_val v w]
      exact this
  · rintro ⟨m, e, k, he, hsp⟩
    refine ⟨m, fun l s => wordExtendByZero₂ (e l) s.1, k, fun l w hw => ?_, fun v => ?_⟩
    · have hw' : w.1.length ≤ r := Nat.le_of_lt_succ hw
      have h1 := htr fun s => wordExtendByZero₂ (e l) s.1
      have h2 : (fun w : W0 R r => wordExtendByZero₂ (e l) w.1) = e l := funext fun w => wordExtendByZero_val _ w
      beta_reduce at h1
      rw [h2, he l] at h1
      have h3 := congrFun h1 ⟨w.1, hw'⟩
      beta_reduce
      rw [wordExtendByZero_of_length_le _ _ hw']
      exact h3.symm
    · obtain ⟨t, ht⟩ := hsp fun w => v ⟨w.1, w.2.trans h⟩
      refine ⟨t, fun w hw => ?_⟩
      have hw' : w.1.length ≤ r := Nat.le_of_lt_succ hw
      have h3 := congrFun ht ⟨w.1, hw'⟩
      rw [Finset.sum_apply] at h3
      simp only [wordExtendByZero_of_length_le _ _ hw']
      exact h3

theorem eigenfunctionsAndDerivatives_holds : Lnk_Cut p := by
  intro H V _ _ _ _ _ _ ρ R b μ hB hμ n j f f' Θ hf hf' hD hj
  rcases j with _ | r
  · refine iff_of_true ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0,
      fun v => ⟨Fin.elim0, fun w hw => absurd hw (Nat.not_lt_zero _)⟩⟩ ⟨H, hB.2.1, le_rfl, fun φ hφ => ?_⟩
    have : φ = 0 := funext fun y => by simpa [dif] using hφ.2 [] rfl y
    rw [this]
    exact Submodule.zero_mem _
  · have h : r ≤ n := by omega
    obtain ⟨Θr, dr⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H V ρ R b μ hB hμ r f f' hf hf'
    exact (SSm_iff_isDiagonalisableIntEigen p h Θ Θr (AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_trunc p (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p) ρ b μ hμ h f f'
      Θr Θ dr hD)).trans (isDiagonalisableIntEigen_iff_SpT p hB hμ r f f' Θr dr)

theorem magnusCoord_log : Log_Cut p := log_main p

end
end AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
