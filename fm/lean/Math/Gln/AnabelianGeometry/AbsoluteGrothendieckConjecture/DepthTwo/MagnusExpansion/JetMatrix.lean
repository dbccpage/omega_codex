import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem magnusActionEqJetMatrix_holds : magnusActionEqJetMatrix p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A _ hHyp hMag hAct H a U hFox σ hσ
  obtain ⟨hμc, hμ0, hμm, hμg⟩ := hMag
  obtain ⟨hA, -, -⟩ := hAct
  have hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen) := hHyp.2.2.2.1
  have hK : actionPreservesSubgroup p ρ H (⊤ : Subgroup V) := fun _ _ _ =>
    ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩
  have hUU := eq_foxMatrix_of_mem hHyp hFox hg hK
  obtain ⟨-, -, -, hF4, -⟩ := hFox
  have hρm : ∀ u v : V, μ (ρ σ (u * v)) = wordSeriesMul (μ (ρ σ u)) (μ (ρ σ v)) := fun u v => by
    rw [map_mul, hμm]
  have hab : ∀ m k, μ (ρ σ (surfaceBasisTop gen m : V)) [k] = a σ m k := by
    intro m k
    have h4 := hF4 σ hσ (fun v : (⊤ : Subgroup V) => μ (v : V) [k])
      ⟨(hμc [k]).comp continuous_subtype_val, fun u v => magnus_singleton_mul_subgroup hg μ hμc hμ0 hμm hμg u v k⟩ m
    simp only [hμg] at h4
    rw [h4]
    simp [wordSeriesOnePlusX]
  have hc0 : ∀ l j, coeff 0 (U σ l j) = μ (ρ σ (surfaceBasisTop gen j : V)) [l] := by
    intro l j
    rw [hUU σ hσ l j, foxMatrix_apply hg hK σ hσ, coeff_zero_foxDerivative_eq_magnus hg μ hμc hμ0 hμm hμg]
    rfl
  have hc1 : ∀ k l j, coeff (Finsupp.single k 1) (U σ l j) = μ (ρ σ (surfaceBasisTop gen j : V)) [k, l] := by
    intro k l j
    rw [hUU σ hσ l j, foxMatrix_apply hg hK σ hσ, coeff_single_foxDerivative_eq_magnus hg μ hμc hμ0 hμm hμg]
    rfl
  have hA1 : ∀ w j, A σ w ⟨[j], by simp⟩ = μ (ρ σ (surfaceBasisTop gen j : V)) w.1 := by
    intro w j
    rw [hA σ _ w, hμg, sum_mul_wordSeriesOnePlusX]
  have hA2 : ∀ w m j, A σ w ⟨[m, j], by simp⟩ =
      μ (ρ σ ((surfaceBasisTop gen m : V) * surfaceBasisTop gen j)) w.1 - μ (ρ σ (surfaceBasisTop gen m : V)) w.1 -
        μ (ρ σ (surfaceBasisTop gen j : V)) w.1 := by
    intro w m j
    rw [hA σ _ w, hμm, hμg, hμg, sum_mul_wordSeriesMul_onePlusX, hA1, hA1]
    ring
  funext w w'
  obtain ⟨w, hw1, hw2⟩ := w
  obtain ⟨w', hw1', hw2'⟩ := w'
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · simp at hw1
  · rcases w' with _ | ⟨m, _ | ⟨j, _ | ⟨_, _⟩⟩⟩
    · simp at hw1'
    · rw [hA1 ⟨[x], hw1, hw2⟩ m]
      show _ = coeff 0 (U σ x m)
      rw [hc0]
    · rw [hA2 ⟨[x], hw1, hw2⟩ m j]
      show _ = (0 : ℤ_[p])
      rw [hρm, wordSeriesMul_singleton_of_nil_eq_one _ _ (hμ0 _) (hμ0 _)]
      ring
    · simp only [List.length_cons] at hw2'
      omega
  · rcases w' with _ | ⟨m, _ | ⟨j, _ | ⟨_, _⟩⟩⟩
    · simp at hw1'
    · rw [hA1 ⟨[x, y], hw1, hw2⟩ m]
      show _ = coeff (Finsupp.single x 1) (U σ y m)
      rw [hc1]
    · rw [hA2 ⟨[x, y], hw1, hw2⟩ m j]
      show _ = coeff 0 (U σ y j) * a σ m x
      rw [hρm, wordSeriesMul_pair_of_nil_eq_one _ _ (hμ0 _) (hμ0 _), hc0, ← hab]
      ring
    · simp only [List.length_cons] at hw2'
      omega
  · simp only [List.length_cons] at hw2
    omega

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
