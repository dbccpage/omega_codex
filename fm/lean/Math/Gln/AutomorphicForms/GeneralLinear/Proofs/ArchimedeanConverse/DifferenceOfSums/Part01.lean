import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.DifferenceOfSums.UnipotentDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → St_blk → StrongApproximationOffPlace → CongruenceTranslatePrescribedContent → ContentFunctionRules → St_D0 := by
  intro hbas hcmp _ hblk hcru hln hph k _ _ m T M A u c c' hm hT hM hA hFx hG1 hTw hu hD y
  have hb := hbas k
  have hc := hcmp k (m + 1)
  obtain ⟨t₀, c₀, hc0, ht0, htw⟩ := hTw
  have P := hph k m T M A (by omega) hT hM hFx hG1
  have h0 : (⟨0, by omega⟩ : Fin (m + 1)).val = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin (m + 1)).val = 1 := rfl
  have L : ∀ (y : G k (m + 1)) z, ∃ γ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ) ∧ IsLastRowContentOff T (rat γ * y) z := fun y z => by
    obtain ⟨γ, g1, g2, _⟩ := hln k m T M y z u (fun _ => 1) (by omega) hT hM hu (by simp)
    exact ⟨γ, g1, g2⟩
  have lmul : ∀ (v : Pl k) (x y : GL (Fin (m + 1)) (v.adicCompletion k)), lastRow₄ (x * y) = lastRow₄ x ᵥ* y.val :=
    fun v => (hblk _ m 1 0 0).2.2.2.2.2.2
  have tw : ∀ t, (∀ v ∈ T, ‖ArchimedeanConverse.cv v (t - t₀)‖ ≤ ‖pv v M.val‖) → ∀ c y, TranslateValueAtContent T M A c (rat (x01 (m + 1) t) * y) = c₀ * TranslateValueAtContent T M A c y := by
    intro t ht c y
    have ht1 : ∀ v ∈ T, ‖ArchimedeanConverse.cv v t‖ ≤ 1 := fun v hv => by
      have e : ArchimedeanConverse.cv v t = ArchimedeanConverse.cv v (t - t₀) + ArchimedeanConverse.cv v t₀ := by simp [ArchimedeanConverse.cv, map_sub]
      rw [e]
      exact um hb v _ _ ((ht v hv).trans (hM v hv).le) (ht0 v hv)
    obtain ⟨γ, g1, g2⟩ := L y c
    have g1' := cong_conj hb hc h0 h1 T (M ^ 2) γ t ht1 g1
    have e : rat (x01 (m + 1) t * γ * (x01 (m + 1) t)⁻¹) * (rat (x01 (m + 1) t) * y) = rat (x01 (m + 1) t) * (rat γ * y) := by
      simp only [map_mul, map_inv]; group
    have g2' : IsLastRowContentOff T (rat (x01 (m + 1) t * γ * (x01 (m + 1) t)⁻¹) * (rat (x01 (m + 1) t) * y)) c := by
      intro v hv
      rw [e, map_mul, lmul, gv_rat_x01_eq_x01_cv, lrow_x01_eq_lrow_one (by omega), ← lmul, one_mul]
      exact g2 v hv
    rw [((P c _).1 _ g1').1 g2', e, htw t ht, ((P c y).1 γ g1).1 g2]
  have inf : ∀ c, ∃ γ : GL (Fin (m + 1)) k, ∀ e, TranslateValueAtContent T M A c (jE e * y) = A (rat γ * (jE e * y)) := by
    intro c
    obtain ⟨γ, g1, g2⟩ := L y c
    refine ⟨γ, fun e => ((P c _).1 γ g1).1 fun v hv => ?_⟩
    have := g2 v hv
    rw [map_mul] at this
    rw [map_mul, map_mul, (hc.jE e).2 v, one_mul]
    exact this
  obtain ⟨γ, hγ⟩ := inf c
  obtain ⟨γ', hγ'⟩ := inf c'
  let F : EE k → ℂ := fun s => A (rat γ' * (jE (x01 (m + 1) s) * y)) - A (rat γ * (jE (x01 (m + 1) s) * y))
  have hj : Continuous fun s : EE k => (jE (x01 (m + 1) s) * y : G k (m + 1)) :=
    (hc.cont.2.1.comp continuous_elementaryUnipotent).mul continuous_const
  have hFc : Continuous F := (hA.comp (continuous_const.mul hj)).sub (hA.comp (continuous_const.mul hj))
  have hF : ∀ s, F s = ContentDifference T M A c c' (jE (x01 (m + 1) s) * y) := fun s => by
    show _ = TranslateValueAtContent T M A c' _ - TranslateValueAtContent T M A c _
    rw [hγ, hγ']
  have key : ∀ δ : ℝ, 0 < δ → ∃ s : EE k, ‖s‖ ≤ δ ∧ F s = c₀ * ContentDifference T M A c c' y := by
    intro δ hδ
    obtain ⟨t, t1, t2, t3⟩ := exists_rational_approximation hcru hb hc h0 h1 T M u y t₀ δ hu hδ
    obtain ⟨κ, k1, k2, k3⟩ := dec hc T u y t t3
    refine ⟨_, t1, ?_⟩
    have e1 : ContentDifference T M A c c' (rat (x01 (m + 1) t) * y) = c₀ * ContentDifference T M A c c' y := by
      simp only [ContentDifference, tw t t2]; ring
    rw [hF, ← e1, k3, hD]
    simp only [ContentDifference, (P _ _).2 κ k1 k2]
  have hcl : IsClosed {s | F s = c₀ * ContentDifference T M A c c' y} := isClosed_eq hFc continuous_const
  have hmem : (0 : EE k) ∈ {s | F s = c₀ * ContentDifference T M A c c' y} := by
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, s1, s2⟩ := key (ε / 2) (half_pos hε)
    exact ⟨s, s2, by rw [dist_zero_left]; linarith⟩
  have h2 : ContentDifference T M A c c' y = c₀ * ContentDifference T M A c c' y := by
    have := hF 0
    rw [elementaryUnipotent_zero, map_one, one_mul] at this
    exact this.symm.trans hmem
  have h3 : (1 - c₀) * ContentDifference T M A c c' y = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hc0
  · exact h

end GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
