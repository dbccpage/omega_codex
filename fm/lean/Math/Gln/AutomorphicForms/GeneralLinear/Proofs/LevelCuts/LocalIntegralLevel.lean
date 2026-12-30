import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.RightTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntegralLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm act_cont avg_sum)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_one)
open GeneralLinearForms.Proofs₂.TestMeasureVanishing (near_mk z00 z00_sum_rightTranslate mul_mem_center_mul_mirabolic)

theorem level_singleton_of_level {k : Type} [Field k] [NumberField k] {n : ℕ} {u₀ : Pl k} {M M₀ : (Ad k)ˣ} (nM : pv u₀ M₀.val = pv u₀ M.val)
    (T : Set (Pl k)) (hu : u₀ ∈ T) {Λ : G k n → ℂ}
    (h : Lev T M Λ) : Lev (({u₀} : Finset (Pl k)) : Set (Pl k)) M₀ Λ := by
  intro y g hy
  refine h y g (near_mk T M y (archComponent_eq_one_of_near_zero₃ hy) fun v => ?_)
  by_cases hv : v = u₀
  · subst hv
    refine Or.inr ⟨hu, (hy.2.2 v).1, fun a b => ?_⟩
    rw [← nM]; exact (hy.2.2 v).2 a b
  · exact Or.inl (hy.2.1 v (by simpa using hv))

theorem main : ConverseTheoremPreliminaries.St_base → EisensteinSums.MirabolicCoefficientProperties → LocalZetaFunction.ModulusWithGivenComponent → LevelCuts.St_cut → LevelCuts.UnipotentTranslateOperatorAtPlace := by
  intro hB hC hmod hcut k _ _ _ _ A S M _ hD _ m u₀ hu
  have hL : RecurrencesAndSeparation.CoefficientTranslationLinearity := GeneralLinearForms.Proofs₂.WhittakerCoefficientLinearity.main hB.bas hB.cmp hB.avg hB.psi hB.ln hB.chr hB.cusp hB.mat hB.co1 hB.co2 hC
  have C := hB.cmp k (m + 1)
  have hM := hD.2.1
  obtain ⟨M₀, hM₀, nM⟩ := hmod k u₀ (pv u₀ M.val) (M.isUnit.map (pv u₀)).ne_zero (hM.2.1 u₀)
  have hD₀ : IsModulusBelowDifferent {u₀} M₀ := ⟨⟨u₀, by simp⟩, by simpa using hM₀, fun D hd v hv => by
    rw [Finset.mem_singleton.1 hv, nM]; exact hD.2.2 D hd u₀ hu⟩
  obtain ⟨μ₀, U, -, -, hsup, hU, hdec, hΛ⟩ := hcut k m {u₀} M₀ hD₀
  have npow : ∀ (N : (Ad k)ˣ) v, ‖pv v (N ^ 5 ^ m).val‖ = ‖pv v N.val‖ ^ 5 ^ m := fun N v => by
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  have le1 : ∀ v, ‖pv v (M ^ 5 ^ m).val‖ ≤ ‖pv v M.val‖ := fun v => by
    rw [npow]; exact pow_le_of_le_one (norm_nonneg _) (hM.2.1 v) (by positivity)
  have hne : ∀ v, v ∉ (S : Set (Pl k)) → v ≠ u₀ := fun v hv e => hv (by rw [e]; exact hu)
  refine ⟨μ₀, hsup, fun Λ hl y g hy => ?_, fun Λ hT hl hn => ?_, fun Θ hc hi hl ν hν => ?_⟩
  · obtain ⟨j1, j2, j3⟩ := C.jF u₀ (gv u₀ y)
    have y1 : glInfiniteComponent y = 1 := archComponent_eq_one_of_near_zero₃ hy
    have n0 : Near (({u₀} : Finset (Pl k)) : Set (Pl k)) 0 (M₀ ^ 5 ^ m) (finitePlaceEmbedding u₀ (gv u₀ y)) := by
      refine near_mk _ _ _ j1 fun v => ?_
      by_cases hv : v = u₀
      · subst hv
        refine Or.inr ⟨by simp, by rw [j2]; exact (hy.2.2 v).1, fun a b => ?_⟩
        rw [j2]; refine ((hy.2.2 v).2 a b).trans ?_
        rw [npow, npow, nM]
      · exact Or.inl (j3 v hv)
    have n1 : Near (S : Set (Pl k)) 0 M ((finitePlaceEmbedding u₀ (gv u₀ y))⁻¹ * y) := by
      refine near_mk _ _ _ (by rw [map_mul, map_inv, j1, y1]; simp) fun v => ?_
      by_cases hv : v = u₀
      · subst hv; exact Or.inl (by rw [map_mul, map_inv, j2, inv_mul_cancel])
      · have e : gv v ((finitePlaceEmbedding u₀ (gv u₀ y))⁻¹ * y) = gv v y := by rw [map_mul, map_inv, j3 v hv]; simp
        rw [e]
        by_cases hs : v ∈ (S : Set (Pl k))
        · exact Or.inr ⟨hs, (hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (le1 v)⟩
        · exact Or.inl (hy.2.1 v hs)
    have e0 : ∀ η ∈ μ₀.support, Λ (g * y * η) = Λ (g * finitePlaceEmbedding u₀ (gv u₀ y) * η) := by
      intro η hη
      have hc : (finitePlaceEmbedding u₀ (gv u₀ y))⁻¹ * y * η = η * ((finitePlaceEmbedding u₀ (gv u₀ y))⁻¹ * y) := by
        refine comm hB.cmp (Or.inl (archComponent_eq_one_of_near_zero₃ n1)) fun v => ?_
        by_cases hv : v = u₀
        · subst hv; exact Or.inl (by rw [map_mul, map_inv, j2, inv_mul_cancel])
        · exact Or.inr ((hsup η hη).1.2 v (by simpa using hv))
      rw [← hl _ (g * finitePlaceEmbedding u₀ (gv u₀ y) * η) n1, mul_assoc _ η, ← hc]
      congr 1; group
    rw [← (hΛ Λ (level_singleton_of_level nM S hu hl)).1 _ g n0, act_eq, act_eq]
    exact Finset.sum_congr rfl fun η hη => by rw [e0 η hη]
  · have q1 : IsUnipotentFromRow m (1 : G k (m + 1)) := fun a b _ _ => by rw [Units.val_one, Matrix.one_apply]
    obtain ⟨b, η', hη', hb, hbn, e⟩ := hdec 1 (near_one _ _) q1
    have hT' : IsPartialWhittakerType 1 ({u₀} : Finset (Pl k)) 0 Λ := fun y g hz ho =>
      hT y g hz ⟨ho.1, fun v hv => ho.2 v (by simpa using hne v hv)⟩
    have := (((hΛ Λ (level_singleton_of_level nM S hu hl)).2 1 1 ⟨map_one _, fun v _ => map_one _⟩ q1 (fun u _ => map_one _)).2 hT').1
      b η' hη' hb e
    rw [mul_one, mul_one] at this
    rw [this]
    have h2 := level_singleton_of_level nM S hu hl b 1 hbn
    rw [one_mul] at h2
    rwa [h2]
  · have z := z00 hB hC hL hc hi (level_singleton_of_level nM Set.univ (Set.mem_univ _) hl)
      (fun Λ h g x a b c => ((hΛ Λ h).2 g x a b c).1)
    refine z00_sum_rightTranslate hB hL (act_cont μ₀ hc) z ν fun g hg y hy u hu' => ?_
    rw [Finset.mem_singleton.1 hu', map_mul]
    exact mul_mem_center_mul_mirabolic hg (hν y hy)

end GeneralLinearForms.Proofs₂.LocalIntegralLevel
