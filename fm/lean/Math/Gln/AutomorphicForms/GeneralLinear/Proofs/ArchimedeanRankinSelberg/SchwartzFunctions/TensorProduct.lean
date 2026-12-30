import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzTensorDerivativeBounds
open GeneralLinearForms.ArchimedeanRankinSelberg

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem dcomp (X : 𝓢(E, ℂ)) (g : G →L[ℝ] E) (hg : ‖g‖ ≤ 1) (i : ℕ) (p : G) :
    ‖iteratedFDeriv ℝ i (X ∘ g) p‖ ≤ ‖iteratedFDeriv ℝ i X (g p)‖ := by
  rw [g.iteratedFDeriv_comp_right (X.smooth ⊤) p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hg

theorem main : SchwartzTensorProduct := by
  intro E F _ _ _ _ _ _ X Y
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X ∘ (ContinuousLinearMap.fst ℝ E F)) := (X.smooth ⊤).comp (ContinuousLinearMap.fst ℝ E F).contDiff
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y ∘ (ContinuousLinearMap.snd ℝ E F)) := (Y.smooth ⊤).comp (ContinuousLinearMap.snd ℝ E F).contDiff
  refine ⟨⟨fun p => (X ∘ (ContinuousLinearMap.fst ℝ E F)) p * (Y ∘ (ContinuousLinearMap.snd ℝ E F)) p, hf.mul hg, fun k n => ?_⟩, fun p => rfl⟩
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (SchwartzMap.seminorm ℝ k i X * SchwartzMap.seminorm ℝ 0 (n - i) Y
    + SchwartzMap.seminorm ℝ 0 i X * SchwartzMap.seminorm ℝ k (n - i) Y), fun p => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hf hg p (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a1 := dcomp X (ContinuousLinearMap.fst ℝ E F) (ContinuousLinearMap.norm_fst_le ..) i p
  have a2 := dcomp Y (ContinuousLinearMap.snd ℝ E F) (ContinuousLinearMap.norm_snd_le ..) (n - i) p
  change _ ≤ ‖iteratedFDeriv ℝ i (⇑X) p.1‖ at a1
  change _ ≤ ‖iteratedFDeriv ℝ (n - i) (⇑Y) p.2‖ at a2
  have x1 := SchwartzMap.le_seminorm ℝ k i X p.1
  have x0 := SchwartzMap.le_seminorm ℝ 0 i X p.1
  have y1 := SchwartzMap.le_seminorm ℝ k (n - i) Y p.2
  have y0 := SchwartzMap.le_seminorm ℝ 0 (n - i) Y p.2
  rw [pow_zero, one_mul] at x0 y0
  set A := ‖iteratedFDeriv ℝ i (⇑X ∘ ⇑(ContinuousLinearMap.fst ℝ E F)) p‖
  set B := ‖iteratedFDeriv ℝ (n - i) (⇑Y ∘ ⇑(ContinuousLinearMap.snd ℝ E F)) p‖
  set A' := ‖iteratedFDeriv ℝ i (⇑X) p.1‖
  set B' := ‖iteratedFDeriv ℝ (n - i) (⇑Y) p.2‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hp : ‖p‖ ^ k ≤ ‖p.1‖ ^ k + ‖p.2‖ ^ k := by
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · rw [Prod.norm_def, max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [Prod.norm_def, max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have key : ‖p‖ ^ k * (A * B) ≤ SchwartzMap.seminorm ℝ k i X * SchwartzMap.seminorm ℝ 0 (n - i) Y
      + SchwartzMap.seminorm ℝ 0 i X * SchwartzMap.seminorm ℝ k (n - i) Y := by
    calc ‖p‖ ^ k * (A * B) ≤ (‖p.1‖ ^ k + ‖p.2‖ ^ k) * (A' * B') := by gcongr
      _ = (‖p.1‖ ^ k * A') * B' + A' * (‖p.2‖ ^ k * B') := by ring
      _ ≤ _ := by gcongr
  calc ‖p‖ ^ k * ((n.choose i : ℝ) * A * B) = (n.choose i : ℝ) * (‖p‖ ^ k * (A * B)) := by ring
    _ ≤ _ := by gcongr

end GeneralLinearForms.Proofs₂.SchwartzTensorDerivativeBounds
