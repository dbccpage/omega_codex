import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.SmoothOfDerivatives
import Gln.ArtinConjecture.GaloisFields.Adeles.OpenLevel.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix NumberField
noncomputable section
open scoped Classical Pointwise
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {N : ℕ} [IsTotallyComplex k]

theorem inf_T' (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (w : InfinitePlace k)
    (i j : Fin N) : ‖(((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w‖ ≤
      ‖LocalHarmonicAnalysis.FlathNumberField.matL t‖ := by
  have := inf_T e he t w i j
  rwa [InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply,
    (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)] at this

theorem archimedean_of_finitePart_eq_one (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))
    (ht : LocalHarmonicAnalysis.FlathNumberField.pF t = 1) : IsArchimedeanElement (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t)) := fun v => by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  show ((((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2) v = _
  rw [fin_T e he t ht]
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs <;> rfl

theorem htI_T (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (h : ℝ)
    (hS : UnitaryConverseTheorem.A.IsArchimedeanOfSize t h) :
    htI (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t)) ≤ (1 + 2 * Fintype.card (InfinitePlace k) * N ^ 2) * Real.exp h := by
  obtain ⟨-, hh0, h3, h4⟩ := hS
  have hinv : (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t))⁻¹ = e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t⁻¹) := by rw [adelicGroupTransfer_inv, map_inv]
  have he1 : 1 ≤ Real.exp h := Real.one_le_exp hh0
  unfold htI
  rw [hinv]
  calc 1 + ∑ w : InfinitePlace k, ∑ i : Fin N, ∑ j : Fin N,
        (‖(((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w‖ +
          ‖(((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t⁻¹) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w‖)
      ≤ 1 + ∑ _w : InfinitePlace k, ∑ _i : Fin N, ∑ _j : Fin N, (Real.exp h + Real.exp h) := by
        gcongr with w _ i _ j _
        · exact (inf_T' e he t w i j).trans h3
        · exact (inf_T' e he t⁻¹ w i j).trans h4
    _ = 1 + 2 * Fintype.card (InfinitePlace k) * N ^ 2 * Real.exp h := by simp; ring
    _ ≤ _ := by nlinarith

theorem smoothOfGoodTransport_of (hL : ArtinGalois.AutomorphicHeckeAnalysis.LevelSubgroupOpen.LevelNeighbourhoodOpen) : ArtinGalois.AutomorphicHeckeAnalysis.Mo.SmoothOfGoodTransport := by
  intro k _ _ _ r Z hr e φ he hG
  obtain ⟨hs, hQ, ⟨L, hL0, hLev⟩, hgr⟩ := hG
  refine smooth_of_smoothAlong_of_level_of_growth e he φ hs ?_ ?_
  · obtain ⟨U, hUo, hU1, hU⟩ := hL k r L hL0
    exact ⟨U, hUo, hU1, fun u hu hf g => hLev u hf (hU u hu) g⟩
  · intro Ω₁ Ω₂ h1 h2
    obtain ⟨A, hA⟩ := hgr (Ω₁ ∪ Ω₂) (h1.union h2)
    set Kt : ℝ := 1 + 2 * Fintype.card (InfinitePlace k) * r ^ 2 with hKt
    have hKt1 : 1 ≤ Kt := by
      have : (0 : ℝ) ≤ 2 * Fintype.card (InfinitePlace k) * r ^ 2 := by positivity
      rw [hKt]; linarith
    refine ⟨max A 0, le_max_right _ _, fun m => ?_⟩
    obtain ⟨C, hC⟩ := hA m
    refine ⟨max C 0 * max 1 (Kt ^ A), fun x hx y hy t h hS => ?_⟩
    have h1' := hC x (Or.inl hx) y (Or.inr hy) _ (archimedean_of_finitePart_eq_one e he t hS.1)
    have hI1 : 1 ≤ htI (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t)) := by
      unfold htI
      have : 0 ≤ ∑ w : InfinitePlace k, ∑ i : Fin r, ∑ j : Fin r,
          (‖(((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 w‖ +
            ‖((((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t))⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 w‖) := by positivity
      linarith
    have hh0 : 0 ≤ h := hS.2.1
    have hpow : htI (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t)) ^ A ≤ max 1 (Kt ^ A) * Real.exp (max A 0 * h) := by
      rcases le_or_gt 0 A with hA0 | hA0
      · have hb := htI_T e he t h hS
        calc htI (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t)) ^ A ≤ (Kt * Real.exp h) ^ A :=
              Real.rpow_le_rpow (by linarith) hb hA0
          _ = Kt ^ A * Real.exp (h * A) := by
              rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
          _ ≤ max 1 (Kt ^ A) * Real.exp (max A 0 * h) := by
              rw [max_eq_left hA0, mul_comm h A]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      · rw [max_eq_right hA0.le, zero_mul, Real.exp_zero, mul_one]
        exact (Real.rpow_le_one_of_one_le_of_nonpos hI1 hA0.le).trans (le_max_left _ _)
    calc _ ≤ C * htI (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t)) ^ A := h1'
      _ ≤ max C 0 * htI (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t)) ^ A :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max C 0 * (max 1 (Kt ^ A) * Real.exp (max A 0 * h)) :=
          mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      _ = _ := by ring

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
