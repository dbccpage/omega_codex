import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.WordLevel
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

lemma zero_mem_hilbertSpace {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : Z.InPoincareClosure Sg 0 := by
  have hP : Z.P 0 = 0 := by funext g; simp [Fix.P]
  refine ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ _ => rfl, MemLp.zero, fun e he =>
    ⟨0, continuous_const, HasCompactSupport.zero, fun _ _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩⟩
  rw [hP, sub_zero, eLpNorm_zero]
  exact bot_le

variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma evalWords_mem_hilbertSpace (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
    (hLin : ∀ (w₁ w₂ : RamanujanSelberg.G k r → ℂ) (c : ℂ), Z.InPoincareClosure Sg w₁ → Z.InPoincareClosure Sg w₂ → Z.InPoincareClosure Sg (w₁ + c • w₂))
    (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (h : ∀ q ∈ s, Z.InPoincareClosure Sg (der q.2 w)) : Z.InPoincareClosure Sg (ev s w) := by
  induction s with
  | nil => exact zero_mem_hilbertSpace Z Sg
  | cons q s ih =>
    have e : ev (q :: s) w = ev s w + q.1 • der q.2 w := by
      funext g; rw [ev_cons]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact hLin _ _ _ (ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) (h q List.mem_cons_self)

end ArtinGaloisProofs.CapelliSmoothing

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.capReg_of : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.InHLin → ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.CapReg := by
  intro hLin hSpaceStableUnderDerivatives k _ _ r Z hr
  refine ⟨r, fun p cj u => ⟨ArtinGaloisProofs.CapelliSmoothing.cN (ArtinGaloisProofs.CapelliSmoothing.capList (r := r) p cj u),
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨q', -, rfl⟩; exact norm_nonneg _),
    fun Sg w L j B hH hLev hB hSob => ?_⟩⟩
  have hcr : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.HasContinuousRightDerivatives (j + r) w := ArtinGaloisProofs.CapelliSmoothing.differentiable_order_of_sobolevBound hSob le_rfl
  rw [ArtinGaloisProofs.CapelliSmoothing.cap_eq p cj u (j + r) w (by omega) hcr]
  refine ⟨ArtinGaloisProofs.CapelliSmoothing.evalWords_mem_hilbertSpace Z Sg (fun w₁ w₂ c h1 h2 => hLin k r Z hr Sg w₁ w₂ c h1 h2) _ w
    (fun q hq => hSpaceStableUnderDerivatives k r Z hr Sg w q.2 B hH (ArtinGaloisProofs.CapelliSmoothing.sobolevBound_mono hSob
      (by have := ArtinGaloisProofs.CapelliSmoothing.capList_len p cj u q hq; omega) le_rfl)),
    ArtinGaloisProofs.CapelliSmoothing.lev_ev L w hLev _, ?_⟩
  exact ArtinGaloisProofs.CapelliSmoothing.sobolevBound_evalWords Z j r w _ (ArtinGaloisProofs.CapelliSmoothing.capList_len p cj u) B hB hSob
