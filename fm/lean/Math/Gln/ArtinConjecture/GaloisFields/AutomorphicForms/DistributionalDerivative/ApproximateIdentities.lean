import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DistributionalDerivative.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.Smoothing
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Complex Topology MeasureTheory Metric Filter Set
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.OneParameterDerivative
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.SmoothL2Approximation ArtinGaloisProofs.EigenfunctionModule₂

theorem testApproximateIdentities_holds : ArtinGalois.AutomorphicHeckeAnalysis.TestApproximateIdentities := by
  intro hU k _ _ r Z hr Sg a
  have := Z.h
  obtain ⟨N0, hN0, hvN0⟩ := exists_N0 (k := k) Sg
  have hNn : ∀ j : ℕ, 0 < N0 ^ (j + 1) := fun j => pow_pos hN0 _
  have hρ : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  refine ⟨fun n => al Z.μ Sg (N0 ^ (n + 1)) (1 / ((n : ℝ) + 1)) (hρ n), fun n s => ⟨?_, ?_⟩, fun K hK hKinv g => ?_⟩
  · exact testFunction_of_isCongruenceTestFunction (hNn n) (isCongruenceTestFunction_translate (hNn n) (IsF_al _ _ _ _ _) _ _) (tr_cpt (hasCompactSupport_al _ _ (hNn n) _ _) _)
  · exact testFunction_lieDerivative (hNn n) (isCongruenceTestFunction_translate (hNn n) (IsF_al _ _ _ _ _) _ _) (tr_cpt (hasCompactSupport_al _ _ (hNn n) _ _) _) a
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hKg : Continuous fun h : RamanujanSelberg.G k r => K (g * h) := hK.comp (continuous_const.mul continuous_id)
  let O : Set (RamanujanSelberg.G k r) := {h | dist (K (g * h)) (K g) < ε / 2}
  have hO : IsOpen O := isOpen_lt (hKg.dist continuous_const) continuous_const
  let C : ℕ → Set (RamanujanSelberg.G k r) := fun j => Bd Sg (N0 ^ (j + 1)) (1 / ((j : ℝ) + 1))
  have hCa : ∀ i j, i ≤ j → C j ⊆ C i := by
    intro i j hij g hg
    obtain ⟨hn, hU⟩ := hg
    have hρ' : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    refine ⟨fun w' a b => ⟨(hn w' a b).1.trans hρ', (hn w' a b).2.trans hρ'⟩, fun v => ⟨(hU v).1, fun hv a b => ?_⟩⟩
    refine ((hU v).2 hv a b).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow]
    exact pow_le_pow_right_of_le_one' (valued_natCast_le_one₃ v N0) (Nat.succ_le_succ hij)
  have hInt : ∀ x ∈ ⋂ j, C j, O ∈ 𝓝 x := by
    intro x hx
    refine hO.mem_nhds ?_
    have hx' : ∀ j, x ∈ C j := mem_iInter.1 hx
    have hA : ArchimedeanCoordinates x = archTupleOne k r := by
      funext w' a b
      have hle : ∀ n : ℕ, ‖ArchimedeanCoordinates x w' a b - archTupleOne k r w' a b‖ ≤ 1 / ((n : ℝ) + 1) := fun n => ((hx' n).1 w' a b).1
      exact sub_eq_zero.1 (norm_eq_zero.1 (eq_zero_of_le_inv (norm_nonneg _) hle))
    have h3 : ∀ v ∈ Sg, cpt v x = 1 := by
      intro v hv
      refine Units.ext (Matrix.ext fun a b => ?_)
      have hle : ∀ n : ℕ, Valued.v ((cpt v x).val a b - (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) a b) ≤
          Valued.v (N0 : v.adicCompletion k) ^ (n + 1) := fun n => by
        have := ((hx' n).2 v).2 hv a b
        rwa [Nat.cast_pow, map_pow] at this
      have := val_zero_of (v := v) (hvN0 v hv) hle
      rw [Valuation.zero_iff, sub_eq_zero] at this
      rw [this, Units.val_one]
    have hs := stab hK hKinv x (fst_of_Ac x hA) (fst_of_Ac x⁻¹ (Ac_inv_of hA)) (fun v => ((hx' 0).2 v).1) h3 g
    show dist (K (g * x)) (K g) < ε / 2
    rw [hs, dist_self]; positivity
  obtain ⟨j, hj⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact' (V := C)
    (fun i j => ⟨max i j, hCa _ _ (le_max_left _ _), hCa _ _ (le_max_right _ _)⟩)
    (fun j => Bd_cpt Sg _ (hNn j) _) (fun j => Bd_closed Sg _ (hNn j) _) hInt
  refine ⟨j, fun n hn => ?_⟩
  set β := al Z.μ Sg (N0 ^ (n + 1)) (1 / ((n : ℝ) + 1)) (hρ n) with hβdef
  have hβc : Continuous β := continuous_normalizedBump _ _ (hNn n) _ _
  have hβs : HasCompactSupport β := hasCompactSupport_al _ _ (hNn n) _ _
  have hI1 : ∫ h, β h ∂Z.μ = 1 := integral_normalizedBump _ _ (hNn n) _ _
  have hI2 : ∫ h, ‖β h‖ ∂Z.μ = 1 := integral_norm_al_eq_one _ _ (hNn n) _ _
  have hsub : ∀ h, β h ≠ 0 → h ∈ O := fun h hh => hj (hCa j n hn (al_ne hh))
  have i1 : Integrable (fun h => β h * K (g * h)) Z.μ :=
    (hβc.mul hKg).integrable_of_hasCompactSupport hβs.mul_right
  have i2 : Integrable (fun h => β h * K g) Z.μ :=
    (hβc.mul continuous_const).integrable_of_hasCompactSupport hβs.mul_right
  have eq : ∫ h, β h * (K (g * h) - K g) ∂Z.μ = Z.R β K g - K g := by
    simp only [mul_sub]
    rw [integral_sub i1 i2, integral_mul_const, hI1, one_mul]
    rfl
  have hb : ∀ h, ‖β h * (K (g * h) - K g)‖ ≤ ‖β h‖ * (ε / 2) := by
    intro h
    rw [norm_mul]
    by_cases hh : β h = 0
    · simp [hh]
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := hsub h hh
      rw [← dist_eq_norm]; exact this.le
  rw [dist_eq_norm, ← eq]
  calc ‖∫ h, β h * (K (g * h) - K g) ∂Z.μ‖ ≤ ∫ h, ‖β h‖ * (ε / 2) ∂Z.μ :=
        norm_integral_le_of_norm_le
          ((hβc.norm.mul continuous_const).integrable_of_hasCompactSupport hβs.norm.mul_right) (ae_of_all _ hb)
    _ = ε / 2 := by rw [integral_mul_const, hI2, one_mul]
    _ < ε := by linarith

end ArtinGaloisProofs.OneParameterDerivative
