import Gln.Functoriality.TensorProducts.ExactParameter.PureTensors
open NumberField Filter
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.E0
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicRepComparison (AtI)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem ent_le_op {𝕜 : Type} [NormedField 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) (i j : Fin m) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
  exact_mod_cast h
theorem nI_le_norm_rI (h : ArchimedeanGL₃ K m) : UnitaryConverseTheorem.nI ((h, 1) : UnitaryConverseTheorem.GLAdeles K m) ≤ ‖rI h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  show ‖((fun w => (h.1 w).val i j, fun w => (h.2 w).val i j) : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K)‖ ≤ _
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_)
  · exact (ent_le_op _ i j).trans ((norm_le_pi_norm (fun w => ((h.1 w).val : Matrix (Fin m) (Fin m) ℝ)) w).trans
      (norm_fst_le (rI h)))
  · exact (ent_le_op _ i j).trans ((norm_le_pi_norm (fun w => ((h.2 w).val : Matrix (Fin m) (Fin m) ℂ)) w).trans
      (norm_snd_le (rI h)))
theorem hI_le_ht (h : ArchimedeanGL₃ K m) : UnitaryConverseTheorem.hI ((h, 1) : UnitaryConverseTheorem.GLAdeles K m) ≤ ArchimedeanWhittakerTheory.ht h := by
  have e : ((h, 1) : UnitaryConverseTheorem.GLAdeles K m)⁻¹ = (h⁻¹, 1) := by simp
  unfold UnitaryConverseTheorem.hI ArchimedeanWhittakerTheory.ht
  rw [e]
  linarith [nI_le_norm_rI h, nI_le_norm_rI h⁻¹]
theorem mod_of_moderateGrowth {φ : AutomorphicRepComparison.Fa K m} (hf : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth φ) : AutomorphicRepComparison.Mod φ := fun g => by
  obtain ⟨C, A, hC⟩ := hf {g.2} isCompact_singleton
  set c := 1 + m * UnitaryConverseTheorem.nI g + m * UnitaryConverseTheorem.nI g⁻¹ with hc
  have c1 : 1 ≤ c := by
    have := UnitaryConverseTheorem.Cp.MirabolicAutomorphy.archimedeanNorm_nonneg g; have := UnitaryConverseTheorem.Cp.MirabolicAutomorphy.archimedeanNorm_nonneg g⁻¹; have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  refine ⟨max C 0 * max 1 (c ^ A), ⌈A⌉₊, fun h => ?_⟩
  have a2 : (g * ((h, 1) : UnitaryConverseTheorem.GLAdeles K m)).2 ∈ ({g.2} : Set _) := by simp
  have b := hC _ a2
  have h1 : 1 ≤ UnitaryConverseTheorem.hI (g * ((h, 1) : UnitaryConverseTheorem.GLAdeles K m)) := UnitaryConverseTheorem.hI_ge _
  have t1 : 1 ≤ ArchimedeanWhittakerTheory.ht h := by unfold ArchimedeanWhittakerTheory.ht; linarith [norm_nonneg (rI h), norm_nonneg (rI h⁻¹)]
  have hm : UnitaryConverseTheorem.hI (g * ((h, 1) : UnitaryConverseTheorem.GLAdeles K m)) ≤ c * ArchimedeanWhittakerTheory.ht h :=
    (UnitaryConverseTheorem.Cp.MirabolicAutomorphy.hI_mul g _).trans (mul_le_mul_of_nonneg_left (hI_le_ht h) (by linarith))
  have key : UnitaryConverseTheorem.hI (g * ((h, 1) : UnitaryConverseTheorem.GLAdeles K m)) ^ A ≤ max 1 (c ^ A) * ArchimedeanWhittakerTheory.ht h ^ ⌈A⌉₊ := by
    rcases le_or_gt A 0 with hA | hA
    · calc _ ≤ (1 : ℝ) := Real.rpow_le_one_of_one_le_of_nonpos h1 hA
        _ ≤ max 1 (c ^ A) * ArchimedeanWhittakerTheory.ht h ^ ⌈A⌉₊ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ t1)
    · calc _ ≤ (c * ArchimedeanWhittakerTheory.ht h) ^ A := Real.rpow_le_rpow (by linarith) hm hA.le
        _ = c ^ A * ArchimedeanWhittakerTheory.ht h ^ A := Real.mul_rpow (by linarith) (by linarith)
        _ ≤ max 1 (c ^ A) * ArchimedeanWhittakerTheory.ht h ^ ⌈A⌉₊ := mul_le_mul (le_max_right _ _) (UnitaryConverseTheorem.rpow_ceil t1 A)
            (Real.rpow_nonneg (by linarith) _) (by positivity)
  calc ‖φ (g * (h, 1))‖ ≤ C * UnitaryConverseTheorem.hI (g * ((h, 1) : UnitaryConverseTheorem.GLAdeles K m)) ^ A := b
    _ ≤ max C 0 * UnitaryConverseTheorem.hI (g * ((h, 1) : UnitaryConverseTheorem.GLAdeles K m)) ^ A :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    _ ≤ max C 0 * (max 1 (c ^ A) * ArchimedeanWhittakerTheory.ht h ^ ⌈A⌉₊) := mul_le_mul_of_nonneg_left key (le_max_right _ _)
    _ = _ := by ring
variable {P : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)} {Q : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)}
theorem finiteDimensional_span_compact_translates₂ (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) :
    FiniteDimensional ℂ (Submodule.span ℂ ((fun κ => rt κ F) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f, f', hf, hf', rfl⟩ := hF
    let U := fun w => Submodule.span ℂ ((fun k => rt k (f w)) '' (UnitaryMaximalCompact ℝ (Fin m) : Set (GL (Fin m) ℝ)))
    let U' := fun w => Submodule.span ℂ ((fun k => rt k (f' w)) '' (UnitaryMaximalCompact ℂ (Fin m) : Set (GL (Fin m) ℂ)))
    have : ∀ w, FiniteDimensional ℂ (U w) := fun w => (hP w _ (hf w)).2.1
    have : ∀ w, FiniteDimensional ℂ (U' w) := fun w => (hQ w _ (hf' w)).2.1
    let A := Submodule.span ℂ {F : (RP K → GL (Fin m) ℝ) → ℂ | ∃ a : RP K → GL (Fin m) ℝ → ℂ, (∀ i, a i ∈ U i) ∧
      F = fun x => ∏ i, a i (x i)}
    let B := Submodule.span ℂ {F : (CP K → GL (Fin m) ℂ) → ℂ | ∃ a : CP K → GL (Fin m) ℂ → ℂ, (∀ i, a i ∈ U' i) ∧
      F = fun x => ∏ i, a i (x i)}
    have : FiniteDimensional ℂ A := fd_pi U
    have : FiniteDimensional ℂ B := fd_pi U'
    have := finiteDimensional_span_mul_prod A B
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {F | ∃ a ∈ A, ∃ b ∈ B, F = fun x : ArchimedeanGL₃ K m => a x.1 * b x.2})
      (Submodule.span_le.2 ?_)
    rintro _ ⟨κ, hκ, rfl⟩
    obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hκ
    refine Submodule.subset_span ⟨_, Submodule.subset_span ⟨fun w => rt (κ.1 w) (f w), fun w =>
      Submodule.subset_span ⟨κ.1 w, (Subgroup.mem_pi Set.univ).1 h1 w (Set.mem_univ w), rfl⟩, rfl⟩,
      _, Submodule.subset_span ⟨fun w => rt (κ.2 w) (f' w), fun w =>
      Submodule.subset_span ⟨κ.2 w, (Subgroup.mem_pi Set.univ).1 h2 w (Set.mem_univ w), rfl⟩, rfl⟩, ?_⟩
    rfl
  | zero =>
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
    rintro _ ⟨κ, -, rfl⟩; simp
  | add a b _ _ ha hb =>
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun κ => rt κ a) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m))) ⊔
      Submodule.span ℂ ((fun κ => rt κ b) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) (Submodule.span_le.2 ?_)
    rintro _ ⟨κ, hκ, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨κ, hκ, rfl⟩) (Submodule.subset_span ⟨κ, hκ, rfl⟩)
  | smul c a _ ha =>
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun κ => rt κ a) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m))))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨κ, hκ, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨κ, hκ, rfl⟩)
theorem lieDeriv_linear_on_archimedeanTensorSubmodule (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) :
    (∀ w, ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∃ l : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (ArchimedeanGL₃ K m → ℂ), ∀ X,
      lieDerivativeAlong ((MonoidHom.fst _ _).comp (jR (ι := Fin m) w)) X F = l X) ∧
    ∀ w, ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∃ l : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] (ArchimedeanGL₃ K m → ℂ), ∀ X,
      lieDerivativeAlong ((MonoidHom.fst _ _).comp (jC (ι := Fin m) w)) X F = l X := by
  have L := archimedeanTensorSubmodule_lieDeriv_stable hP hQ
  refine ⟨fun w F hF => ?_, fun w F hF => ?_⟩
  · induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨f, f', hf, hf', rfl⟩ := hF
      refine ⟨((sR f f' w).restrictScalars ℝ).comp (AutomorphicRepresentationsGL.Loc.lX (hP w _ (hf w)).1), fun X => funext fun g => ?_⟩
      have := sR_has f f' w (hP w _ (hf w)).1 X g
      rw [sR_eq, Function.update_eq_self] at this
      exact this.deriv
    | zero => exact ⟨0, fun X => funext fun g => by simp [lieDerivativeAlong]⟩
    | add a b ma mb ha hb =>
      obtain ⟨la, ea⟩ := ha; obtain ⟨lb, eb⟩ := hb
      refine ⟨la + lb, fun X => funext fun g => ?_⟩
      have := ((L.1 w X a ma).2 g).add ((L.1 w X b mb).2 g)
      rw [LinearMap.add_apply, Pi.add_apply, ← ea, ← eb]
      exact this.deriv
    | smul c a ma ha =>
      obtain ⟨la, ea⟩ := ha
      refine ⟨c • la, fun X => funext fun g => ?_⟩
      have := ((L.1 w X a ma).2 g).const_mul c
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← ea]
      exact this.deriv
  · induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨f, f', hf, hf', rfl⟩ := hF
      refine ⟨((sC f f' w).restrictScalars ℝ).comp (AutomorphicRepresentationsGL.Loc.lX (hQ w _ (hf' w)).1), fun X => funext fun g => ?_⟩
      have := sC_has f f' w (hQ w _ (hf' w)).1 X g
      rw [sC_eq, Function.update_eq_self] at this
      exact this.deriv
    | zero => exact ⟨0, fun X => funext fun g => by simp [lieDerivativeAlong]⟩
    | add a b ma mb ha hb =>
      obtain ⟨la, ea⟩ := ha; obtain ⟨lb, eb⟩ := hb
      refine ⟨la + lb, fun X => funext fun g => ?_⟩
      have := (((L.2 w).1 X a ma).2 g).add (((L.2 w).1 X b mb).2 g)
      rw [LinearMap.add_apply, Pi.add_apply, ← ea, ← eb]
      exact this.deriv
    | smul c a ma ha =>
      obtain ⟨la, ea⟩ := ha
      refine ⟨c • la, fun X => funext fun g => ?_⟩
      have := (((L.2 w).1 X a ma).2 g).const_mul c
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← ea]
      exact this.deriv
end FontaineMazurTheory.E0
