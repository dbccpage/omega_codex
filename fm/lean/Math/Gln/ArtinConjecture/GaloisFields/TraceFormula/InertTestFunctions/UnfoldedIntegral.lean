import Gln.ArtinConjecture.GaloisFields.Parts.Unfi
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
  {m : ℕ}

instance (priority := 2000) measurableSpace_integralGL (n : ℕ) : MeasurableSpace (RamanujanSelberg.KO Q.x.v n) :=
  LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO Q.x n

theorem glIntegers_measure_univ_ne_zero_and_ne_top (n : ℕ) : Q.Dx.dk n Set.univ ≠ 0 ∧ Q.Dx.dk n Set.univ ≠ ⊤ := by
  have _ := Q.Dx.haarK n
  exact ⟨isOpen_univ.measure_ne_zero _ Set.univ_nonempty, isCompact_univ.measure_lt_top.ne⟩

theorem normalizedHaarMeasureGLIntegers_univ (n : ℕ) : normalizedHaarMeasureGLIntegers Q n Set.univ = 1 := by
  simp only [normalizedHaarMeasureGLIntegers, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (glIntegers_measure_univ_ne_zero_and_ne_top Q n).1 (glIntegers_measure_univ_ne_zero_and_ne_top Q n).2

theorem integral_mul_left_normalizedHaarMeasureGLIntegers (n : ℕ) (f : RamanujanSelberg.KO Q.x.v n → ℂ) (u : RamanujanSelberg.KO Q.x.v n) :
    ∫ k, f (u * k) ∂(normalizedHaarMeasureGLIntegers Q n) = ∫ k, f k ∂(normalizedHaarMeasureGLIntegers Q n) := by
  have _ := Q.Dx.haarK n
  have _ : BorelSpace (RamanujanSelberg.KO Q.x.v n) := ⟨rfl⟩
  have _ : (normalizedHaarMeasureGLIntegers Q n).IsMulLeftInvariant := by unfold normalizedHaarMeasureGLIntegers; infer_instance
  exact integral_mul_left_eq_self f u

theorem unitTestFunction_act_mul_conj_eq_integrand (W : Q.x.G (m + 1) → ℂ) (t : Q.x.G (m + 1)) (s : Q.BorelMatrixSpace (m + 1)) :
    inertIntegralTranslateIndicator Q t (Q.act s (t⁻¹).val) * conj (Q.InertTestFunctionOfWhittaker W (Q.act s (t⁻¹).val)) = hf Q t W s := by
  have e1 : Q.act (Q.act s (t⁻¹).val) t.val = s := by
    rw [← ArtinGaloisProofs.InertUnramifiedVector.act_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, act_one_right]
  have hu : IsUnit t.val.det := (Matrix.isUnit_iff_isUnit_det _).1 t.isUnit
  have hu' : IsUnit (t⁻¹).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (t⁻¹).isUnit
  have e2 : Q.InLocalSymmetricSpace (Q.act s (t⁻¹).val) ↔ Q.InLocalSymmetricSpace s :=
    ⟨fun h => e1 ▸ ArtinGaloisProofs.InertUnramifiedVector.act_mem_symmetricSpace₅ Q _ t.val hu h, fun h => ArtinGaloisProofs.InertUnramifiedVector.act_mem_symmetricSpace₅ Q s _ hu' h⟩
  have e3 : (Q.InLocalSymmetricSpace (Q.act s (t⁻¹).val) ∧ ∀ i j, ‖Q.act (Q.act s (t⁻¹).val) t.val i j‖ ≤ 1) ↔ s ∈ SymmetricSpaceIntegralPoints Q := by
    rw [e1, e2]; rfl
  unfold inertIntegralTranslateIndicator hf
  by_cases hs : s ∈ SymmetricSpaceIntegralPoints Q
  · rw [if_pos (e3.2 hs), if_pos hs, one_mul]
  · rw [if_neg (fun h => hs (e3.1 h)), if_neg hs, zero_mul]

variable (σ : LocalCorrespondence.Irr Q.x (m + 1)) (hD : Q.Dist σ) (W : Q.x.G (m + 1) → ℂ) (hW : W ∈ σ.Wh Q.Dx.ψ)
  (t : Q.x.G (m + 1))
  (hL : ∀ s : Q.BorelMatrixSpace (m + 1), s ∈ SymmetricSpaceIntegralPoints Q → ∃ u : RamanujanSelberg.KO Q.x.v (m + 1), Q.act 1 u.1.val = s)

include hD hW hL in
theorem main_abs (μ : Measure (Q.BorelMatrixSpace (m + 1)))
    (hinv : ∀ g : Q.x.G (m + 1), μ.map (fun s : Q.BorelMatrixSpace (m + 1) => (Q.act s g.val : Q.BorelMatrixSpace (m + 1))) = μ)
    (hB : μ (SymmetricSpaceIntegralPoints Q) = 1) :
    ∫ s, inertIntegralTranslateIndicator Q t s * conj (Q.InertTestFunctionOfWhittaker W s) ∂μ = conj (∫ u, Q.per (Q.tr (u.1 * t⁻¹) W) ∂(normalizedHaarMeasureGLIntegers Q (m + 1))) := by
  have _ : IsProbabilityMeasure (normalizedHaarMeasureGLIntegers Q (m + 1)) := ⟨normalizedHaarMeasureGLIntegers_univ Q (m + 1)⟩
  have hBm : MeasurableSet (SymmetricSpaceIntegralPoints Q : Set (Q.BorelMatrixSpace (m + 1))) := (B_closed Q σ hD W hW t hL).measurableSet
  have _ : IsFiniteMeasure (μ.restrict (SymmetricSpaceIntegralPoints Q)) :=
    isFiniteMeasure_restrict.2 (by rw [hB]; exact ENNReal.one_ne_top)
  obtain ⟨C, hC⟩ := hf_bdd Q σ hD W hW t hL
  have z0 : ∀ s, s ∉ SymmetricSpaceIntegralPoints Q → hf Q t W s = 0 := fun s hs => if_neg hs
  have s1 : ∫ s, inertIntegralTranslateIndicator Q t s * conj (Q.InertTestFunctionOfWhittaker W s) ∂μ = ∫ s, hf Q t W s ∂μ := by
    rw [integ_act Q μ t⁻¹ (hinv t⁻¹)]
    exact integral_congr_ae (Eventually.of_forall fun s => unitTestFunction_act_mul_conj_eq_integrand Q W t s)
  have s2 : ∫ s, hf Q t W s ∂μ = ∫ s in SymmetricSpaceIntegralPoints Q, hf Q t W s ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero z0).symm
  have s3 : ∀ k : RamanujanSelberg.KO Q.x.v (m + 1),
      ∫ s in SymmetricSpaceIntegralPoints Q, hf Q t W s ∂μ = ∫ s in SymmetricSpaceIntegralPoints Q, hf Q t W (Q.act s k.1.val) ∂μ := by
    intro k
    rw [← s2, integ_act Q μ k.1 (hinv k.1)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
      z0 _ (by rwa [act_mem_iff])).symm
  have hint : Integrable (Function.uncurry fun s (k : RamanujanSelberg.KO Q.x.v (m + 1)) => hf Q t W (Q.act s k.1.val))
      ((μ.restrict (SymmetricSpaceIntegralPoints Q)).prod (normalizedHaarMeasureGLIntegers Q (m + 1))) :=
    Integrable.of_bound ((hf_meas Q σ hD W hW t hL).comp (act_meas Q)).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC _)
  have s6 : ∀ s ∈ SymmetricSpaceIntegralPoints Q, ∫ k, hf Q t W (Q.act s k.1.val) ∂(normalizedHaarMeasureGLIntegers Q (m + 1)) =
      ∫ k, conj (TranslatedWhittakerPeriod Q t W k) ∂(normalizedHaarMeasureGLIntegers Q (m + 1)) := by
    intro s hs
    obtain ⟨u, rfl⟩ := hL s hs
    have e : (fun k : RamanujanSelberg.KO Q.x.v (m + 1) => hf Q t W (Q.act (Q.act 1 u.1.val) k.1.val)) =
        fun k => conj (TranslatedWhittakerPeriod Q t W (u * k)) := funext fun k => hf_act Q σ hD W hW t u k
    rw [e]
    exact integral_mul_left_normalizedHaarMeasureGLIntegers Q (m + 1) (fun k => conj (TranslatedWhittakerPeriod Q t W k)) u
  calc ∫ s, inertIntegralTranslateIndicator Q t s * conj (Q.InertTestFunctionOfWhittaker W s) ∂μ = ∫ s in SymmetricSpaceIntegralPoints Q, hf Q t W s ∂μ := by rw [s1, s2]
    _ = ∫ k, ∫ s in SymmetricSpaceIntegralPoints Q, hf Q t W s ∂μ ∂(normalizedHaarMeasureGLIntegers Q (m + 1)) := by
        rw [integral_const, probReal_univ, one_smul]
    _ = ∫ k, ∫ s in SymmetricSpaceIntegralPoints Q, hf Q t W (Q.act s k.1.val) ∂μ ∂(normalizedHaarMeasureGLIntegers Q (m + 1)) :=
        integral_congr_ae (Eventually.of_forall s3)
    _ = ∫ s in SymmetricSpaceIntegralPoints Q, ∫ k, hf Q t W (Q.act s k.1.val) ∂(normalizedHaarMeasureGLIntegers Q (m + 1)) ∂μ := (integral_integral_swap hint).symm
    _ = ∫ s in SymmetricSpaceIntegralPoints Q, ∫ k, conj (TranslatedWhittakerPeriod Q t W k) ∂(normalizedHaarMeasureGLIntegers Q (m + 1)) ∂μ := setIntegral_congr_fun hBm s6
    _ = ∫ k, conj (TranslatedWhittakerPeriod Q t W k) ∂(normalizedHaarMeasureGLIntegers Q (m + 1)) := by
        rw [setIntegral_const, measureReal_def, hB, ENNReal.toReal_one, one_smul]
    _ = conj (∫ u, Q.per (Q.tr (u.1 * t⁻¹) W) ∂(normalizedHaarMeasureGLIntegers Q (m + 1))) := integral_conj

end
end ArtinGaloisProofs.InertUnfolding
