import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.BlockDecomposition.ShearMeasure

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockBigCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem modulus_pos_of_ne_zero₂ {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.mpr h) _
theorem modulus_neg_one_pow_mul (p : ℕ) (x : 𝕜) : md ((-1) ^ p * x) = md x := by simp [md]

theorem mm (a b c : ℕ) : Measurable fun q : (Fin a → Fin b → 𝕜) × (Fin b → Fin c → 𝕜) =>
    (of.symm (of q.1 * of q.2) : Fin a → Fin c → 𝕜) := by
  refine measurable_pi_lambda fun x => measurable_pi_lambda fun y => ?_
  show Measurable fun q : (Fin a → Fin b → 𝕜) × (Fin b → Fin c → 𝕜) => (of q.1 * of q.2) x y
  simp only [Matrix.mul_apply, of_apply]
  fun_prop

theorem measurable_modulus_det (a : ℕ) : Measurable fun x : Mx a 𝕜 => md (of x).det := by
  have h1 : Continuous fun x : Mx a 𝕜 => (of x).det := by
    simp only [Matrix.det_apply, of_apply]; fun_prop
  have h2 : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
  exact (h2.comp h1).measurable

theorem can {t : ℝ} (h : 0 < t) (p : ℕ) : ENNReal.ofReal (t ^ p) * ENNReal.ofReal (t⁻¹ ^ p) = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ h.ne', one_pow, ENNReal.ofReal_one]

theorem main : ArchimedeanRankinSelberg.St_lin → ArchimedeanRankinSelberg.FourBlockAssemblyMeasure → ArchimedeanRankinSelberg.OpenCellBlockIdentities → ArchimedeanRankinSelberg.St_cell := by
  intro hlin hbq hcalg 𝕜 _ _ _ μ hμ i l
  have := hμ
  have sf : ∀ p q : ℕ, SigmaFinite (muM μ p q) := fun p q => by
    unfold muM
    have : SigmaFinite (Measure.pi fun _ : Fin q => μ) := inferInstance
    infer_instance
  have ri : ∀ p q : ℕ, (muM μ p q).IsAddRightInvariant := fun p q => by
    unfold muM
    have : SigmaFinite (Measure.pi fun _ : Fin q => μ) := inferInstance
    have : (Measure.pi fun _ : Fin q => μ).IsAddRightInvariant := inferInstance
    infer_instance
  obtain ⟨-, hb⟩ := hbq 𝕜 μ hμ i l
  have m1 : Measurable fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (of.symm (of p.2.1 * of p.2.2.1) : Mx i 𝕜) :=
    (mm i l i).comp (f := fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (p.2.1, p.2.2.1)) (by fun_prop)
  have m2 : Measurable fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (of.symm (of p.2.2.2 * of p.2.2.1) : Fin l → Fin i → 𝕜) :=
    (mm l l i).comp (f := fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (p.2.2.2, p.2.2.1)) (by fun_prop)
  have m3 : Measurable fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (of.symm (of p.2.2.1 * of p.2.1) : Mx l 𝕜) :=
    (mm l i l).comp (f := fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (p.2.2.1, p.2.1)) (by fun_prop)
  have m4 : Measurable fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (of.symm (of p.2.2.1 * of p.1) : Fin l → Fin i → 𝕜) :=
    (mm l i i).comp (f := fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => (p.2.2.1, p.1)) (by fun_prop)
  constructor
  · have e : (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => cL p.1 p.2.1 p.2.2.1 p.2.2.2) =
        (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => bq p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        fun p => (p.1 + (of.symm (of p.2.1 * of p.2.2.1) : Mx i 𝕜), p.2.1, (of.symm (of p.2.2.2 * of p.2.2.1) : Fin l → Fin i → 𝕜), p.2.2.2) := by
      funext p; exact ((hcalg 𝕜 i l p.2.1 p.2.2.1).1 p.1 p.2.2.2).1
    rw [e, ← Measure.map_map hb.measurable (by fun_prop)]
    have := map_shear_withDensity_eq_prod (muM μ i i) (muM μ i l) (muM μ l i) (muM μ l l) (fun b c => (of.symm (of b * of c) : Mx i 𝕜)) (mm i l i)
      (fun d c => (of.symm (of d * of c) : Fin l → Fin i → 𝕜)) (mm l l i) (fun d => ENNReal.ofReal (md (of d).det ^ i))
      ((measurable_modulus_det l).pow_const i).ennreal_ofReal ?_
    · unfold fourBlockMeasure; rw [this]; exact hb.map_eq
    · filter_upwards [(hlin 𝕜 μ hμ l l).1] with d hd
      obtain ⟨g, hg⟩ := hd
      have h3 := (hlin 𝕜 μ hμ l i).2.2.1 g
      rw [hg] at h3
      rw [h3, smul_smul, can (modulus_pos_of_ne_zero₂ ((Matrix.isUnit_iff_isUnit_det _).1 ⟨g, hg⟩).ne_zero), one_smul]
  · have e : (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => cR p.1 p.2.1 p.2.2.1 p.2.2.2) =
        (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => bq p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        fun p => (p.1, p.2.1, -(of.symm (of p.2.2.1 * of p.1) : Fin l → Fin i → 𝕜), p.2.2.2 + -(of.symm (of p.2.2.1 * of p.2.1) : Mx l 𝕜)) := by
      funext p
      rw [((hcalg 𝕜 i l p.2.1 p.2.2.1).1 p.1 p.2.2.2).2.1, sub_eq_add_neg]; rfl
    rw [e, ← Measure.map_map hb.measurable (by fun_prop)]
    have := absR (muM μ i i) (muM μ i l) (muM μ l i) (muM μ l l) (fun b c => -(of.symm (of c * of b) : Mx l 𝕜))
      ((mm l i l).comp (f := fun q : (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) => (q.2, q.1)) (by fun_prop)).neg
      (fun a c => -(of.symm (of c * of a) : Fin l → Fin i → 𝕜))
      ((mm l i i).comp (f := fun q : Mx i 𝕜 × (Fin l → Fin i → 𝕜) => (q.2, q.1)) (by fun_prop)).neg
      (fun a => ENNReal.ofReal (md (of a).det ^ l))
      ((measurable_modulus_det i).pow_const l).ennreal_ofReal ?_
    · unfold fourBlockMeasure; rw [this]; exact hb.map_eq
    · filter_upwards [(hlin 𝕜 μ hμ i i).1] with a ha
      obtain ⟨g, hg⟩ := ha
      have h3 := (hlin 𝕜 μ hμ l i).2.2.2 (-g)
      rw [Units.val_neg, hg, Matrix.det_neg, modulus_neg_one_pow_mul] at h3
      have e2 : (fun c : Fin l → Fin i → 𝕜 => -(of.symm (of c * of a) : Fin l → Fin i → 𝕜)) = fun x => of.symm (of x * -of a) := by
        funext c; rw [Matrix.mul_neg]; rfl
      rw [e2, h3, smul_smul, can (modulus_pos_of_ne_zero₂ ((Matrix.isUnit_iff_isUnit_det _).1 ⟨g, hg⟩).ne_zero), one_smul]

end GeneralLinearForms.Proofs₂.BlockBigCell
