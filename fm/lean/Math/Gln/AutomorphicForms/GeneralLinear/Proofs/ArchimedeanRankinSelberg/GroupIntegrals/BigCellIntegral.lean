import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.IteratedIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedGeneralLinearIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l n : ℕ}

theorem detUnit_val₂ (x : GL (Fin n) 𝕜) : (dt x).val = x.val.det := rfl

theorem det_ne {x : Mx n 𝕜} (h : IsUnit (of x)) : (of x).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 h).ne_zero
theorem det_z {x : Mx n 𝕜} (h : ¬ IsUnit (of x)) : (of x).det = 0 := by
  by_contra h'
  exact h ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h'))

theorem ptL (hc : OpenCellBlockIdentities) (Ψ : Mx (i + l) 𝕜 → ℂ) (G : GL (Fin (i + l)) 𝕜 → ℂ) (hG : ∀ u g, G (hi u * g) = G g)
    (m₁ : Mx i 𝕜) (u : Fin i → Fin l → 𝕜) (v : Fin l → Fin i → 𝕜) (m₂ : Mx l 𝕜) :
    ((md (of m₂).det ^ i : ℝ) : ℂ) * (ex0 (fun x => Ψ x.val * G x) (cL m₁ u v m₂) / md (of (cL m₁ u v m₂)).det ^ (i + l)) =
    if h1 : IsUnit (of m₁) then if h2 : IsUnit (of m₂) then
      Ψ (cL m₁ u v m₂) * (G (bl h1.unit h2.unit * lo v) * (((md (dt h1.unit).val)⁻¹ ^ l : ℝ) : ℂ)) / md (of m₂).det ^ l / md (of m₁).det ^ i else 0 else 0 := by
  obtain ⟨ha, hb⟩ := hc 𝕜 i l u v
  have hd := (ha m₁ m₂).2.2.1
  by_cases h1 : IsUnit (of m₁)
  · by_cases h2 : IsUnit (of m₂)
    · rw [dif_pos h1, dif_pos h2]
      have hv : of (cL m₁ u v m₂) = _ := (hb h1.unit h2.unit).1
      rw [zeroExtension_of_eq_val _ _ _ hv, ← hv, hd, modulus_mul_eq, mul_assoc (hi _), hG, detUnit_val₂]
      have a1 : (md (of m₁).det : ℂ) ≠ 0 := by exact_mod_cast modulus_ne_zero₃ (det_ne h1)
      have a2 : (md (of m₂).det : ℂ) ≠ 0 := by exact_mod_cast modulus_ne_zero₃ (det_ne h2)
      have e1 : h1.unit.val = of m₁ := h1.unit_spec
      rw [e1]
      show _ * (Ψ (cL m₁ u v m₂) * _ / _) = _
      push_cast
      rw [inv_pow, mul_pow, pow_add, pow_add]
      field_simp
    · rw [dif_pos h1, dif_neg h2, zeroExtension_of_det_eq_zero _ _ (by rw [hd, det_z h2, mul_zero])]; simp
  · rw [dif_neg h1, zeroExtension_of_det_eq_zero _ _ (by rw [hd, det_z h1, zero_mul])]; simp

theorem ptR (hc : OpenCellBlockIdentities) (Ψ : Mx (i + l) 𝕜 → ℂ) (G : GL (Fin (i + l)) 𝕜 → ℂ) (hG : ∀ u g, G (hi u * g) = G g)
    (m₁ : Mx i 𝕜) (u : Fin i → Fin l → 𝕜) (v : Fin l → Fin i → 𝕜) (m₂ : Mx l 𝕜) :
    ((md (of m₁).det ^ l : ℝ) : ℂ) * (ex0 (fun x => Ψ x.val * G x⁻¹) (cR m₁ u v m₂) / md (of (cR m₁ u v m₂)).det ^ (i + l)) =
    if h1 : IsUnit (of m₁) then if h2 : IsUnit (of m₂) then
      Ψ (cR m₁ u v m₂) * (G (bl h1.unit⁻¹ h2.unit⁻¹ * lo v) * (((md (dt h2.unit).val)⁻¹ ^ i : ℝ) : ℂ)) / md (of m₂).det ^ l / md (of m₁).det ^ i else 0 else 0 := by
  obtain ⟨ha, hb⟩ := hc 𝕜 i l u v
  have hd := (ha m₁ m₂).2.2.2
  by_cases h1 : IsUnit (of m₁)
  · by_cases h2 : IsUnit (of m₂)
    · rw [dif_pos h1, dif_pos h2]
      have hv : of (cR m₁ u v m₂) = _ := (hb h1.unit h2.unit).2.1
      rw [zeroExtension_of_eq_val _ _ _ hv, ← hv, hd, modulus_mul_eq, inv_inv, mul_assoc (hi _), hG, detUnit_val₂]
      have a1 : (md (of m₁).det : ℂ) ≠ 0 := by exact_mod_cast modulus_ne_zero₃ (det_ne h1)
      have a2 : (md (of m₂).det : ℂ) ≠ 0 := by exact_mod_cast modulus_ne_zero₃ (det_ne h2)
      have e2 : h2.unit.val = of m₂ := h2.unit_spec
      rw [e2]
      show _ * (Ψ (cR m₁ u v m₂) * _ / _) = _
      push_cast
      rw [inv_pow, mul_pow, pow_add, pow_add]
      field_simp
    · rw [dif_pos h1, dif_neg h2, zeroExtension_of_det_eq_zero _ _ (by rw [hd, det_z h2, mul_zero])]; simp
  · rw [dif_neg h1, zeroExtension_of_det_eq_zero _ _ (by rw [hd, det_z h1, zero_mul])]; simp

theorem main : St_lin → OpenCellBlockIdentities → St_cell → GroupIntegralOpenCellFormula := by
  intro _ hc hcell 𝕜 _ _ _ μ hμ i l Ψ G hG
  have := hμ
  have sf : ∀ a b : ℕ, SigmaFinite (muM μ a b) := fun a b => by
    unfold muM
    have : SigmaFinite (Measure.pi fun _ : Fin b => μ) := inferInstance
    infer_instance
  have s0 : SecondCountableTopology 𝕜 := inferInstance
  have b1 : ∀ b : ℕ, BorelSpace (Fin b → 𝕜) := fun _ => inferInstance
  have b2 : ∀ a b : ℕ, BorelSpace (Fin a → Fin b → 𝕜) := fun _ _ => inferInstance
  have s2 : ∀ a b : ℕ, SecondCountableTopology (Fin a → Fin b → 𝕜) := fun _ _ => inferInstance
  have o1 : OpensMeasurableSpace ((Fin l → Fin i → 𝕜) × (Fin l → Fin l → 𝕜)) := inferInstance
  have o2 : OpensMeasurableSpace ((Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × (Fin l → Fin l → 𝕜)) := inferInstance
  have o3 : OpensMeasurableSpace ((Fin i → Fin i → 𝕜) × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × (Fin l → Fin l → 𝕜)) := inferInstance
  obtain ⟨hL, hR⟩ := hcell 𝕜 μ hμ i l
  refine ⟨fun hI => ?_, fun hI => ?_⟩
  · have := core (muM μ i i) (muM μ i l) (muM μ l i) (muM μ l l) (muM μ (i + l) (i + l)) _ cont_cL.measurable
      (fun p => md (of p.2.2.2).det ^ i) ((continuous_md_det.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).pow i).measurable
      (fun p => pow_nonneg (zero_le_modulus₂ _) _) hL _ hI
    refine this.trans ?_
    congr 1; funext v
    simp only [mul_assoc]
    refine Eq.trans ?_ (iteratedGLIntegral_eq_triple_integral μ (muM μ i l) (fun m₁ u m₂ => Ψ (cL m₁ u v m₂)) (fun m₁ m₂ => G (bl m₁ m₂ * lo v) * (((md (dt m₁).val)⁻¹ ^ l : ℝ) : ℂ))).symm
    congr 1; funext m₁; congr 1; funext m₂; congr 1; funext u
    exact ptL hc Ψ G hG m₁ u v m₂
  · have := core (muM μ i i) (muM μ i l) (muM μ l i) (muM μ l l) (muM μ (i + l) (i + l)) _ continuous_cR.measurable
      (fun p => md (of p.1).det ^ l) ((continuous_md_det.comp continuous_fst).pow l).measurable
      (fun p => pow_nonneg (zero_le_modulus₂ _) _) hR _ hI
    refine this.trans ?_
    congr 1; funext v
    simp only [mul_assoc]
    refine Eq.trans ?_ (iteratedGLIntegral_eq_triple_integral μ (muM μ i l) (fun m₁ u m₂ => Ψ (cR m₁ u v m₂)) (fun m₁ m₂ => G (bl m₁⁻¹ m₂⁻¹ * lo v) * (((md (dt m₂).val)⁻¹ ^ i : ℝ) : ℂ))).symm
    congr 1; funext m₁; congr 1; funext m₂; congr 1; funext u
    exact ptR hc Ψ G hG m₁ u v m₂

end GeneralLinearForms.Proofs₂.IteratedGeneralLinearIntegral
