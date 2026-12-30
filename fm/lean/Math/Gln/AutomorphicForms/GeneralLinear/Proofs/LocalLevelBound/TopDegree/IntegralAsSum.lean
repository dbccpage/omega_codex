import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.TopDegree.BoxCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelTopDegree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalGaussSumMatrix GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

section gen
variable {K : Type} [NormedField K] {n : ℕ}

theorem extendByZero_transpose (f : GL (Fin n) K → ℂ) (x : Mx n K) : ex0 f (fun a b => x b a) = ex0 (fun y => f (transposeInverse₃ y⁻¹)) x := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · have h' : IsUnit (of fun a b => x b a) := (transposeInverse₃ h.unit⁻¹).isUnit
    rw [dif_pos h, dif_pos h']
    congr 1
    exact Units.ext rfl
  · have h' : ¬ IsUnit (of fun a b => x b a) := fun hh => h (transposeInverse₃ hh.unit⁻¹).isUnit
    rw [dif_neg h, dif_neg h']

theorem extendByZero_mul_right₂ (f : GL (Fin n) K → ℂ) (D : GL (Fin n) K) (x : Mx n K) : ex0 f (of.symm (of x * D.val)) = ex0 (fun y => f (y * D)) x := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · have h' : IsUnit (of (of.symm (of x * D.val))) := h.mul D.isUnit
    rw [dif_pos h, dif_pos h']
    congr 1
    exact Units.ext rfl
  · have h' : ¬ IsUnit (of (of.symm (of x * D.val))) := fun hh => h ((Units.isUnit_mul_units _ D).1 hh)
    rw [dif_neg h, dif_neg h']

theorem extendByZero_mul_fun (f : GL (Fin n) K → ℂ) (c : Mx n K → ℂ) (x : Mx n K) : ex0 f x * c x = ex0 (fun y => f y * c (of.symm y.val)) x := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, zero_mul]
end gen

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

def TopDegreeIntegral {H : Type} [Group H] (μ : Measure (v.adicCompletion k)) (j : GL (Fin (m + 1)) (v.adicCompletion k) →* H) (s : v.adicCompletion k) (F : H → ℂ) (g : H) : ℂ :=
  ∫ x, ex0 (fun y => if y ∈ KO v (m + 1) then conj (psi (ev v (s * y.val (Fin.last m) (Fin.last m)))) * F (g * j y⁻¹) else 0) x ∂muM μ (m + 1) (m + 1)

theorem cut_val (hb : St_bas) (hc : St_cmp) (s : v.adicCompletion k) (y : GL (Fin (m + 1)) (v.adicCompletion k)) :
    restrictToDetValuation 0 (fun x => conj (BoxCharacter₂ (fun x : v.adicCompletion k => psi (ev v x)) (fun _ => 1) s (Fin.last m) x)) (of.symm (transposeInverse₃ y⁻¹).val) =
      if y ∈ KO v (m + 1) then conj (psi (ev v (s * y.val (Fin.last m) (Fin.last m)))) else 0 := by
  have e : (transposeInverse₃ y⁻¹).val = y.valᵀ := by rw [transposeInverse_val₃, inv_inv]
  have h2 : (∀ a b, ‖(of.symm y.valᵀ) a b‖ ≤ 1) ↔ ∀ a b, ‖y.val a b‖ ≤ 1 := ⟨fun h a b => h b a, fun h a b => h b a⟩
  simp only [mem_integralGL_iff_det_and_norm_le hb hc, restrictToDetValuation, BoxCharacter₂, e, Equiv.apply_symm_apply, det_transpose, h2]
  by_cases h1 : Valued.v y.val.det = WithZero.exp (-(0 : ℤ))
  · by_cases h3 : ∀ a b, ‖y.val a b‖ ≤ 1
    · rw [if_pos h1, if_pos h3, if_pos ⟨h1, h3⟩]; rfl
    · rw [if_pos h1, if_neg h3, if_neg (fun h => h3 h.2), map_zero]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

theorem Tp_eq_finsupp_sum (hB : ConverseTheoremPreliminaries.St_base) (lcF : GodementJacquet.AdicCompletionProperMeasure) (lcF2 : GodementJacquet.St_lcF2) (hlin : GodementJacquet.St_lin) (fsum : LocalZetaFunction.TruncatedOperatorFiniteSum) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    {ρ : ℝ} (hχ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) (s t₁ : v.adicCompletion k) (ht₁ : t₁ ≠ 0) :
    ∃ d : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ, ∀ (H : Type) [Group H] (j : GL (Fin (m + 1)) (v.adicCompletion k) →* H) (F : H → ℂ), HasLevelAlong v j t₁ F →
      ∀ g, TopDegreeIntegral μ j s F g = d.sum fun z c => c * F (g * j (transposeInverse₃ z)) := by
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  obtain ⟨d, -, hd⟩ := fsum k v (m + 1) μ t₁ 0 ht₁ _ (conj_mem_testFunctions (Bx_mem_TsF (hB.bas k) lcF hχ (fun _ => 1) (fun _ => one_pos) s (Fin.last m)))
  refine ⟨d, fun H _ j F hF g => ?_⟩
  have h1 := hd H (j.comp GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.tH) F (fun κ hκ g => hF _ (transposeInverse_mem_congruenceSubgroup hB.bas hB.cmp hκ) g) g
  have h2 : (d.sum fun z c => c * F (g * j (transposeInverse₃ z))) = d.sum fun y c => c * F (g * (j.comp GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.tH) y) := rfl
  rw [h2, ← h1]
  have hmp := ((hlin (v.adicCompletion k) μ _ _ (lcF2 k v μ inferInstance)).2 (m + 1) (m + 1)).2.1
  let T : Mx (m + 1) (v.adicCompletion k) ≃ᵐ Mx (m + 1) (v.adicCompletion k) :=
    { toFun := fun x a b => x b a
      invFun := fun x a b => x b a
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      measurable_toFun := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => (measurable_pi_apply a).comp (measurable_pi_apply b)
      measurable_invFun := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => (measurable_pi_apply a).comp (measurable_pi_apply b) }
  have h3 := hmp.integral_comp T.measurableEmbedding (fun x => ex0 (fun y => F (g * (j.comp GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.tH) y)) x *
    restrictToDetValuation 0 (fun x => conj (BoxCharacter₂ (fun x : v.adicCompletion k => psi (ev v x)) (fun _ => 1) s (Fin.last m) x)) x)
  unfold LocalMatrixIntegral TopDegreeIntegral
  rw [← h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [extendByZero_mul_fun _ _ (fun a b => x b a), extendByZero_transpose _ x]
  congr 1
  funext y
  beta_reduce
  rw [cut_val hB.bas hB.cmp]
  have e : (j.comp GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.tH) (transposeInverse₃ y⁻¹) = j y⁻¹ := by
    show j (transposeInverse₃ (transposeInverse₃ y⁻¹)) = _
    rw [GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.transposeInv_transposeInv₇]
  rw [e]
  split_ifs <;> ring

end GeneralLinearForms.Proofs₂.LocalLevelTopDegree
