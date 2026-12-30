import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.Basic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LieDerivativeTranslation
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem wdk_cons_eq_fld (p : Fin n × Fin n × Bool) (w : List (Fin n × Fin n × Bool)) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative (p :: w) f = fld p (wordDerivative w f) := rfl

theorem wordDeriv_concat₂ (q : Fin n × Fin n × Bool) (w : List (Fin n × Fin n × Bool)) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative (w ++ [q]) f = wordDerivative w (fld q f) := by
  simp only [wordDerivative, List.foldr_append]; rfl

theorem Sm_fld_of_Sm₂ {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (p : Fin n × Fin n × Bool) : Sm (fld p f) := Sm_li_of_Sm hf _

theorem Sm_wdk_of_Sm {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (w : List (Fin n × Fin n × Bool)) : Sm (wordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact Sm_fld_of_Sm₂ ih p

theorem lieDeriv_smul_add {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (c : ℂ) (X : Matrix (Fin n) (Fin n) 𝕜) : li X (c • f + f') = c • li X f + li X f' := by
  obtain ⟨Φ, H⟩ := rep_one hf
  obtain ⟨Φ', H'⟩ := rep_one hf'
  funext x
  have h1 := H.chain (curve1 x X)
  have h2 := H'.chain (curve1 x X)
  simp only [Pi.add_apply, Pi.smul_apply, lieDeriv_eq_deriv]
  rw [h1.deriv, h2.deriv]
  exact ((h1.const_smul c).add h2).deriv

theorem wordDeriv_smul_add₂ {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (c : ℂ) (w : List (Fin n × Fin n × Bool)) : wordDerivative w (c • f + f') = c • wordDerivative w f + wordDerivative w f' := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [wdk_cons_eq_fld, ih, wdk_cons_eq_fld, wdk_cons_eq_fld]
    exact lieDeriv_smul_add (Sm_wdk_of_Sm hf w) (Sm_wdk_of_Sm hf' w) c _

theorem smooth_zero_function₂ : Sm (0 : GL (Fin n) 𝕜 → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

theorem wordDeriv_zero₂ (w : List (Fin n × Fin n × Bool)) : wordDerivative w (0 : GL (Fin n) 𝕜 → ℂ) = 0 := by
  have := wordDeriv_smul_add₂ (smooth_zero_function₂ (𝕜 := 𝕜) (n := n)) smooth_zero_function₂ 1 w
  simp only [one_smul, add_zero] at this
  simpa using this

theorem Sm_sum_and_wdk_sum_smul {ι : Type} (s : Finset ι) (a : ι → ℂ) (h : ι → GL (Fin n) 𝕜 → ℂ) (hs : ∀ i, Sm (h i)) :
    Sm (∑ i ∈ s, a i • h i) ∧ ∀ w, wordDerivative w (∑ i ∈ s, a i • h i) = ∑ i ∈ s, a i • wordDerivative w (h i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨smooth_zero_function₂, wordDeriv_zero₂⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨smooth_smul_add₃ (hs i) ih.1 (a i), fun w => ?_⟩
    rw [wordDeriv_smul_add₂ (hs i) ih.1, ih.2 w, Finset.sum_insert hi]

def co (p : Fin n × Fin n × Bool) (Y : Matrix (Fin n) (Fin n) 𝕜) : ℝ := if p.2.2 then RCLike.im (Y p.1 p.2.1) else RCLike.re (Y p.1 p.2.1)

theorem co_le (p : Fin n × Fin n × Bool) (Y : Matrix (Fin n) (Fin n) 𝕜) : |co p Y| ≤ ‖Y p.1 p.2.1‖ := by
  unfold co
  split_ifs
  · exact RCLike.abs_im_le_norm _
  · exact RCLike.abs_re_le_norm _

theorem mat_dec (Y : Matrix (Fin n) (Fin n) 𝕜) : Y = ∑ p : Fin n × Fin n × Bool, co p Y • (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) : Matrix (Fin n) (Fin n) 𝕜) := by
  ext a b
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single a, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp only [Fintype.sum_bool, co, Matrix.smul_apply, Matrix.single_apply_same, if_true, Bool.false_eq_true, if_false]
    have := RCLike.re_add_im (Y a b)
    simp only [RCLike.real_smul_eq_coe_mul, mul_one]
    rw [add_comm]; exact this.symm
  · intro c _ hc
    simp [Matrix.single_apply, hc]
  · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [Matrix.single_apply, hc]
  · simp

theorem lieDeriv_apply_eq_sum_basisField {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (Y : Matrix (Fin n) (Fin n) 𝕜) (x : GL (Fin n) 𝕜) : li Y f x = ∑ p : Fin n × Fin n × Bool, (co p Y : ℂ) * fld p f x := by
  obtain ⟨Φ, H⟩ := rep_one hf
  let Lx : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] ℂ :=
    { toFun := fun M => fderiv ℝ Φ (vl x) (uv (x.val * M))
      map_add' := fun M M' => by
        have : uv (x.val * (M + M')) = uv (x.val * M) + uv (x.val * M') := by
          show (x.val * (M + M') : Matrix _ _ 𝕜) = x.val * M + x.val * M'
          rw [mul_add]
        rw [this, map_add]
      map_smul' := fun r M => by
        have : uv (x.val * (r • M)) = r • uv (x.val * M) := by
          show (x.val * (r • M) : Matrix _ _ 𝕜) = r • (x.val * M)
          rw [Matrix.mul_smul]
        rw [this, map_smul]; rfl }
  have e : ∀ M, li M f x = Lx M := fun M => H.lieDeriv_eq_fderiv_of_rep M x
  rw [e]
  conv_lhs => rw [mat_dec Y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, Complex.real_smul, ← e]
  rfl

theorem lieDeriv_translate_right {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) (g x : GL (Fin n) 𝕜) :
    li X (fun x => f (x * g)) x = li (g⁻¹.val * X * g.val) f (x * g) := by
  obtain ⟨Φ, H⟩ := rep_one hf
  have h1 := (H.chain (curve x g X)).deriv
  have e0 : li X (fun x => f (x * g)) x = deriv (fun t : ℝ => f (x * oneParameterExp X t * g)) 0 := rfl
  rw [e0, h1, oneParameterCurve_zero, mul_one, H.lieDeriv_eq_fderiv_of_rep]
  congr 1
  show (x.val * X * g.val : Matrix _ _ 𝕜) = (x * g).val * (g⁻¹.val * X * g.val)
  rw [Units.val_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g.val g⁻¹.val, Units.mul_inv, Matrix.one_mul]

end GeneralLinearForms.Proofs₂.LieDerivativeTranslation
