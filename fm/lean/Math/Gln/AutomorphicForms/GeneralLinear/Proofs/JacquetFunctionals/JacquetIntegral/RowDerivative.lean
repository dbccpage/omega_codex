import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.WeightedDerivativeBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem rowMatrix_smul_add (r : ℝ) (e e' : Fin n → 𝕜) : JacquetFunctionals.rwM (r • e + e') = r • JacquetFunctionals.rwM e + JacquetFunctionals.rwM e' := by
  ext i j
  simp only [JacquetFunctionals.rwM, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs
  · refine Fin.cases ?_ (fun k => ?_) j <;> simp
  · simp

theorem single_dec (b : Fin n) (y z : 𝕜) : (Pi.single b (y * z) : Fin n → 𝕜) =
    (RCLike.re y : ℝ) • (Pi.single b z : Fin n → 𝕜) + (((RCLike.im y : ℝ) - 1) • (Pi.single b (RCLike.I * z) : Fin n → 𝕜) + (Pi.single b (RCLike.I * z) : Fin n → 𝕜)) := by
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs
  · simp only [RCLike.real_smul_eq_coe_mul]
    nth_rewrite 1 [← RCLike.re_add_im y]
    push_cast; ring
  · simp

theorem res_lin (a : ℂ) (G G' : GL (Fin (n + 1)) 𝕜 → ℂ) (x : Fin n → 𝕜) : JacquetFunctionals.res (a • G + G') x = a • JacquetFunctionals.res G x + JacquetFunctionals.res G' x := by
  funext h
  simp only [JacquetFunctionals.res, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem re_dec (c y z : 𝕜) : RCLike.re (c * (y * z)) = RCLike.re y * RCLike.re (c * z) + RCLike.im y * RCLike.re (c * (RCLike.I * z)) := by
  have : c * (y * z) = ((RCLike.re y : ℝ) : 𝕜) * (c * z) + ((RCLike.im y : ℝ) : 𝕜) * (c * (RCLike.I * z)) := by
    nth_rewrite 1 [← RCLike.re_add_im y]; ring
  rw [this, map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]

theorem lin (k1b : LieDerivativeRules) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (F : GL (Fin (n + 1)) 𝕜 → ℂ) (hF : Sm F) (b : Fin n) (y z : 𝕜) (x : Fin n → 𝕜) :
    l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b (y * z))) F) x) = (RCLike.re y : ℝ) * l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b z)) F) x) +
      (RCLike.im y : ℝ) * l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b (RCLike.I * z))) F) x) := by
  rw [single_dec, rowMatrix_smul_add, rowMatrix_smul_add, (k1b 𝕜 (n + 1) F F hF hF _).1, (k1b 𝕜 (n + 1) F F hF hF _).1, res_lin, res_lin, map_add, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]; push_cast; ring

theorem main : LieDerivativeRules → InducedSpaceStability → SmoothNormPolynomialGrowth → RestrictionFunctionalDerivative → JapaneseBracketWeightIntegrable → FirstRowIntegralConvergence → FirstRowIntegrationByParts := by
  intro k1b k1d k3 dres nxi _ 𝕜 _ _ _ μ n c M l hμ hl hD F hF u b z hu
  rcases hu with ⟨a, hab, rfl⟩ | rfl
  · have hc1 : Continuous fun x : Fin n → 𝕜 => (RCLike.re (x a) : ℝ) := RCLike.continuous_re.comp (continuous_apply a)
    have hc2 : Continuous fun x : Fin n → 𝕜 => (RCLike.im (x a) : ℝ) := RCLike.continuous_im.comp (continuous_apply a)
    have hb1 : ∀ x : Fin n → 𝕜, |(RCLike.re (x a) : ℝ)| ≤ 1 + ‖x‖ := fun x =>
      (RCLike.abs_re_le_norm _).trans ((norm_le_pi_norm x a).trans (by linarith))
    have hb2 : ∀ x : Fin n → 𝕜, |(RCLike.im (x a) : ℝ)| ≤ 1 + ‖x‖ := fun x =>
      (RCLike.abs_im_le_norm _).trans ((norm_le_pi_norm x a).trans (by linarith))
    have hv : ∀ (w : 𝕜) (x : Fin n → 𝕜) (t : ℝ), (x + t • (Pi.single b w : Fin n → 𝕜)) a = x a := by
      intro w x t; simp [hab]
    have hG : ∀ w : 𝕜, li (JacquetFunctionals.rwM (Pi.single b w)) F ∈ NormalisedPrincipalSeries (n := n + 1) M := fun w => (k1d 𝕜 (n + 1) M F F hF hF).2.1 _
    have w1 := wt k1d k3 dres nxi μ c M l hμ hl hD F hF b z (fun x => RCLike.re (x a)) hc1 hb1 (fun x t => by simp only [hv])
    have w2 := wt k1d k3 dres nxi μ c M l hμ hl hD F hF b (RCLike.I * z) (fun x => RCLike.im (x a)) hc2 hb2 (fun x t => by simp only [hv])
    have j1 := (wt k1d k3 dres nxi μ c M l hμ hl hD _ (hG z) b z (fun x => RCLike.re (x a)) hc1 hb1 (fun x t => by simp only [hv])).1
    have j2 := (wt k1d k3 dres nxi μ c M l hμ hl hD _ (hG (RCLike.I * z)) b z (fun x => RCLike.im (x a)) hc2 hb2 (fun x t => by simp only [hv])).1
    have e1 : (fun x : Fin n → 𝕜 => l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b (x a * z))) F) x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x)))) =
        fun x => ((RCLike.re (x a) : ℝ) : ℂ) * (l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b z)) F) x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x)))) +
          ((RCLike.im (x a) : ℝ) : ℂ) * (l (JacquetFunctionals.res (li (JacquetFunctionals.rwM (Pi.single b (RCLike.I * z))) F) x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x)))) := by
      funext x; rw [lin k1b l F hF.1]; ring
    rw [e1, integral_add j1 j2, w1.2, w2.2]
    split_ifs
    · have e2 : (fun x : Fin n → 𝕜 => ((RCLike.re (c * (x a * z)) : ℝ) : ℂ) * (l (JacquetFunctionals.res F x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x))))) =
          fun x => ((RCLike.re (c * z) : ℝ) : ℂ) * (((RCLike.re (x a) : ℝ) : ℂ) * (l (JacquetFunctionals.res F x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x))))) +
            ((RCLike.re (c * (RCLike.I * z)) : ℝ) : ℂ) * (((RCLike.im (x a) : ℝ) : ℂ) * (l (JacquetFunctionals.res F x) * ek (-(c * SymmetricFunctions.sup 0 (JacquetFunctionals.ur x))))) := by
        funext x; rw [re_dec]; push_cast; ring
      rw [e2, integral_add (w1.1.const_mul _) (w2.1.const_mul _), integral_const_mul, integral_const_mul]; ring
    · simp
  · have w1 := (wt k1d k3 dres nxi μ c M l hμ hl hD F hF b z (fun _ => 1) continuous_const (fun x => by simp) (fun _ _ => rfl)).2
    simp only [Complex.ofReal_one, one_mul] at w1 ⊢
    rw [w1]
    split_ifs
    · rw [integral_const_mul]; ring
    · simp

end GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative
