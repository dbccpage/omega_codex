import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TaylorRemainder
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.NilpotentTaylorFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.NilpotentTaylorExpansion
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.FrechetLieDerivative GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exp_sq_zero (Y : Matrix (Fin n) (Fin n) 𝕜) (h : Y * Y = 0) : NormedSpace.exp Y = 1 + Y := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  show ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • Y ^ k = 1 + Y
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hk2 : 2 ≤ k := by simp at hk; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
    rw [pow_add, pow_two, h, zero_mul, smul_zero]

theorem lieDeriv_real_smul {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : li ((t : 𝕜) • X) f = (t : ℂ) • li X f := by
  obtain ⟨Φ, H⟩ := rep_one hf
  funext x
  simp only [Pi.smul_apply, H.lieDeriv_eq_fderiv_of_rep]
  have : uv (x.val * ((t : 𝕜) • X)) = t • uv (x.val * X) := by
    show (x.val * ((t : 𝕜) • X) : Matrix _ _ 𝕜) = t • (x.val * X)
    rw [Matrix.mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [this, map_smul, Complex.real_smul, smul_eq_mul]

theorem main : InducedSpaceStability → SmoothNormPolynomialGrowth → FirstOrderTaylorSmoothNorm → SquareZeroTaylorFormula := by
  intro hk1d h3 h6 𝕜 _ n L R N
  obtain ⟨A6, δ, hδ, h6'⟩ := h6 𝕜 n L R N
  obtain ⟨A', hA', hr⟩ := r3' (𝕜 := 𝕜) (n := n) h3 L R N
  set K : ℝ := (Fintype.card (Fin n × Fin n × Bool) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨|A6| + (A' + 1 + K) / δ ^ 2, fun M hM f hf B X t hX2 hX ht hB => ?_⟩
  have hB0 := derivBound_nonneg₂ hB
  have hsq : ((t : 𝕜) • X) * ((t : 𝕜) • X) = 0 := by rw [Matrix.smul_mul, Matrix.mul_smul, hX2]; simp
  have hval : (ex ((t : 𝕜) • X)).val = 1 + (t : 𝕜) • X := by
    have : (ex ((t : 𝕜) • X)).val = NormedSpace.exp ((t : 𝕜) • X) := IsUnit.unit_spec _
    rw [this, exp_sq_zero _ hsq]
  refine ⟨hval, ?_⟩
  set y := ex ((t : 𝕜) • X) with hy
  have hy1 : y.val - 1 = (t : 𝕜) • X := by rw [hval, add_sub_cancel_left]
  have hent : ∀ a b, ‖(y.val - 1) a b‖ ≤ |t| := fun a b => by
    rw [hy1, Matrix.smul_apply, norm_smul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX a b)
  have efun : (fun x => f (x * y) - f x - t * li X f x) = fun x => f (x * y) - f x - li (y.val - 1) f x := by
    funext x
    rw [hy1, lieDeriv_real_smul hf.1]; rfl
  rw [efun]
  have hpos : 0 ≤ (A' + 1 + K) / δ ^ 2 := by positivity
  by_cases htd : |t| ≤ δ
  · have := h6' M hM f hf B y |t| (abs_nonneg _) htd hent hB
    rw [sq_abs] at this
    intro w hw x hx
    refine (this w hw x hx).trans ?_
    have h1 : A6 * t ^ 2 * B ≤ |A6| * t ^ 2 * B := by gcongr; exact le_abs_self _
    have h2 : 0 ≤ (A' + 1 + K) / δ ^ 2 * t ^ 2 * B := by positivity
    nlinarith
  · have htd' : δ < |t| := not_le.mp htd
    have hinvv : y.inv = 1 - (t : 𝕜) • X := by
      have : y.val * (1 - (t : 𝕜) • X) = 1 := by
        rw [hval, add_mul, mul_sub, mul_sub, hsq]; simp
      have h' : (y⁻¹).val = 1 - (t : 𝕜) • X := Units.inv_eq_of_mul_eq_one_right this
      exact h'
    have hsm : ∀ a b, ‖((t : 𝕜) • X) a b‖ ≤ 1 := fun a b => by
      rw [Matrix.smul_apply, norm_smul, RCLike.norm_ofReal]
      calc |t| * ‖X a b‖ ≤ 1 * 1 := mul_le_mul ht (hX a b) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hbn : HasEntriesBoundedBy 2 y := fun a b => ⟨by
      rw [hval, Matrix.add_apply]
      exact (norm_add_le _ _).trans (by linarith [one_le (𝕜 := 𝕜) a b, hsm a b]), by
      rw [hinvv, Matrix.sub_apply]
      exact (norm_sub_le _ _).trans (by linarith [one_le (𝕜 := 𝕜) a b, hsm a b])⟩
    have p1 := hr M hM f hf B y hbn (derivBound_mono_order (by omega) hB)
    have p2 : PBk N f B := derivBound_mono_order (by omega) hB
    have p3 := PBk_li_of_norm_apply_le hf.1 (derivBound_mono_order (by omega) hB : PBk (N + 1) f B) (y.val - 1) 1 (fun a b => by rw [hy1]; exact hsm a b)
    intro w hw x hx
    have e : (fun x => f (x * y) - f x - li (y.val - 1) f x) = (-1 : ℂ) • li (y.val - 1) f + ((-1 : ℂ) • f + FrechetLieDerivative.RightTranslate₂ y f) := by
      funext x; simp [FrechetLieDerivative.RightTranslate₂]; ring
    rw [e, wordDeriv_smul_add₂ (Sm_li_of_Sm hf.1 _) (smooth_smul_add₃ hf.1 (smooth_translate_right hf.1 y) (-1)), wordDeriv_smul_add₂ hf.1 (smooth_translate_right hf.1 y)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    have q1 := p1 w hw x hx
    have q2 := p2 w hw x hx
    have q3 := p3 w hw x hx
    have tri : ‖-wordDerivative w (li (y.val - 1) f) x + (-wordDerivative w f x + wordDerivative w (FrechetLieDerivative.RightTranslate₂ y f) x)‖ ≤ (A' + 1 + K) * B := by
      refine (norm_add_le _ _).trans ?_
      have := norm_add_le (-wordDerivative w f x) (wordDerivative w (FrechetLieDerivative.RightTranslate₂ y f) x)
      rw [norm_neg] at this ⊢
      rw [one_mul] at q3
      nlinarith
    refine tri.trans ?_
    have hq : 1 ≤ t ^ 2 / δ ^ 2 := by
      rw [one_le_div (by positivity), ← sq_abs t]
      exact pow_le_pow_left₀ hδ.le htd'.le 2
    have h1 : (A' + 1 + K) * B ≤ (A' + 1 + K) / δ ^ 2 * t ^ 2 * B := by
      have : (A' + 1 + K) / δ ^ 2 * t ^ 2 * B = (A' + 1 + K) * B * (t ^ 2 / δ ^ 2) := by ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) hq
    have h2 : 0 ≤ |A6| * t ^ 2 * B := by positivity
    nlinarith

end GeneralLinearForms.Proofs₂.NilpotentTaylorExpansion
