import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.DiagonalCoordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.ModulusCharacter

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaUnipotentBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cnt' (n : ℕ) (x : Fin n → ℝ) : ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (x p.1.2)⁻¹ = ∏ i : Fin n, (x i)⁻¹ ^ i.val := by
  have h1 : ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (x p.1.2)⁻¹ = ∏ p : Fin n × Fin n, if p.1 < p.2 then (x p.2)⁻¹ else 1 := by
    rw [← Finset.prod_filter, Finset.prod_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) (fun p => (x p.2)⁻¹)]
  rw [h1, ← Finset.univ_product_univ, Finset.prod_product_right]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have c2 : (Finset.univ.filter fun a : Fin n => a < i).card = i.val := by
    rw [show (Finset.univ.filter fun a : Fin n => a < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
  rw [c2]

theorem schwartz_norm_le_inv_pow (Ψ : 𝓢(Mx n 𝕜, ℂ)) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Ψ x‖ ≤ C * ((1 + ‖x‖) ^ k)⁻¹ := by
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Ψ, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (le_refl k) (le_refl 0) Ψ x
  rw [norm_iteratedFDeriv_zero] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem ent (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (X : Matrix (Fin n) (Fin n) 𝕜) (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) (a b : Fin n) : ‖X a b‖ ≤ n * ‖(of.symm (X * o.val) : Mx n 𝕜)‖ := by
  have e : X = (X * o.val) * o.inv := by rw [Matrix.mul_assoc, o.val_inv, Matrix.mul_one]
  have hb := ((hiw 𝕜 n).2.2.1 o ho).1
  calc ‖X a b‖ = ‖∑ c, (X * o.val) a c * o.inv c b‖ := by conv_lhs => rw [e, Matrix.mul_apply]
    _ ≤ ∑ c : Fin n, ‖(of.symm (X * o.val) : Mx n 𝕜)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_mul]
        have h1 : ‖(X * o.val) a c‖ ≤ ‖(of.symm (X * o.val) : Mx n 𝕜)‖ :=
          (norm_le_pi_norm ((of.symm (X * o.val) : Mx n 𝕜) a) c).trans (norm_le_pi_norm (of.symm (X * o.val) : Mx n 𝕜) a)
        calc _ ≤ ‖(of.symm (X * o.val) : Mx n 𝕜)‖ * 1 := mul_le_mul h1 (hb c b).2 (norm_nonneg _) (norm_nonneg _)
          _ = _ := mul_one _
    _ = _ := by simp

theorem rl (n k m N : ℕ) (hk : k = m + n * N) (Y V : ℝ) (T : Fin n → ℝ) (hY : 0 ≤ Y) (hV0 : 0 ≤ V) (hT0 : ∀ j, 0 ≤ T j) (hV : V ≤ n * Y) (hT : ∀ j, T j ≤ n * Y) :
    ((1 + Y) ^ k)⁻¹ ≤ ((n : ℝ) + 1) ^ k * ((1 + V) ^ (-(m : ℝ)) * ∏ j, ((1 + T j) ^ N)⁻¹) := by
  have h1 : 1 + n * Y ≤ ((n : ℝ) + 1) * (1 + Y) := by nlinarith
  have h2 : (1 + V) ^ m * ∏ j, (1 + T j) ^ N ≤ (1 + n * Y) ^ k := by
    rw [hk, pow_add, pow_mul']
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) ?_ (Finset.prod_nonneg fun j _ => by have := hT0 j; positivity) (by positivity)
    calc ∏ j, (1 + T j) ^ N ≤ ∏ _j : Fin n, (1 + n * Y) ^ N := Finset.prod_le_prod₀ (fun j _ => by have := hT0 j; positivity)
          fun j _ => pow_le_pow_left₀ (by have := hT0 j; positivity) (by linarith [hT j]) _
      _ = _ := by simp
  have h3 : (1 + V) ^ m * ∏ j, (1 + T j) ^ N ≤ ((n : ℝ) + 1) ^ k * (1 + Y) ^ k := by
    rw [← mul_pow]; exact h2.trans (pow_le_pow_left₀ (by positivity) h1 _)
  have hP : 0 < ∏ j, (1 + T j) ^ N := Finset.prod_pos fun j _ => by have := hT0 j; positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Finset.prod_inv_distrib, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_comm ((1 + Y) ^ k)]
  exact h3

end GeneralLinearForms.Proofs₂.ZetaUnipotentBound
