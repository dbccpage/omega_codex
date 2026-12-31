import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SmoothVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.SchwarzLemma

open Complex Matrix RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev Q (n : ℕ) : Type := Fin n × Fin n × Bool
def RealBasisElement (p : Q n) : Matrix (Fin n) (Fin n) 𝕜 := single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)
def cf (Y : Matrix (Fin n) (Fin n) 𝕜) (p : Q n) : ℝ := if p.2.2 then (RCLike.im (Y p.1 p.2.1) : ℝ) else RCLike.re (Y p.1 p.2.1)

theorem lie_finset_sum_smul {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) {ι : Type} (S : Finset ι) (r : ι → ℝ) (X : ι → Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    lie (MonoidHom.id _) (∑ q ∈ S, r q • X q) f g = ∑ q ∈ S, (r q : ℂ) * lie (MonoidHom.id _) (X q) f g := by
  let T : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] ℂ :=
    { toFun := fun X => fderiv ℝ (ex0 f) (vl g) (mulL g.val X)
      map_add' := fun a b => map_add ((fderiv ℝ (ex0 f) (vl g)).comp (mulL g.val)) (a : Mx n 𝕜) b
      map_smul' := fun c a => map_smul ((fderiv ℝ (ex0 f) (vl g)).comp (mulL g.val)) c (a : Mx n 𝕜) }
  have h : ∀ X, lie (MonoidHom.id _) X f g = T X := fun X => lie_eq hf X g
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, h, Complex.real_smul]

variable {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)

theorem lie_dec {φ : H → ℂ} (hφ : SmoothAt j φ) (Y : Matrix (Fin n) (Fin n) 𝕜) (z : H) :
    lie j Y φ z = ∑ p : Q n, (cf Y p : ℂ) * lie j (RealBasisElement p) φ z := by
  have hs : Sm (fun h => φ (z * j h)) := fun g' => by
    obtain ⟨Φ, hΦ, h⟩ := hφ (z * j g')
    exact ⟨Φ, hΦ, fun h' => by rw [← h h']; simp [mul_assoc]⟩
  have e : ∀ X, lie j X φ z = lie (MonoidHom.id _) X (fun h => φ (z * j h)) 1 := fun X => by simp [lie]
  rw [e]
  conv_lhs => rw [GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference.mat_dec Y]
  rw [lie_finset_sum_smul hs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e]; rfl

theorem lie_conj (φ : H → ℂ) (g : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) (z : H) :
    lie j X (fun x => φ (x * j g)) z = lie j (g⁻¹.val * X * g.val) φ (z * j g) := by
  unfold lie
  congr 1
  funext t
  change φ (z * j _ * j g) = φ (z * j g * j _)
  rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  congr 3
  apply Units.ext
  change NormedSpace.exp ((t : 𝕜) • X) * g.val = g.val * NormedSpace.exp ((t : 𝕜) • (g⁻¹.val * X * g.val))
  have : (t : 𝕜) • (g⁻¹.val * X * g.val) = g⁻¹.val * ((t : 𝕜) • X) * g.val := by simp
  rw [this, Matrix.exp_units_conj', ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

theorem sum_abs_adjoint_coeff_le {g : GL (Fin n) 𝕜} {C : ℝ} (hg : HasEntriesBoundedBy C g) (hC : 1 ≤ C) (p : Q n) :
    ∑ q : Q n, |cf (g⁻¹.val * (RealBasisElement p : Matrix (Fin n) (Fin n) 𝕜) * g.val) q| ≤ (2 * (n : ℝ) ^ 2 + 1) * C ^ 2 := by
  have h1 : ∀ q : Q n, |cf (g⁻¹.val * (RealBasisElement p : Matrix (Fin n) (Fin n) 𝕜) * g.val) q| ≤ C ^ 2 := by
    intro q
    have h2 : |cf (g⁻¹.val * (RealBasisElement p : Matrix (Fin n) (Fin n) 𝕜) * g.val) q| ≤ ‖(g⁻¹.val * (RealBasisElement p : Matrix (Fin n) (Fin n) 𝕜) * g.val) q.1 q.2.1‖ := by
      unfold cf; split_ifs
      · exact RCLike.abs_im_le_norm _
      · exact RCLike.abs_re_le_norm _
    refine h2.trans ?_
    have h3 : (g⁻¹.val * (RealBasisElement p : Matrix (Fin n) (Fin n) 𝕜) * g.val) q.1 q.2.1 = g.inv q.1 p.1 * (if p.2.2 then (RCLike.I : 𝕜) else 1) * g.val p.2.1 q.2.1 := by
      rw [RealBasisElement, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single p.1]
      · rw [Matrix.single_mul_apply_same, mul_assoc]; rfl
      · intro k _ hk
        rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk, mul_zero]
      · simp
    rw [h3, norm_mul, norm_mul]
    have h4 : ‖(if p.2.2 then (RCLike.I : 𝕜) else 1)‖ ≤ 1 := by
      split_ifs
      · by_cases h0 : (RCLike.I : 𝕜) = 0
        · simp [h0]
        · exact (RCLike.norm_I_of_ne_zero h0).le
      · simp
    calc _ ≤ C * 1 * C := by
          gcongr
          · exact (hg _ _).2
          · exact (hg _ _).1
      _ = C ^ 2 := by ring
  calc _ ≤ ∑ _q : Q n, C ^ 2 := Finset.sum_le_sum fun q _ => h1 q
    _ = (2 * (n : ℝ) ^ 2) * C ^ 2 := by simp [Fintype.card_prod]; left; ring
    _ ≤ _ := by nlinarith [sq_nonneg C]

end GeneralLinearForms.Proofs₂.SmoothModerateGrowth
