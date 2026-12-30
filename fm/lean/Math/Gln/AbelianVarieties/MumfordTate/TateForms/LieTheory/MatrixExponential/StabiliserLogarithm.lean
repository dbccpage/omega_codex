import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.Logarithm
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.DerivationNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

variable {F : Type} [RCLike F]
theorem ev_exp_of_der {X : Mat F n} {w : Ten F J n} (h : der X w = 0) :
    ev w (NormedSpace.exp X) = w := by
  rw [tensor_eval_exp_eq_exp_derivation]
  have := linear_ode_solution_one_eq_exp (tensorDerivationCLM X) (fun _ => w)
    (fun s => by rw [tensorDerivationCLM_apply, h]; exact hasDerivAt_const s w)
  exact this.symm
theorem exp_mem_stabiliser_of_mem_stabiliserLie {W : Submodule F (Ten F J (g + g))} {X} (h : X ∈ stabL W) :
    NormedSpace.exp X ∈ stabG W := by
  obtain ⟨hsp, hW⟩ := h
  refine ⟨?_, fun w hw => ?_⟩
  · have hder : der X (fun i : Fin 2 → Fin (g + g) => StandardAlternatingMatrix₂ F g (i 0) (i 1)) = 0 := by
      rw [der_two]
      funext i
      have : Xᵀ * StandardAlternatingMatrix₂ F g + StandardAlternatingMatrix₂ F g * X = 0 := hsp
      have h2 := congrFun (congrFun this (i 0)) (i 1)
      simpa using h2
    have hev := ev_exp_of_der hder
    rw [ev_two] at hev
    show (NormedSpace.exp X)ᵀ * StandardAlternatingMatrix₂ F g * NormedSpace.exp X = StandardAlternatingMatrix₂ F g
    ext a b
    simpa using congrFun hev ![a, b]
  · rw [tensor_eval_exp_eq_exp_derivation]
    exact exp_apply_mem_of_invariant (tensorDerivationCLM X) W (fun v hv => hW v hv) w hw

theorem exists_stabiliser_logarithm_identity_frame (F : Type) [RCLike F] (g : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    ∃ ε > (0 : ℝ), ∀ (W : Submodule F (Ten F J (g + g))) (T : Mat F (g + g)),
      T ∈ stabG W → nm (T - 1) ≤ ε → ∃ Y ∈ stabL W, NormedSpace.exp Y = T ∧
        nm Y ≤ 2 * nm (T - 1) := by
  set c₁ : ℝ := Fintype.card (J → Fin (g + g)) * Fintype.card J with hc₁
  set cE : ℝ := nm (StandardAlternatingMatrix₂ F g) with hcE
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hcE0 : 0 ≤ cE := matrixNorm_nonneg₅ _
  have hD : 0 < 1 + c₁ + cE ^ 2 := by positivity
  refine ⟨1 / (64 * (1 + c₁ + cE ^ 2)), by positivity, ?_⟩
  intro W T hT hn
  have hT0 := matrixNorm_nonneg₅ (T - 1)
  have hεD : 1 / (64 * (1 + c₁ + cE ^ 2)) * (1 + c₁ + cE ^ 2) = 1 / 64 := by
    field_simp
  have hnD : nm (T - 1) * (1 + c₁ + cE ^ 2) ≤ 1 / 64 := by
    rw [← hεD]; exact mul_le_mul_of_nonneg_right hn hD.le
  have hn8 : nm (T - 1) ≤ 1 / 8 := by nlinarith
  obtain ⟨Y, hY, hYn⟩ := exists_log hn8
  have hY0 := matrixNorm_nonneg₅ Y
  have hYD : nm Y * (1 + c₁ + cE ^ 2) ≤ 1 / 32 := by nlinarith
  refine ⟨Y, ⟨?_, ?_⟩, hY, hYn⟩
  ·
    have hEE : StandardAlternatingMatrix₂ F g * StandardAlternatingMatrix₂ F g = -1 := symplecticForm_mul_self
    have hEinv : (StandardAlternatingMatrix₂ F g)⁻¹ = -StandardAlternatingMatrix₂ F g :=
      Matrix.inv_eq_left_inv (by rw [neg_mul, hEE, neg_neg])
    have hEu : IsUnit (StandardAlternatingMatrix₂ F g) := IsSymplecticMatrix.isUnit isSymplectic_symplecticForm
    have hY' : NormedSpace.exp (StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g) = T := by
      have e1 : StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g = StandardAlternatingMatrix₂ F g * (-Yᵀ) * (StandardAlternatingMatrix₂ F g)⁻¹ := by
        rw [hEinv]; noncomm_ring
      rw [e1, Matrix.exp_conj _ _ hEu, Matrix.exp_neg, Matrix.exp_transpose, hY]
      have hSp : Tᵀ * StandardAlternatingMatrix₂ F g * T = StandardAlternatingMatrix₂ F g := hT.1
      have hTi : (Tᵀ)⁻¹ = StandardAlternatingMatrix₂ F g * T * (StandardAlternatingMatrix₂ F g)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hEinv, ← mul_assoc, ← mul_assoc, hSp, mul_neg, hEE, neg_neg]
      rw [hTi, hEinv]
      calc StandardAlternatingMatrix₂ F g * (StandardAlternatingMatrix₂ F g * T * -StandardAlternatingMatrix₂ F g) * -StandardAlternatingMatrix₂ F g
          = (StandardAlternatingMatrix₂ F g * StandardAlternatingMatrix₂ F g) * T * (StandardAlternatingMatrix₂ F g * StandardAlternatingMatrix₂ F g) := by noncomm_ring
        _ = T := by rw [hEE]; simp
    have hY'n : nm (StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g) ≤ cE ^ 2 * nm Y := by
      have h1 := matrixNorm_mul_le₄ (StandardAlternatingMatrix₂ F g * Yᵀ) (StandardAlternatingMatrix₂ F g)
      have h2 := matrixNorm_mul_le₄ (StandardAlternatingMatrix₂ F g) Yᵀ
      rw [matrixNorm_transpose] at h2
      have h3 := matrixNorm_nonneg₅ (StandardAlternatingMatrix₂ F g * Yᵀ)
      calc nm (StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g) ≤ nm (StandardAlternatingMatrix₂ F g * Yᵀ) * cE := h1
        _ ≤ (cE * nm Y) * cE := mul_le_mul_of_nonneg_right h2 hcE0
        _ = cE ^ 2 * nm Y := by ring
    set r := (1 + cE ^ 2) * nm Y with hr
    have hr1 : nm Y ≤ r := by nlinarith
    have hr2 : nm (StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g) ≤ r := by nlinarith
    have hr4 : r ≤ 1 / 4 := by nlinarith
    have hinj := entryNorm_exp_sub_exp_sub_le hr1 hr2 (by linarith)
    rw [hY, hY', sub_self, zero_sub, entryNorm_neg_eq] at hinj
    have h0 := matrixNorm_nonneg₅ (Y - StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g)
    have hz : nm (Y - StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g) = 0 := by nlinarith
    have hYeq : Y = StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g := sub_eq_zero.1 (eq_zero_of_nm_eq_zero.1 hz)
    show Yᵀ * StandardAlternatingMatrix₂ F g + StandardAlternatingMatrix₂ F g * Y = 0
    have h : StandardAlternatingMatrix₂ F g * Y = StandardAlternatingMatrix₂ F g * (StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g) := congrArg (fun Z => StandardAlternatingMatrix₂ F g * Z) hYeq
    rw [h]
    calc Yᵀ * StandardAlternatingMatrix₂ F g + StandardAlternatingMatrix₂ F g * (StandardAlternatingMatrix₂ F g * Yᵀ * StandardAlternatingMatrix₂ F g)
        = Yᵀ * StandardAlternatingMatrix₂ F g + (StandardAlternatingMatrix₂ F g * StandardAlternatingMatrix₂ F g) * Yᵀ * StandardAlternatingMatrix₂ F g := by noncomm_ring
      _ = 0 := by rw [hEE]; noncomm_ring
  ·
    intro w hw
    let V : Submodule F (Fin (Fintype.card (J → Fin (g + g))) → F) :=
      W.map (tensorFinEquiv F J (g + g)).toLinearMap
    have hδ : nm (tensorDerivationMatrix J Y) ≤ 1 / 16 := by
      have := norm_tensorDerivationMatrix_le (J := J) Y
      have h2 : c₁ * nm Y ≤ 1 / 32 := by nlinarith
      calc nm (tensorDerivationMatrix J Y) ≤ c₁ * nm Y := this
        _ ≤ 1 / 16 := by linarith
    have hkeep : matrixKeepsSubspace V (NormedSpace.exp (tensorDerivationMatrix J Y)) := by
      intro v hv
      obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.1 hv
      show NormedSpace.exp (tensorDerivationMatrix J Y) *ᵥ tensorFinEquiv F J (g + g) w' ∈ V
      rw [exp_tensorDerivationMatrix_mulVec, hY]
      exact Submodule.mem_map_of_mem (hT.2 w' hw')
    have hm := matrixKeepsSubspace_small_logarithm V _ hδ hkeep (tensorFinEquiv F J (g + g) w) (Submodule.mem_map_of_mem hw)
    rw [tensorDerivationMatrix_mulVec] at hm
    obtain ⟨w', hw', he⟩ := Submodule.mem_map.1 hm
    have : w' = der Y w := (tensorFinEquiv F J (g + g)).injective he
    rwa [← this]

theorem exists_log_stab (F : Type) [RCLike F] (g : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    ∃ ε > (0 : ℝ), ∀ (W : Submodule F (Ten F J (g + g))) (k T : Mat F (g + g)), IsSymplecticMatrix k →
      T ∈ stabG W → nm (k * T * k⁻¹ - 1) ≤ ε → ∃ Y ∈ stabL W, NormedSpace.exp Y = T ∧
        nm (k * Y * k⁻¹) ≤ 2 * nm (k * T * k⁻¹ - 1) := by
  obtain ⟨ε, hε, hcore⟩ := exists_stabiliser_logarithm_identity_frame F g J
  refine ⟨ε, hε, fun W k T hk hT hn => ?_⟩
  obtain ⟨W', hG, hL⟩ := exists_stab_frame W hk
  obtain ⟨Y', hY'L, hY'e, hY'n⟩ := hcore W' (k * T * k⁻¹) ((hG T).2 hT) hn
  have hku : IsUnit k := IsSymplecticMatrix.isUnit hk
  have hdet : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).mp hku
  have hkY : k * (k⁻¹ * Y' * k) * k⁻¹ = Y' := by
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, mul_one]
  refine ⟨k⁻¹ * Y' * k, (hL _).1 (by rw [hkY]; exact hY'L), ?_, by rw [hkY]; exact hY'n⟩
  rw [Matrix.exp_conj' _ _ hku, hY'e]
  rw [← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul, mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, mul_one]

end MumfordTateTateForms
