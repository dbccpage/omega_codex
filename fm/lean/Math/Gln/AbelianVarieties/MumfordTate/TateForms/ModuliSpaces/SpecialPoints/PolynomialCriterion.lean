import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SpecialPoints.RegularElement
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SpecialPoints.RationalCentralizerDensity

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem symplecticLie_conj_of_symplectic {S T X : Mat ℝ (g + g)} (hS : IsSymplecticMatrix S) (hT : IsSymplecticMatrix T) (hST : S * T = 1)
    (hTS : T * S = 1) (hX : IsInSymplecticLieAlgebra X) : IsInSymplecticLieAlgebra (S * X * T) := by
  have h1 : Sᵀ * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * T := by
    have e : Sᵀ * StandardAlternatingMatrix₂ ℝ g * S = StandardAlternatingMatrix₂ ℝ g := hS
    calc Sᵀ * StandardAlternatingMatrix₂ ℝ g = Sᵀ * StandardAlternatingMatrix₂ ℝ g * (S * T) := by rw [hST, mul_one]
      _ = StandardAlternatingMatrix₂ ℝ g * T := by rw [← mul_assoc, e]
  have h2 : StandardAlternatingMatrix₂ ℝ g * S = Tᵀ * StandardAlternatingMatrix₂ ℝ g := by
    have e : Tᵀ * StandardAlternatingMatrix₂ ℝ g * T = StandardAlternatingMatrix₂ ℝ g := hT
    calc StandardAlternatingMatrix₂ ℝ g * S = Tᵀ * StandardAlternatingMatrix₂ ℝ g * T * S := by rw [e]
      _ = Tᵀ * StandardAlternatingMatrix₂ ℝ g := by rw [mul_assoc, hTS, mul_one]
  unfold IsInSymplecticLieAlgebra at hX ⊢
  have key : Tᵀ * (Xᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * X) * T = 0 := by rw [hX, mul_zero, zero_mul]
  rw [← key, transpose_mul, transpose_mul]
  simp only [mul_add, add_mul, mul_assoc]
  rw [h1, ← mul_assoc (StandardAlternatingMatrix₂ ℝ g) S, h2]
  simp only [mul_assoc]

theorem commute_aeval_real_matrix {A B : Mat ℝ (g + g)} (h : Commute A B) (q : Polynomial ℝ) :
    Commute A (Polynomial.aeval B q) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

theorem special_of_poly {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) {x : Mat ℚ (g + g)} (hx : IsInSymplecticLieAlgebra x)
    {q : Polynomial ℝ} (h : FrameComplexStructure₅ k = Polynomial.aeval (qr x) q) : Special k := by
  have hX : IsInSymplecticLieAlgebra (qr x) := hx.map (Rat.castHom ℝ)
  have hJX : FrameComplexStructure₅ k * qr x = qr x * FrameComplexStructure₅ k := by
    rw [h]; exact (commute_aeval_real_matrix (Commute.refl (qr x)) q).eq.symm
  have hkk : k * k⁻¹ = 1 := symplectic_matrix_mul_inv_cancel hk
  have hkk' : k⁻¹ * k = 1 := symplectic_matrix_inv_mul_cancel hk
  have hkinv : IsSymplecticMatrix k⁻¹ := hk.inv
  have hy : IsInSymplecticLieAlgebra (k * qr x * k⁻¹) := symplecticLie_conj_of_symplectic hk hkinv hkk hkk' hX
  have hkJ : k * FrameComplexStructure₅ k = StandardAlternatingMatrix₂ ℝ g * k := by
    simp only [FrameComplexStructure₅]; rw [← mul_assoc, ← mul_assoc, hkk, one_mul]
  have hJk : FrameComplexStructure₅ k * k⁻¹ = k⁻¹ * StandardAlternatingMatrix₂ ℝ g := by
    simp only [FrameComplexStructure₅]; rw [mul_assoc, hkk, mul_one]
  have hyE : k * qr x * k⁻¹ * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * (k * qr x * k⁻¹) := by
    calc k * qr x * k⁻¹ * StandardAlternatingMatrix₂ ℝ g = k * qr x * (k⁻¹ * StandardAlternatingMatrix₂ ℝ g) := by simp only [mul_assoc]
      _ = k * qr x * (FrameComplexStructure₅ k * k⁻¹) := by rw [hJk]
      _ = k * (FrameComplexStructure₅ k * qr x) * k⁻¹ := by rw [hJX]; simp only [mul_assoc]
      _ = (k * FrameComplexStructure₅ k) * qr x * k⁻¹ := by simp only [mul_assoc]
      _ = StandardAlternatingMatrix₂ ℝ g * (k * qr x * k⁻¹) := by rw [hkJ]; simp only [mul_assoc]
  have hys : (k * qr x * k⁻¹)ᵀ = -(k * qr x * k⁻¹) := by
    have h1 : (k * qr x * k⁻¹)ᵀ * StandardAlternatingMatrix₂ ℝ g = -((k * qr x * k⁻¹) * StandardAlternatingMatrix₂ ℝ g) := by
      rw [hyE]; exact eq_neg_of_add_eq_zero_left hy
    have h2 : (k * qr x * k⁻¹)ᵀ * (StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g) = -((k * qr x * k⁻¹) * (StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g)) := by
      rw [← mul_assoc, h1, neg_mul, mul_assoc]
    rw [symplecticForm_mul_self, mul_neg, mul_one, mul_neg, mul_one, neg_neg] at h2
    exact neg_eq_iff_eq_neg.mp h2
  obtain ⟨W, hWs, hWE, hWy, hWsep⟩ := exists_skew_separable_commuting hys hyE
  have hW : IsInSymplecticLieAlgebra W := by
    unfold IsInSymplecticLieAlgebra
    rw [hWs, neg_mul, hWE, neg_add_cancel]
  have hβ : IsInSymplecticLieAlgebra (k⁻¹ * W * k) := symplecticLie_conj_of_symplectic hkinv hk hkk' hkk hW
  have hkX : k * qr x = (k * qr x * k⁻¹) * k := by simp only [mul_assoc, hkk', mul_one]
  have hXk : qr x * k⁻¹ = k⁻¹ * (k * qr x * k⁻¹) := by simp only [← mul_assoc, hkk', one_mul]
  have hβX : (k⁻¹ * W * k) * qr x = qr x * (k⁻¹ * W * k) := by
    calc (k⁻¹ * W * k) * qr x = k⁻¹ * W * (k * qr x) := by simp only [mul_assoc]
      _ = k⁻¹ * (W * (k * qr x * k⁻¹)) * k := by nth_rewrite 1 [hkX]; simp only [mul_assoc]
      _ = k⁻¹ * ((k * qr x * k⁻¹) * W) * k := by rw [hWy]
      _ = (qr x * k⁻¹) * W * k := by rw [hXk]; simp only [mul_assoc]
      _ = qr x * (k⁻¹ * W * k) := by simp only [mul_assoc]
  have hβsep : (k⁻¹ * W * k).charpoly.Separable := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, hkk, one_mul]; exact hWsep
  obtain ⟨α, hα, hαx, hαs⟩ := exists_rat_symplectic_centralizer_separable x hβ hβX hβsep
  refine ⟨α, hα, hαs, ?_⟩
  have hαX : Commute (qr α) (qr x) := by
    have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) hαx
    rw [map_mul, map_mul] at this
    exact this
  rw [h]
  exact (commute_aeval_real_matrix hαX q).eq

end MumfordTateTateForms
