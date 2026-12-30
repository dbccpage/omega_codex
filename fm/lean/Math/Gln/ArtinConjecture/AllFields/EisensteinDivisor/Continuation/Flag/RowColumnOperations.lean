import Mathlib
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open Matrix
variable {B D : Type} [CommRing B] [CommRing D] [IsDomain D] [Algebra B D]

theorem normal (C C' : Matrix (Fin 2) (Fin 2) B) (q : B) (hq : algebraMap B D q ≠ 0) (unit : IsUnit (C' 0 0))
    (T : Matrix (Fin 2) (Fin 2) D) (h₁ : C.map (algebraMap B D) * T = 0) (h₂ : T * (C + q • C').map (algebraMap B D) = 0) :
    ∃ (y₁ y₂ r₁ r₂ : B) (d : Fin 3 → D), Associated y₁ (C 0 0) ∧ y₂ ∈ Ideal.span {C 0 0, C 1 0} ∧ C 1 0 ∈ Ideal.span {y₁, y₂} ∧
      (∀ (R : Type) [CommRing R] (g : B →+* R), g y₁ = 0 → g y₂ = 0 → (g (C 0 1) = 0 ∧ g (C 1 1) = 0 ↔ g r₁ = 0 ∧ g r₂ = 0)) ∧
      y₁ * r₂ - y₂ * r₁ = C.det ∧ r₂ + C'.det * (y₁ + q) = trace (C.adjugate * C') + q * C'.det ∧
      y₁ • d 0 + r₁ • d 1 = 0 ∧ y₂ • d 0 + r₂ • d 1 = 0 ∧ (-y₂) • d 1 + (y₁ + q) • d 2 = 0 ∧
      ∀ M : Submodule B D, (∀ i j, T i j ∈ M) ↔ ∀ i, d i ∈ M := by
  obtain ⟨e, i, f, g, ω, inv, hω, hC'⟩ : ∃ e i f g ω : B, e * i = 1 ∧ C'.det = ω ∧ C' = !![e, 0; g, i] * !![1, 0; 0, ω] * !![1, f; 0, 1] := by
    obtain ⟨i, hi⟩ := unit.exists_right_inv
    refine ⟨_, i, i * C' 0 1, C' 1 0, _, hi, rfl, ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;> simp [det_fin_two]
    · linear_combination -C' 0 1 * hi
    · linear_combination -C' 1 1 * hi
  rw [hω]
  obtain ⟨E, hE⟩ : IsUnit !![e, 0; g, i] := by simp [isUnit_iff_isUnit_det, inv]
  obtain ⟨F, hF⟩ : IsUnit !![1, f; 0, 1] := by simp [isUnit_iff_isUnit_det]
  obtain ⟨y₁, y₂, r₁, r₂, hC⟩ : ∃ y₁ y₂ r₁ r₂ : B, C = !![e, 0; g, i] * !![y₁, r₁; y₂, r₂] * !![1, f; 0, 1] := by
    let K := E⁻¹.1 * C * F⁻¹.1
    refine ⟨K 0 0, K 1 0, K 0 1, K 1 1, ?_⟩
    rw [← eta_fin_two K, ← hE, ← hF]
    simp only [K, mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul, mul_one]
  let m := (algebraMap B D).mapMatrix (m := Fin 2)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = m F * T * m E := ⟨_, rfl⟩
  have hT : T = m F⁻¹.1 * Z * m E⁻¹.1 := by
    simp only [hZ, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    simp only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  have k₁ : m !![y₁, r₁; y₂, r₂] * Z = 0 := (E.isUnit.map m).mul_right_eq_zero.1 (by
    have h : m C * T = 0 := h₁
    rw [hC, ← hE, ← hF, map_mul, map_mul] at h
    simp only [hZ, ← mul_assoc, h, zero_mul])
  have k₂ : Z * m (!![y₁, r₁; y₂, r₂] + q • !![1, 0; 0, ω]) = 0 := (F.isUnit.map m).mul_left_eq_zero.1 (by
    have h : T * m (E * (!![y₁, r₁; y₂, r₂] + q • !![1, 0; 0, ω]) * F) = 0 := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hE, hF, ← hC, ← hC']; exact h₂
    simp only [map_mul, mul_assoc] at h
    simp only [hZ, mul_assoc, h, mul_zero])
  simp [← Matrix.ext_iff, Fin.forall_fin_two, mul_apply, m] at k₁ k₂
  have tr : Z 0 0 = (-ω) • Z 1 1 := mul_left_cancel₀ hq (by
    rw [Algebra.smul_def, map_neg]; linear_combination k₂.1.1 + k₂.2.2 - k₁.1.1 - k₁.2.2)
  have span (M : Submodule B D) (P Q) (T : Matrix (Fin 2) (Fin 2) D) (h : ∀ i j, T i j ∈ M) (i j) : (m P * T * m Q) i j ∈ M := by
    simp only [mul_apply, m, RingHom.mapMatrix_apply, map_apply, ← Algebra.smul_def]
    refine sum_mem fun a _ => ?_
    rw [mul_comm, ← Algebra.smul_def]
    exact M.smul_mem _ (sum_mem fun b _ => M.smul_mem _ (h _ _))
  refine ⟨y₁, y₂, r₁, r₂, ![Z 0 1, Z 1 1, -Z 1 0], ⟨.mkOfMulEqOne e i inv, by simp [hC, mul_comm]⟩,
    Ideal.mem_span_pair.2 ⟨-g, e, by simp [hC]; linear_combination y₂ * inv⟩, Ideal.mem_span_pair.2 ⟨g, i, by simp [hC]⟩,
    fun R _ v a b => ?_, ?_, ?_, ?_, ?_, ?_, fun M => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp +contextual [hC, a, b, ((IsUnit.of_mul_eq_one _ inv).map v).mul_right_eq_zero, ((IsUnit.of_mul_eq_one_right _ inv).map v).mul_right_eq_zero]
  · simp [hC]; linear_combination -(y₁ * r₂ - y₂ * r₁) * inv
  · simp [hC, hC']; linear_combination -(r₂ + ω * y₁) * inv
  · simpa [Algebra.smul_def] using k₁.1.2
  · simpa [Algebra.smul_def] using k₁.2.2
  · simp [Algebra.smul_def]; linear_combination -k₂.2.1
  · have := span M F E T h
    rw [← hZ] at this
    simp [Fin.forall_fin_succ, this]
  · rw [hT]
    refine span M _ _ Z ?_
    simp only [Fin.forall_fin_two, tr]
    exact ⟨⟨M.smul_mem _ (h 1), h 0⟩, M.neg_mem_iff.1 (h 2), h 1⟩
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
