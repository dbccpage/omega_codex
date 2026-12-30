import Gln.AnabelianGeometry.Foundations.LinearAlgebra.HermiteNormalForm.Existence
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.HermiteNormalForm.FiniteCodimension
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem hermite_normal_form_holds : HermiteNormalForm := by
  intro k _ r L
  refine ⟨fun hf => ?_, fun H hdet hR => ?_⟩
  · obtain ⟨H, hH, hR⟩ := exists_hermiteNormalForm_range_eq r L (exists_ne_zero_smul_mem_of_finite_quotient L)
    exact ⟨H, ⟨hH, hR⟩, fun K hK => hermiteNormalForm_unique_of_range_eq r K H hK.1 hH (hK.2.trans hR.symm)⟩
  · have full : ∀ v : Fin r → k[X], H.det • v ∈ L := by
      intro v
      rw [← hR]
      refine ⟨H.adjugate *ᵥ v, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    obtain ⟨K, hK, hKR⟩ := exists_hermiteNormalForm_range_eq r L ⟨H.det, hdet, full⟩
    obtain ⟨fin, dim⟩ := finrank_quotient_range_eq_natDegree_det K hK
    rw [hKR] at fin dim
    refine ⟨fin, dim.trans ?_⟩
    have cK : ∀ j, ∃ a : Fin r → k[X], H *ᵥ a = fun i => K i j := by
      intro j
      have := column_mem_range_toLin K j
      rw [hKR, ← hR] at this
      obtain ⟨a, ha⟩ := this
      exact ⟨a, ha⟩
    have cH : ∀ j, ∃ a : Fin r → k[X], K *ᵥ a = fun i => H i j := by
      intro j
      have := column_mem_range_toLin H j
      rw [hR, ← hKR] at this
      obtain ⟨a, ha⟩ := this
      exact ⟨a, ha⟩
    choose a ha using cK
    choose b hb using cH
    have eK : K = H * Matrix.of fun l j => a j l := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, ← congrFun (ha j) i]
      simp [Matrix.mulVec, dotProduct]
    have eH : H = K * Matrix.of fun l j => b j l := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, ← congrFun (hb j) i]
      simp [Matrix.mulVec, dotProduct]
    have dK := congrArg Matrix.det eK
    have dH := congrArg Matrix.det eH
    rw [Matrix.det_mul] at dK dH
    have hKne : K.det ≠ 0 := det_ne_zero_of_hermiteForm hK
    have hu : (Matrix.of fun l j => a j l).det * (Matrix.of fun l j => b j l).det = 1 := by
      apply mul_left_cancel₀ hKne
      calc K.det * ((Matrix.of fun l j => a j l).det * (Matrix.of fun l j => b j l).det)
          = (K.det * (Matrix.of fun l j => b j l).det) * (Matrix.of fun l j => a j l).det := by ring
        _ = K.det := by rw [← dH, ← dK]
        _ = K.det * 1 := (mul_one _).symm
    have hA := IsUnit.of_mul_eq_one _ hu
    rw [dK, Polynomial.natDegree_mul hdet hA.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit hA,
      add_zero]
