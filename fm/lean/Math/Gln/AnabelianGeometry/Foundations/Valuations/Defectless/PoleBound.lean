import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.ReversedPolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.DimensionBound
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_eq_evalAtGenerators_of_mem_monomialSpan (x : F) (m : ℕ) (f : F) (hf : f ∈ MonomialSpan₂ M x m) :
    ∃ G, f = EvalAtGenerators M x G := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, -, j, -, rfl⟩ := hy
    refine ⟨C (X ^ a) * X ^ j, ?_⟩
    rw [EvalAtGenerators, eval₂_mul, eval₂_C, eval₂_X_pow]
    show M.t ^ a * x ^ j = aeval M.t (X ^ a) * x ^ j
    rw [aeval_X_pow]
  | zero => exact ⟨0, by simp [EvalAtGenerators]⟩
  | add y z _ _ hy hz =>
    obtain ⟨G, rfl⟩ := hy; obtain ⟨G', rfl⟩ := hz
    exact ⟨G + G', by simp [EvalAtGenerators, eval₂_add]⟩
  | smul r y _ hy =>
    obtain ⟨G, rfl⟩ := hy
    exact ⟨C (C r) * G, by simp [EvalAtGenerators, eval₂_mul, Algebra.smul_def]⟩

theorem exists_eq_evalAtGenerators_inverseCoordinateModel (x : F) (c m : ℕ) (f : F) (hf : f ∈ MonomialSpan₂ M x m) :
    ∃ G, f * M.t⁻¹ ^ (m + c * Module.finrank Ω⟮M.t⟯ F) =
      EvalAtGenerators (InverseCoordinateModel M) (x * M.t⁻¹ ^ c) G := by
  have ht0 := gaussModel_coordinate_ne_zero M
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, j, hj, rfl⟩ := hy
    set e := m + c * Module.finrank Ω⟮M.t⟯ F - a - c * j with he
    have hcj : c * j ≤ c * Module.finrank Ω⟮M.t⟯ F := Nat.mul_le_mul_left _ hj.le
    refine ⟨C (X ^ e) * X ^ j, ?_⟩
    rw [EvalAtGenerators, eval₂_mul, eval₂_C, eval₂_X_pow]
    show M.t ^ a * x ^ j * M.t⁻¹ ^ (m + c * Module.finrank Ω⟮M.t⟯ F) =
      aeval M.t⁻¹ (X ^ e) * (x * M.t⁻¹ ^ c) ^ j
    rw [aeval_X_pow]
    rw [show m + c * Module.finrank Ω⟮M.t⟯ F = a + (e + c * j) by omega, pow_add, pow_add,
      mul_pow, ← pow_mul]
    have : M.t ^ a * M.t⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    calc M.t ^ a * x ^ j * (M.t⁻¹ ^ a * (M.t⁻¹ ^ e * M.t⁻¹ ^ (c * j)))
        = (M.t ^ a * M.t⁻¹ ^ a) * (M.t⁻¹ ^ e * (x ^ j * M.t⁻¹ ^ (c * j))) := by ring
      _ = _ := by rw [this, one_mul, mul_comm c j]
  | zero => exact ⟨0, by simp [EvalAtGenerators]⟩
  | add y z _ _ hy hz =>
    obtain ⟨G, hG⟩ := hy; obtain ⟨G', hG'⟩ := hz
    exact ⟨G + G', by rw [add_mul, hG, hG']; simp [EvalAtGenerators, eval₂_add]⟩
  | smul r y _ hy =>
    obtain ⟨G, hG⟩ := hy
    exact ⟨C (C r) * G, by
      rw [Algebra.smul_def, mul_assoc, hG]; simp [EvalAtGenerators, eval₂_mul]⟩

theorem red_mul_of_mem₄ (i : Fin M.n) {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a * c) = M.red i a * M.red i c := by
  rw [reduction_eq_residueMap M i (mul_mem ha hc), reduction_eq_residueMap M i ha, reduction_eq_residueMap M i hc,
    ← map_mul]; rfl

theorem red_pow_of_mem₂ (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (k : ℕ) :
    M.red i (a ^ k) = M.red i a ^ k := by
  rw [reduction_eq_residueMap M i (pow_mem ha k), reduction_eq_residueMap M i ha, ← map_pow]; rfl

theorem t_inv_mem_and_red_inv (i : Fin M.n) : M.t⁻¹ ∈ M.V i ∧ M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := by
  have hv := (Gs_t_V M i).2 0 b.O.zero_mem
  rw [map_zero, sub_zero] at hv
  have hti : M.t⁻¹ ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 (by rw [map_inv₀, hv, inv_one])
  refine ⟨hti, ?_⟩
  have h1 := red_mul_of_mem₄ M i (coordinate_mem_valuationRing M i) hti
  rw [mul_inv_cancel₀ (gaussModel_coordinate_ne_zero M), reduction_eq_residueMap M i (M.V i).one_mem] at h1
  have h2 : M.R i ⟨1, (M.V i).one_mem⟩ = 1 := map_one _
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end

theorem monomialSpanResiduePoleBound_holds (h0 : M0) : MonomialSpanResiduePoleBound := by
  intro l _ Ω κ F _ _ _ _ b M x P hX
  have hX' := isIntegralGenerator_inverseCoordinateModel M x P hX
  refine ⟨MaxLowerCoeffDegree P * Module.finrank Ω⟮M.t⟯ F, fun m f hf hV i => ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩⟩
  · obtain ⟨G, rfl⟩ := exists_eq_evalAtGenerators_of_mem_monomialSpan M x m f hf
    exact red_evalAtGenerators_mem_place M h0 x P hX G hV i Q hQ
  · obtain ⟨G', hG'⟩ := exists_eq_evalAtGenerators_inverseCoordinateModel M x (MaxLowerCoeffDegree P) m f hf
    have hti := t_inv_mem_and_red_inv M
    have hV' : ∀ j, EvalAtGenerators (InverseCoordinateModel M) (x * M.t⁻¹ ^ MaxLowerCoeffDegree P) G' ∈ (InverseCoordinateModel M).V j :=
      fun j => by rw [← hG']; exact mul_mem (hV j) (pow_mem (hti j).1 _)
    have hQ' : (InverseCoordinateModel M).red i (InverseCoordinateModel M).t ∈ Q.1 := by
      show M.red i M.t⁻¹ ∈ Q.1
      rw [(hti i).2]; exact (Q.1.mem_or_inv_mem _).resolve_left hQ
    have := red_evalAtGenerators_mem_place (InverseCoordinateModel M) h0 _ _ hX' G' hV' i Q hQ'
    rw [← hG'] at this
    change M.red i (f * M.t⁻¹ ^ (m + MaxLowerCoeffDegree P * Module.finrank Ω⟮M.t⟯ F)) ∈ Q.1 at this
    rw [red_mul_of_mem₄ M i (hV i) (pow_mem (hti i).1 _), red_pow_of_mem₂ M i (hti i).1, (hti i).2,
      inv_pow, ← div_eq_mul_inv] at this
    exact this

theorem monomialSpan_dimensionBound_holds (h0 : M0) : RiemannRochSpaceCountBound :=
  monomialSpan_dimensionBound_of_riemannRoch h0 (monomialSpanResiduePoleBound_holds h0) residueRiemannRochBound_holds

end PadicSections.G.LocalCurveModels
