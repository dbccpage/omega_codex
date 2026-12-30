import Mathlib

noncomputable section

open Classical Matrix

namespace PadicSections.G.InterpolationCoefficients

variable {K Ω V : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem interp {d : ℕ} (φ : Fin d → V → Ω) (α : Fin d → V)
    (hdet : (Matrix.of fun i j => φ i (α j)).det ≠ 0) (G : V → Ω)
    (hG : G ∈ Submodule.span Ω (Set.range φ)) (a : V) :
    G a = ∑ j, ((Matrix.of fun i j => φ i (α j))⁻¹ *ᵥ fun i => φ i a) j * G (α j) := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hG
  set M : Matrix (Fin d) (Fin d) Ω := Matrix.of fun i j => φ i (α j) with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  have hGα : (fun j => (∑ i, g i • φ i) (α j)) = g ᵥ* M := by
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, hM]
  have hGa : (∑ i, g i • φ i) a = g ⬝ᵥ (fun i => φ i a) := by
    simp [dotProduct, Finset.sum_apply]
  have key : ∑ j, (M⁻¹ *ᵥ fun i => φ i a) j * (∑ i, g i • φ i) (α j) =
      (fun j => (∑ i, g i • φ i) (α j)) ⬝ᵥ (M⁻¹ *ᵥ fun i => φ i a) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [key, hGα, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hu,
    Matrix.vecMul_one, hGa]

theorem coeff_mem (L : IntermediateField K Ω) {d : ℕ} (φ : Fin d → V → Ω) (α : Fin d → V)
    (hdet : (Matrix.of fun i j => φ i (α j)).det ≠ 0) (hα : ∀ i j, φ i (α j) ∈ L) (a : V)
    (ha : ∀ i, φ i a ∈ L) (j : Fin d) :
    ((Matrix.of fun i j => φ i (α j))⁻¹ *ᵥ fun i => φ i a) j ∈ L := by
  let M' : Matrix (Fin d) (Fin d) L := Matrix.of fun i j => ⟨φ i (α j), hα i j⟩
  let w : Fin d → L := fun i => ⟨φ i a, ha i⟩
  have hmap : (Matrix.of fun i j => φ i (α j)) = M'.map (algebraMap L Ω) := by
    ext i j; rfl
  have hdet' : M'.det ≠ 0 := by
    intro h0
    apply hdet
    rw [hmap]
    have e := RingHom.map_det (algebraMap L Ω) M'
    rw [h0, map_zero] at e
    exact e.symm
  have hinv : (Matrix.of fun i j => φ i (α j))⁻¹ = M'⁻¹.map (algebraMap L Ω) := by
    rw [hmap]
    refine Matrix.inv_eq_left_inv ?_
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M' (isUnit_iff_ne_zero.2 hdet'), Matrix.map_one]
    · exact map_zero _
    · exact map_one _
  have hv : (fun i => φ i a) = fun i => algebraMap L Ω (w i) := rfl
  rw [hinv, hv]
  have : (M'⁻¹.map (algebraMap L Ω) *ᵥ fun i => algebraMap L Ω (w i)) =
      fun i => algebraMap L Ω ((M'⁻¹ *ᵥ w) i) := by
    funext i
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [this]
  exact ((M'⁻¹ *ᵥ w) j).2

end PadicSections.G.InterpolationCoefficients
