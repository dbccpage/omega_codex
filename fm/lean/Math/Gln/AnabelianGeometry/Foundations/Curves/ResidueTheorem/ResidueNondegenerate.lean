import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem residue_smul_add (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (V : C.CurvePlace₂) (a : Ω) (x y : C.F) : Δ.rs V (a • x + y) = a * Δ.rs V x + Δ.rs V y := by
  have ht := isUnif_chosen_uniformizer hC.1 V
  have h2 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) ht).2.1
  unfold CoordinateDerivation₂.rs
  rw [add_div, Algebra.smul_def, mul_div_assoc, ← Algebra.smul_def]
  exact h2 1 a _ _

theorem laurentCoeff_one_uniformizer_inv (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (V : C.CurvePlace₂) (t : C.F) (ht : B.IsUnif V t) : C.cf V t 1 t⁻¹ = 1 := by
  have h1 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).1 t⁻¹
  let a0 : ℤ → Ω := fun i => if i = 1 then 1 else 0
  have hE : C.IsExp V t t⁻¹ a0 := by
    refine ⟨1, fun i hi => ?_, fun N => ?_⟩
    · simp only [a0]; rw [if_neg (by omega)]
    · have hs : ∑ i ∈ Finset.Icc (-(N : ℤ)) 1, algebraMap Ω C.F (a0 i) * t ^ (-i) = t⁻¹ := by
        rw [Finset.sum_eq_single (1 : ℤ)]
        · simp [a0]
        · intro b _ hb; simp [a0, hb]
        · intro h; exact absurd (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩) h
      rw [hs, sub_self, map_zero]
      exact zero_le'
  have hx : ∃ a, C.IsExp V t t⁻¹ a := ⟨a0, hE⟩
  unfold Cv.cf
  rw [dif_pos hx]
  have := h1.unique (Classical.choose_spec hx) hE
  rw [this]
  simp [a0]

theorem key_exists_residue_mul_ne_zero (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (V : C.CurvePlace₂) (a : C.F) (ha : a ≠ 0) : ∃ x : C.F, Δ.rs V (x * a) ≠ 0 := by
  have ht := isUnif_chosen_uniformizer hC.1 V
  have ht0 := uniformizer_ne_zero₄ ht
  have hd := derivation_uniformizer_ne_zero₂ Δ ht
  refine ⟨Δ.dr (un C V) / (a * un C V), ?_⟩
  unfold CoordinateDerivation₂.rs
  have : Δ.dr (un C V) / (a * un C V) * a / Δ.dr (un C V) = (un C V)⁻¹ := by
    field_simp
  rw [this, laurentCoeff_one_uniformizer_inv hp hU hC V _ ht]
  exact one_ne_zero

end

end PadicSections.G.Mv
