import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicDerivativePower

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuation_uniformizer_zpow_le_zpow_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {V : C.CurvePlace₂}
    {t : C.F} (ht : B.IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

def LaurentCoeffLinearMap (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (V : C.CurvePlace₂) (t : C.F)
    (ht : B.IsUnif V t) (j : ℤ) : C.F →ₗ[Ω] Ω where
  toFun f := C.cf V t j f
  map_add' x y := by
    have := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.1 j 1 x y
    rwa [one_smul, one_mul] at this
  map_smul' a x := by
    have h2 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.1 j
    have h0 : C.cf V t j 0 = 0 := by
      have := h2 1 0 0; rw [one_smul, add_zero, one_mul] at this; exact left_eq_add.1 this
    have := h2 a x 0
    rw [add_zero, h0, add_zero] at this
    rw [this, RingHom.id_apply, smul_eq_mul]

theorem laurentCoeff_uniformizer_zpow_neg₂ (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (V : C.CurvePlace₂)
    (t : C.F) (ht : B.IsUnif V t) (i j : ℤ) :
    C.cf V t i (t ^ (-j)) = if i = j then 1 else 0 := by
  have h1 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).1 (t ^ (-j))
  have hvt := B.Voc_unif_ne_zero V ht
  let a0 : ℤ → Ω := fun i => if i = j then 1 else 0
  have hE : C.IsExp V t (t ^ (-j)) a0 := by
    refine ⟨j, fun i hi => ?_, fun N => ?_⟩
    · simp only [a0]; rw [if_neg (by omega)]
    · by_cases hN : -(N : ℤ) ≤ j
      · have hs : ∑ i ∈ Finset.Icc (-(N : ℤ)) j, algebraMap Ω C.F (a0 i) * t ^ (-i) = t ^ (-j) := by
          rw [Finset.sum_eq_single j]
          · simp [a0]
          · intro b _ hb; simp [a0, hb]
          · intro h; exact absurd (Finset.mem_Icc.2 ⟨hN, le_refl _⟩) h
        rw [hs, sub_self, map_zero]
        exact zero_le
      · have hs : Finset.Icc (-(N : ℤ)) j = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hs, Finset.sum_empty, sub_zero, map_zpow₀, valuation_uniformizer_zpow_le_zpow_iff ht]
        omega
  have hx : ∃ a, C.IsExp V t (t ^ (-j)) a := ⟨a0, hE⟩
  unfold Cv.cf
  rw [dif_pos hx, h1.unique (Classical.choose_spec hx) hE]

end

end PadicSections.G.Mv
