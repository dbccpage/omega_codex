import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.Fibre

noncomputable section

open Classical

namespace PadicSections.G.PlaceValuationUnits

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)

include hp hU hC

theorem laurentCoeff_eq_zero_of_regular {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) {f : C.F} (hf : f ∈ V.1) {j : ℤ}
    (hj : 0 < j) : C.cf V τ j f = 0 := by
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V τ hτ
  exact (hcf.2.2.1 f 0).1 (by rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff f).2 hf) j hj

theorem laurentCoeff_add₄ {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) (j : ℤ) (f g : C.F) :
    C.cf V τ j (f + g) = C.cf V τ j f + C.cf V τ j g := by
  have h := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V τ hτ).2.1 j 1 f g
  rwa [one_smul, one_mul] at h

theorem laurentCoeff_zero₃ {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) (j : ℤ) : C.cf V τ j 0 = 0 := by
  have h := laurentCoeff_add₄ p K k Ω hp hU C hC hτ j 0 0
  rw [add_zero] at h
  linear_combination -h

theorem laurentCoeff_smul₃ {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) (j : ℤ) (b : Ω) (f : C.F) :
    C.cf V τ j (b • f) = b * C.cf V τ j f := by
  have h := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V τ hτ).2.1 j b f 0
  rwa [add_zero, laurentCoeff_zero₃ p K k Ω hp hU C hC hτ, add_zero] at h

theorem laurentCoeff_isUnif_zpow_neg {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) (M j : ℤ) :
    C.cf V τ j (τ ^ (-M)) = if j = M then 1 else 0 := by
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V τ hτ
  have hexp : C.IsExp V τ (τ ^ (-M)) (fun i => if i = M then 1 else 0) := by
    refine ⟨M, fun i hi => if_neg (by omega), fun N => ?_⟩
    by_cases hN : -(N : ℤ) ≤ M
    · have : ∑ i ∈ Finset.Icc (-(N : ℤ)) M,
          algebraMap Ω C.F (if i = M then 1 else 0) * τ ^ (-i) = τ ^ (-M) := by
        rw [Finset.sum_eq_single M]
        · simp
        · intro i _ hi; simp [hi]
        · intro hM; exfalso; apply hM; simp [hN]
      rw [this, sub_self, map_zero]
      exact zero_le
    · have : ∑ i ∈ Finset.Icc (-(N : ℤ)) M,
          algebraMap Ω C.F (if i = M then 1 else 0) * τ ^ (-i) = 0 := by
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [this, sub_zero, map_zpow₀]
      have h0 : 0 < V.1.valuation τ := zero_lt_iff.2 (B.Voc_unif_ne_zero V hτ)
      exact zpow_le_zpow_right_of_le_one₀ h0 hτ.1.le (by omega)
  have hex : ∃ a, C.IsExp V τ (τ ^ (-M)) a := ⟨_, hexp⟩
  unfold Cv.cf
  rw [dif_pos hex]
  exact congrFun ((hcf.1 _).unique (Classical.choose_spec hex) hexp) j

theorem laurentCoeff_one_inv_pow {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) (M : ℕ) :
    C.cf V τ 1 (τ ^ M)⁻¹ = if M = 1 then 1 else 0 := by
  have h := laurentCoeff_isUnif_zpow_neg p K k Ω hp hU C hC hτ (M : ℤ) 1
  rw [zpow_neg, zpow_natCast] at h
  rw [h]
  by_cases hM : M = 1
  · subst hM; simp
  · rw [if_neg (by omega), if_neg hM]

theorem const_val (V : C.CurvePlace₂) {b : Ω} (hb : b ≠ 0) : V.1.valuation (algebraMap Ω C.F b) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 b)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 b⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h3 : V.1.valuation (algebraMap Ω C.F b) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)

theorem val_unit (V : C.CurvePlace₂) {t : C.F} (ht : t ∈ V.1) {b : Ω} (hb : C.vl V t ≠ b) :
    V.1.valuation (t - algebraMap Ω C.F b) = 1 := by
  have h1 := PadicSections.G.PlaceValueFibre.valuation_sub_value_lt_one₃ p K k Ω hp hU C hC V t ht
  have h2 := const_val p K k Ω hp hU C hC V (sub_ne_zero.2 hb)
  have e : t - algebraMap Ω C.F b = (t - algebraMap Ω C.F (C.vl V t)) +
      algebraMap Ω C.F (C.vl V t - b) := by rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (h2 ▸ h1), h2]

end PadicSections.G.PlaceValuationUnits
