import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree

noncomputable section

open Classical

namespace PadicSections.G.EffectiveDivisorRigidity

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂ PadicSections.G.ThetaVarieties.DivisorDegreeRank

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem one_mem_riemannRochSpace_of_effective {D : B.HDiv Ω F} (hD : 0 ≤ D) : B.InL D (1 : F) := by
  intro V t ht
  rw [map_one]
  have h0 : 0 < V.1.valuation t := valuation_pos_of_isUnif₈ ht
  have h1 : V.1.valuation t ^ (0 : ℤ) ≤ V.1.valuation t ^ (-(D V)) :=
    (valuation_zpow_le_zpow_iff_of_isUnif₃ ht).2 (by have := hD V; simp at this ⊢; omega)
  simpa using h1

theorem div_const {c : Ω} (hc : c ≠ 0) {D : B.HDiv Ω F} (hD : B.IsDivOf Ω F (algebraMap Ω F c) D)
    (hbase : ∀ V : B.HPlace Ω F, ∃ t, B.IsUnif V t) : D = 0 := by
  ext V
  obtain ⟨t, ht⟩ := hbase V
  have h := hD V t ht
  have hu : V.1.valuation (algebraMap Ω F c) = 1 := by
    have h1 : algebraMap Ω F c ∈ V.1 := V.2.1 c
    have h2 : algebraMap Ω F c⁻¹ ∈ V.1 := V.2.1 c⁻¹
    have h3 : algebraMap Ω F c * algebraMap Ω F c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    have a1 := (V.1.valuation_le_one_iff _).2 h1
    have a2 := (V.1.valuation_le_one_iff _).2 h2
    have a3 : V.1.valuation (algebraMap Ω F c) * V.1.valuation (algebraMap Ω F c⁻¹) = 1 := by
      rw [← map_mul, h3, map_one]
    by_contra hne
    have hlt : V.1.valuation (algebraMap Ω F c) < 1 := lt_of_le_of_ne a1 hne
    have h4 : V.1.valuation (algebraMap Ω F c) * V.1.valuation (algebraMap Ω F c⁻¹) ≤
        V.1.valuation (algebraMap Ω F c) * 1 := mul_le_mul_right a2 _
    have : V.1.valuation (algebraMap Ω F c) * V.1.valuation (algebraMap Ω F c⁻¹) < 1 := by
      rw [mul_one] at h4; exact lt_of_le_of_lt h4 hlt
    rw [a3] at this; exact lt_irrefl _ this
  rw [hu] at h
  have e1 : V.1.valuation t ^ (0 : ℤ) ≤ V.1.valuation t ^ (D V) := by rw [← h]; simp
  have e2 : V.1.valuation t ^ (D V) ≤ V.1.valuation t ^ (0 : ℤ) := by rw [← h]; simp
  have := (valuation_zpow_le_zpow_iff_of_isUnif₃ ht).1 e1
  have := (valuation_zpow_le_zpow_iff_of_isUnif₃ ht).1 e2
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem rigid (hbase : ∀ V : B.HPlace Ω F, ∃ t, B.IsUnif V t) {D D' : B.HDiv Ω F} (hD : 0 ≤ D)
    (hD' : 0 ≤ D') (hl : Module.finrank Ω (B.LSp D) = 1) (hP : D' - D ∈ B.Prin Ω F) : D' = D := by
  obtain ⟨f, hf0, hf⟩ := hP
  have hfL : f ∈ B.LSp D := by
    apply mem_riemannRochSpace_iff_inL₅.2
    have := (inL_mul_iff_inL_add_of_isDivOf hf (1 : F) (D := D)).2 (by
      rw [add_sub_cancel]; exact one_mem_riemannRochSpace_of_effective hD')
    simpa using this
  have h1L : (1 : F) ∈ B.LSp D := mem_riemannRochSpace_iff_inL₅.2 (one_mem_riemannRochSpace_of_effective hD)
  have h1ne : (⟨1, h1L⟩ : B.LSp D) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1L⟩ : B.LSp D) h1ne).1 hl ⟨f, hfL⟩
  have hcf : algebraMap Ω F c = f := by
    have := congrArg Subtype.val hc
    simpa [Algebra.smul_def] using this
  have hc0 : c ≠ 0 := by
    rintro rfl; apply hf0; rw [← hcf, map_zero]
  rw [← hcf] at hf
  have := div_const hc0 hf hbase
  exact sub_eq_zero.1 this

end PadicSections.G.EffectiveDivisorRigidity
