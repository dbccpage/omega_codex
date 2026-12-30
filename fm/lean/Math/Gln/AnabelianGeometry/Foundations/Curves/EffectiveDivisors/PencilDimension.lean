import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.SpecialDivisorStatements
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem RiemannRochConstantValue.mem_riemannRochSpace_of_isDivOf₃ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {f : F}
    {E D : B.HDiv Ω F} (hf : B.IsDivOf Ω F f E) (h : 0 ≤ E + D) : f ∈ B.LSp D := by
  apply Submodule.subset_span
  intro V t ht
  rw [hf V t ht]
  have hpos : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  have hEV := Finsupp.le_def.1 h V
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at hEV
  exact zpow_le_zpow_right_of_le_one₀ hpos ht.1.le (by omega)

theorem RiemannRochConstantValue.val_const {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : B.HPlace Ω F)
    {c : Ω} (hc : c ≠ 0) : V.1.valuation (algebraMap Ω F c) = 1 := by
  have a1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have a2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have hne : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  have hpos : 0 < V.1.valuation (algebraMap Ω F c) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne)
  rw [map_inv₀, map_inv₀, inv_le_one₀ hpos] at a2
  exact le_antisymm a1 a2

theorem RiemannRochConstantValue.two_le {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {D₁ D₂ : C.Dv} (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂) (hne : D₁ ≠ D₂)
    (hP : D₂ - D₁ ∈ B.Prin Ω C.F) : 2 ≤ C.ℓ D₁ := by
  obtain ⟨f, hf0, hf⟩ := hP
  have h1 : (1 : C.F) ∈ B.LSp D₁ :=
    RiemannRochConstantValue.mem_riemannRochSpace_of_isDivOf₃ (E := 0) (fun V t _ => by simp) (by simpa using h₁)
  have hfL : f ∈ B.LSp D₁ := RiemannRochConstantValue.mem_riemannRochSpace_of_isDivOf₃ hf (by simpa using h₂)
  have : FiniteDimensional Ω (B.LSp D₁) := (hC.2.1.1 D₁).1
  have hli : LinearIndependent Ω ![(⟨1, h1⟩ : B.LSp D₁), ⟨f, hfL⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hF : s • (1 : C.F) + t • f = 0 := by
      have := congrArg Subtype.val hst
      simpa using this
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hF
      refine ⟨?_, rfl⟩
      rw [Algebra.smul_def, mul_one] at hF
      exact (map_eq_zero_iff _ (algebraMap Ω C.F).injective).1 hF
    · exfalso
      apply hne
      have hfc : f = algebraMap Ω C.F (-(s / t)) := by
        have e : t • f = -(s • (1 : C.F)) := eq_neg_of_add_eq_zero_right hF
        have e2 : f = t⁻¹ • (-(s • (1 : C.F))) := by
          rw [← e, smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [e2, smul_neg, smul_smul, Algebra.smul_def, mul_one, ← map_neg, div_eq_inv_mul]
      have hc0 : -(s / t) ≠ 0 := by
        intro h0; rw [h0, map_zero] at hfc; exact hf0 hfc
      have hz : D₂ - D₁ = 0 := by
        ext V
        obtain ⟨u, -, -, hu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
        have hv := hf V _ hu
        rw [hfc, RiemannRochConstantValue.val_const V hc0] at hv
        have hpos : 0 < V.1.valuation (u - algebraMap Ω C.F (C.vl V u)) :=
          zero_lt_iff.2 (B.Voc_unif_ne_zero V hu)
        have hinj := zpow_right_injective₀ hpos (ne_of_lt hu.1)
        have : (D₂ - D₁) V = 0 := hinj (by simpa using hv.symm)
        simpa using this
      exact (sub_eq_zero.1 hz).symm
  have := hli.fintype_card_le_finrank
  simpa [Cv.ℓ] using this

end PadicSections.G.Mv
