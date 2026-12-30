import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.SimplePoleConstant

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem canonicalSystem_basePointFree (hRs : ResidueStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hN : IsNonHyperellipticGenusGeThree C) (V : C.CurvePlace₂) :
    ∃ h ∈ B.LSp Δ.K₀, V.1.valuation h = V.1.valuation (un C V) ^ (-Δ.K₀ V) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hex : ∃ τ : C.F, B.IsUnif V τ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have ht : B.IsUnif V (un C V) := by
    unfold un; rw [dif_pos hex]; exact Classical.choose_spec hex
  set t := un C V with htd
  have g0 := valuation_unif_pos ht
  have g1 := ht.1
  have hγ : V.1.valuation t ≠ 0 := g0.ne'
  have hdisc := exists_valuation_eq_unif_zpow₂ hF ht
  by_contra hne
  push Not at hne
  have hvan : ∀ h ∈ B.LSp Δ.K₀, h ≠ 0 → ∃ m : ℤ, V.1.valuation h = V.1.valuation t ^ m ∧
      -Δ.K₀ V + 1 ≤ m := by
    intro h hh h0
    obtain ⟨m, hm⟩ := hdisc h h0
    refine ⟨m, hm, ?_⟩
    have h1 := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hh V t ht
    rw [hm, zpow_le_zpow_iff_right_of_lt_one₀ g0 g1] at h1
    have h2 := hne h hh
    rw [hm] at h2
    have h3 : m ≠ -Δ.K₀ V := fun e => h2 (by rw [e])
    omega
  have hR := hRs p K k Ω hp hU C hC Δ
  have hrs0 : ∀ W : C.CurvePlace₂, Δ.rs W 0 = 0 := by
    intro W
    unfold CoordinateDerivation₂.rs
    rw [zero_div]
    have := (hc W (un C W) (by
      unfold un; rw [dif_pos ((PadicSections.V.CBaseT_base Ω C.F hF).2.1 W)]
      exact Classical.choose_spec ((PadicSections.V.CBaseT_base Ω C.F hF).2.1 W))).2.1 1 1 0 0
    simp only [one_smul, add_zero, one_mul] at this
    linear_combination -this
  let ξ : C.CurvePlace₂ →₀ C.F := Finsupp.single V t⁻¹
  have hpr : ∀ h ∈ Δ.FormsWithBoundedPoles (-0), Δ.pr ξ h = 0 := by
    intro h hh
    have hh' : h ∈ B.LSp Δ.K₀ := by simpa [CoordinateDerivation₂.FormsWithBoundedPoles] using hh
    unfold CoordinateDerivation₂.pr
    rw [Finsupp.sum_single_index (by rw [zero_mul]; exact hrs0 V)]
    unfold CoordinateDerivation₂.rs
    rw [← htd]
    refine ((hc V t ht).2.2.1 (t⁻¹ * h / Δ.dr t) 0).1 ?_ 1 (by norm_num)
    by_cases h0 : h = 0
    · rw [h0, mul_zero, zero_div, map_zero]; exact zero_le
    obtain ⟨m, hm, hm1⟩ := hvan h hh' h0
    rw [map_div₀, map_mul, map_inv₀, hm, Δ.hK V t ht, ← zpow_neg_one, ← zpow_add₀ hγ,
      ← zpow_sub₀ hγ, zpow_le_zpow_iff_right_of_lt_one₀ g0 g1]
    omega
  obtain ⟨f, hf⟩ := ((hR.2.2.2 0).1 ξ).2 hpr
  have hξV : ξ V = t⁻¹ := Finsupp.single_eq_same
  have hinv : 1 < V.1.valuation t⁻¹ := by
    rw [map_inv₀, ← zpow_neg_one, ← zpow_zero (V.1.valuation t),
      zpow_lt_zpow_iff_right_of_lt_one₀ g0 g1]
    norm_num
  have hfV := hf V t ht
  rw [hξV] at hfV
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hfV
  have hfL : f ∈ B.LSp (Finsupp.single V (1 : ℤ)) := by
    refine Submodule.subset_span (fun W τ hτ => ?_)
    by_cases hW : W = V
    · subst hW
      have hve := PadicSections.G.DerivationRegularUniformizer.unif_val_eq W ht hτ
      rw [Finsupp.single_eq_same, ← hve, zpow_neg_one, ← map_inv₀]
      have e : f = t⁻¹ - (t⁻¹ - f) := by ring
      rw [e]
      refine (Valuation.map_sub _ _ _).trans (max_le le_rfl (hfV.trans hinv.le))
    · have hW' := hf W τ hτ
      have hξW : ξ W = 0 := by simp [ξ, Finsupp.single_apply, Ne.symm hW]
      rw [hξW, zero_sub, Valuation.map_neg] at hW'
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero] at hW'
      rw [Finsupp.single_apply, if_neg (Ne.symm hW), neg_zero]
      exact hW'
  obtain ⟨c, hcf⟩ := const_of_simple_pole hF hC.2.1 hN V f hfL
  have hf1 : V.1.valuation f ≤ 1 := by
    rw [hcf]; exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have e : t⁻¹ = (t⁻¹ - f) + f := by ring
  have := (Valuation.map_add V.1.valuation (t⁻¹ - f) f).trans (max_le hfV hf1)
  rw [← e] at this
  exact absurd this (not_le.2 hinv)

end PadicSections.G.Mv
