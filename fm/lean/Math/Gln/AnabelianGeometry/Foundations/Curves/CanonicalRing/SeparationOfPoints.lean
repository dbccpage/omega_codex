import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem const_of_mem_LSp_degree_two [IsAlgClosed Ω] (hg : B.IsGenus Ω C.F (C.g : ℤ)) (hN : IsNonHyperellipticGenusGeThree C) (D : C.Dv)
    (hD : 0 ≤ D) (hdeg : B.HDiv.deg D = 2) (f : C.F) (hf : f ∈ B.LSp D) :
    ∃ c : Ω, f = algebraMap Ω C.F c := by
  haveI := (hg.1 D).1
  have h1 : C.ℓ D ≤ 1 := hN.2 D hdeg
  have h1mem : (1 : C.F) ∈ B.LSp D := one_mem_riemannRochSpace_of_nonneg D hD
  by_contra hc
  push Not at hc
  have hli : LinearIndependent Ω ![(1 : C.F), f] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      refine ⟨?_, rfl⟩
      by_contra hs
      exact one_ne_zero ((smul_eq_zero.1 hst).resolve_left hs)
    · exfalso
      apply hc (-(s / t))
      have e : f = t⁻¹ • (t • f) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [e, eq_neg_of_add_eq_zero_right hst, smul_neg, smul_smul, Algebra.algebraMap_eq_smul_one]
      rw [neg_smul, inv_mul_eq_div]
  have hsp : Submodule.span Ω (Set.range ![(1 : C.F), f]) ≤ B.LSp D := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1mem
    · exact hf
  have h2 := Submodule.finrank_mono hsp
  rw [finrank_span_eq_card hli] at h2
  simp only [Fintype.card_fin] at h2
  unfold Cv.ℓ at h1
  omega

theorem exists_mem_riemannRochSpace_canonical_exact_order (hRs : ResidueStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hN : IsNonHyperellipticGenusGeThree C) (W V : C.CurvePlace₂) :
    ∃ h ∈ B.LSp (Δ.K₀ - Finsupp.single W 1),
      h ∉ B.LSp (Δ.K₀ - Finsupp.single W 1 - Finsupp.single V 1) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  obtain ⟨-, -, -, -, -, hdg, -⟩ := PadicSections.V.CBaseT_base Ω C.F hF
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hunW : ∀ U : C.CurvePlace₂, B.IsUnif U (un C U) := fun U => by
    have hex : ∃ τ : C.F, B.IsUnif U τ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 U
    unfold un; rw [dif_pos hex]; exact Classical.choose_spec hex
  have ht := hunW V
  set t := un C V with htd
  have g0 := valuation_unif_pos ht
  have g1 := ht.1
  have hγ : V.1.valuation t ≠ 0 := g0.ne'
  have hdisc := exists_valuation_eq_unif_zpow₂ hF ht
  set E : C.Dv := Finsupp.single W 1 with hEd
  have hE0 : 0 ≤ E V := by simp only [hEd, Finsupp.single_apply]; split_ifs <;> omega
  have hE1 : E V ≤ 1 := by simp only [hEd, Finsupp.single_apply]; split_ifs <;> omega
  set kk : ℕ := (E V).toNat + 1 with hkk
  have hkE : (kk : ℤ) = E V + 1 := by rw [hkk]; push_cast; omega
  by_contra hall
  push Not at hall
  have hR := hRs p K k Ω hp hU C hC Δ
  have hrs0 : ∀ U : C.CurvePlace₂, Δ.rs U 0 = 0 := by
    intro U
    unfold CoordinateDerivation₂.rs
    rw [zero_div]
    have := (hc U (un C U) (hunW U)).2.1 1 1 0 0
    simp only [one_smul, add_zero, one_mul] at this
    linear_combination -this
  let ξ : C.CurvePlace₂ →₀ C.F := Finsupp.single V (t ^ kk)⁻¹
  have hpr : ∀ h ∈ Δ.FormsWithBoundedPoles (-E), Δ.pr ξ h = 0 := by
    intro h hh
    have hh' : h ∈ B.LSp (Δ.K₀ - E) := by simpa [CoordinateDerivation₂.FormsWithBoundedPoles, sub_eq_add_neg] using hh
    have hh2 := hall h hh'
    unfold CoordinateDerivation₂.pr
    rw [Finsupp.sum_single_index (by rw [zero_mul]; exact hrs0 V)]
    unfold CoordinateDerivation₂.rs
    rw [← htd]
    refine ((hc V t ht).2.2.1 ((t ^ kk)⁻¹ * h / Δ.dr t) 0).1 ?_ 1 (by norm_num)
    by_cases h0 : h = 0
    · rw [h0, mul_zero, zero_div, map_zero]; exact zero_le
    obtain ⟨m, hm⟩ := hdisc h h0
    have hv := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hh2 V t ht
    rw [hm, zpow_le_zpow_iff_right_of_lt_one₀ g0 g1] at hv
    simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at hv
    rw [map_div₀, map_mul, map_inv₀, map_pow, hm, Δ.hK V t ht, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hγ, ← zpow_sub₀ hγ, zpow_le_zpow_iff_right_of_lt_one₀ g0 g1]
    omega
  obtain ⟨f, hf⟩ := ((hR.2.2.2 E).1 ξ).2 hpr
  have hξV : ξ V = (t ^ kk)⁻¹ := Finsupp.single_eq_same
  have hvk : V.1.valuation (t ^ kk)⁻¹ = V.1.valuation t ^ (-(kk : ℤ)) := by
    rw [map_inv₀, map_pow, ← zpow_natCast, ← zpow_neg]
  have norms_le_uniformBound : V.1.valuation t ^ (-(E V)) < V.1.valuation (t ^ kk)⁻¹ := by
    rw [hvk, zpow_lt_zpow_iff_right_of_lt_one₀ g0 g1]; omega
  have hfV := hf V t ht
  rw [hξV] at hfV
  have hfL : f ∈ B.LSp (E + Finsupp.single V 1) := by
    refine Submodule.subset_span (fun U τ hτ => ?_)
    by_cases hU : U = V
    · rw [hU] at hτ ⊢
      have hve := PadicSections.G.DerivationRegularUniformizer.unif_val_eq V ht hτ
      rw [Finsupp.add_apply, Finsupp.single_eq_same, ← hve]
      have e : f = (t ^ kk)⁻¹ - ((t ^ kk)⁻¹ - f) := by ring
      rw [e]
      have h3 : V.1.valuation (t ^ kk)⁻¹ = V.1.valuation t ^ (-(E V + 1)) := by rw [hvk, hkE]
      refine (Valuation.map_sub _ _ _).trans (max_le (le_of_eq h3) (hfV.trans ?_))
      rw [← h3]; exact norms_le_uniformBound.le
    · have hU' := hf U τ hτ
      have hξU : ξ U = 0 := by simp [ξ, Finsupp.single_apply, Ne.symm hU]
      rw [hξU, zero_sub, Valuation.map_neg] at hU'
      have hsV : (Finsupp.single V (1 : ℤ)) U = 0 := by simp [Finsupp.single_apply, Ne.symm hU]
      rw [Finsupp.add_apply, hsV, add_zero]
      exact hU'
  have hD0 : 0 ≤ E + Finsupp.single V 1 := by
    intro U
    simp only [hEd, Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hdeg2 : B.HDiv.deg (E + Finsupp.single V 1) = 2 := by
    rw [PadicSections.G.RiemannRochInterpolation.deg_add, hEd, PadicSections.G.RiemannRochInterpolation.deg_single, PadicSections.G.RiemannRochInterpolation.deg_single, hdg, hdg]
    norm_num
  obtain ⟨c, hcf⟩ := const_of_mem_LSp_degree_two hC.2.1 hN _ hD0 hdeg2 f hfL
  have hf1 : V.1.valuation f ≤ 1 := by
    rw [hcf]; exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have hone : 1 ≤ V.1.valuation t ^ (-(E V)) := by
    rw [← zpow_zero (V.1.valuation t), zpow_le_zpow_iff_right_of_lt_one₀ g0 g1]; omega
  have e : (t ^ kk)⁻¹ = ((t ^ kk)⁻¹ - f) + f := by ring
  have := (Valuation.map_add V.1.valuation ((t ^ kk)⁻¹ - f) f).trans (max_le hfV (hf1.trans hone))
  rw [← e] at this
  exact absurd this (not_le.2 norms_le_uniformBound)

end PadicSections.G.Mv
