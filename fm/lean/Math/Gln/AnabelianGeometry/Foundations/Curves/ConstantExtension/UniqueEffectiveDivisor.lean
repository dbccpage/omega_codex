import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochVanishing

noncomputable section

namespace PadicSections
namespace G

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
  (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D)
include hu hdiv

theorem exists_least_riemannRochSpace_ne_bot {g : ℤ} (hg : IsGenus K F g) (D : HDiv K F) (P : HPlace K F) (hP : P.deg = 1) :
    ∃ m : ℤ, LSp (D + Finsupp.single P m) ≠ ⊥ ∧ LSp (D + Finsupp.single P (m - 1)) = ⊥ := by
  classical
  obtain ⟨n0, hn0⟩ := exists_riemannRochSpace_add_single_eq_bot hu hdiv hg D P
  have hpos : LSp (D + Finsupp.single P (g - D.deg)) ≠ ⊥ := by
    intro h
    have h1 := (hg.1 (D + Finsupp.single P (g - D.deg))).2
    rw [deg_add_single_of_deg_eq_one D P _ hP, h, finrank_bot] at h1
    omega
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, LSp (D + Finsupp.single P z) ≠ ⊥ → b ≤ z := by
    refine ⟨n0 + 1, fun z hz => ?_⟩
    by_contra hlt
    exact hz (eq_bot_iff.2 ((riemannRochSpace_add_single_mono D P (by omega : z ≤ n0)).trans hn0.le))
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨_, hpos⟩
  refine ⟨m, hm, ?_⟩
  by_contra h
  have := hmin _ h
  omega

theorem valuation_eq_zpow_of_riemannRochSpace_eq_bot {D : HDiv K F} {P : HPlace K F} {m : ℤ} {t : F} (ht : IsUnif P t)
    (h0 : LSp (D + Finsupp.single P (m - 1)) = ⊥) {f : F} (hf : f ∈ LSp (D + Finsupp.single P m))
    (hf0 : f ≠ 0) : P.1.valuation f = P.1.valuation t ^ (-(D P + m)) := by
  have hle := mem_riemannRochSpace_iff_inL₆.1 hf P t ht
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have h1 := inL_add_single_sub_one_of_valuation_lt ht (mem_riemannRochSpace_iff_inL₆.1 hf) hlt
    have h2 : f ∈ LSp (D + Finsupp.single P (m - 1)) := mem_riemannRochSpace_iff_inL₆.2 h1
    rw [h0] at h2
    exact hf0 ((Submodule.mem_bot K).1 h2)
  · exact heq


theorem exists_eq_smul_of_riemannRochSpace_eq_bot {D : HDiv K F} {P : HPlace K F} (hP : P.deg = 1) {m : ℤ}
    (h0 : LSp (D + Finsupp.single P (m - 1)) = ⊥) {f1 f2 : F}
    (h1 : f1 ∈ LSp (D + Finsupp.single P m)) (h10 : f1 ≠ 0)
    (h2 : f2 ∈ LSp (D + Finsupp.single P m)) : ∃ c : K, f2 = c • f1 := by
  classical
  obtain ⟨t, ht⟩ := hu P
  by_cases h20 : f2 = 0
  · exact ⟨0, by simp [h20]⟩
  have e1 := valuation_eq_zpow_of_riemannRochSpace_eq_bot hu hdiv ht h0 h1 h10
  have e2 := valuation_eq_zpow_of_riemannRochSpace_eq_bot hu hdiv ht h0 h2 h20
  have hv1 : P.1.valuation f1 ≠ 0 := (P.1.valuation.ne_zero_iff).2 h10
  set u := f2 * f1⁻¹ with hud
  have hu1 : P.1.valuation u ≤ 1 := by
    rw [hud, map_mul, map_inv₀, e2, ← e1, mul_inv_cancel₀ hv1]
  have huP : u ∈ P.1 := (P.1.valuation_le_one_iff u).1 hu1
  let q1 : P.ring ⧸ (P.max).comap P.ring.subtype := Submodule.Quotient.mk ⟨1, P.1.one_mem⟩
  have hq1 : q1 ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    have : P.1.valuation 1 < 1 := h
    simp at this
  have hfr : Module.finrank K (P.ring ⧸ (P.max).comap P.ring.subtype) = 1 := hP
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' q1 hq1).1 hfr (Submodule.Quotient.mk ⟨u, huP⟩)
  have hc' : P.1.valuation (u - c • (1 : F)) < 1 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
    have h3 : P.1.valuation (c • (1 : F) - u) < 1 := hc
    rwa [Valuation.map_sub_swap] at h3
  have hg : f2 - c • f1 = (u - c • (1 : F)) * f1 := by
    rw [sub_mul, smul_mul_assoc, one_mul, hud, mul_assoc, inv_mul_cancel₀ h10, mul_one]
  have hgm : f2 - c • f1 ∈ LSp (D + Finsupp.single P m) :=
    Submodule.sub_mem _ h2 (Submodule.smul_mem _ c h1)
  have hlt : P.1.valuation (f2 - c • f1) < P.1.valuation t ^ (-(D P + m)) := by
    rw [hg, map_mul, ← e1]
    calc _ < 1 * P.1.valuation f1 := mul_lt_mul_of_pos_right hc' (zero_lt_iff.2 hv1)
      _ = _ := one_mul _
  have hdrop := inL_add_single_sub_one_of_valuation_lt ht (mem_riemannRochSpace_iff_inL₆.1 hgm) hlt
  have hmem : f2 - c • f1 ∈ LSp (D + Finsupp.single P (m - 1)) := mem_riemannRochSpace_iff_inL₆.2 hdrop
  rw [h0, Submodule.mem_bot] at hmem
  exact ⟨c, sub_eq_zero.1 hmem⟩

theorem exists_unique_effective_in_class {g : ℤ} (hg : IsGenus K F g) (D : HDiv K F) (P : HPlace K F) (hP : P.deg = 1) :
    ∃ (m : ℤ) (E : HDiv K F), (∀ V, 0 ≤ E V) ∧ E - (D + Finsupp.single P m) ∈ Prin K F ∧
      ∀ E' : HDiv K F, (∀ V, 0 ≤ E' V) → E' - E ∈ Prin K F → E' = E := by
  obtain ⟨m, hm, hm1⟩ := exists_least_riemannRochSpace_ne_bot hu hdiv hg D P hP
  obtain ⟨f1, h1, h10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨Df, hDf⟩ := hdiv f1 h10
  have hge : ∀ V, -((D + Finsupp.single P m) V) ≤ Df V := fun V => by
    obtain ⟨t, ht⟩ := hu V
    exact ge_of_inL hDf (mem_riemannRochSpace_iff_inL₆.1 h1) V ht
  refine ⟨m, D + Finsupp.single P m + Df, fun V => ?_, ?_, ?_⟩
  · have := hge V
    rw [Finsupp.add_apply]
    omega
  · rw [add_sub_cancel_left]
    exact ⟨f1, h10, hDf⟩
  · rintro E' hE' ⟨h, hh0, hhD⟩
    have hf2D : IsDivOf K F (h * f1) (E' - (D + Finsupp.single P m + Df) + Df) := by
      intro V t ht
      rw [map_mul, hhD V t ht, hDf V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]
    have hf2 : h * f1 ∈ LSp (D + Finsupp.single P m) := by
      apply mem_riemannRochSpace_iff_inL₆.2
      apply inL_of_ge hf2D
      intro V
      have := hE' V
      simp only [Finsupp.add_apply, Finsupp.sub_apply]
      omega
    obtain ⟨c, hc⟩ := exists_eq_smul_of_riemannRochSpace_eq_bot hu hdiv hP hm1 h1 h10 hf2
    have hhc : h = algebraMap K F c := by
      rw [Algebra.smul_def] at hc
      exact mul_right_cancel₀ h10 hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hhc
      exact hh0 hhc
    ext V
    obtain ⟨t, ht⟩ := hu V
    have hv : V.1.valuation h = 1 := by
      rw [hhc]
      have a1 := valuation_const_le_one₂ V c
      have a2 := valuation_const_le_one₂ V c⁻¹
      have a3 : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
      refine le_antisymm a1 ?_
      have a4 := mul_le_mul_right a2 (V.1.valuation (algebraMap K F c))
      rw [a3, mul_one] at a4
      exact a4
    have h5 := hhD V t ht
    rw [hv] at h5
    have h6 : V.1.valuation t ^ ((E' - (D + Finsupp.single P m + Df)) V) =
        V.1.valuation t ^ (0 : ℤ) := by
      rw [← h5, zpow_zero]
    have h7 := (zpow_right_strictAnti₀ (valuation_pos_of_isUnif₂ V ht) ht.1).injective h6
    rw [Finsupp.sub_apply] at h7
    omega

end G
end PadicSections
