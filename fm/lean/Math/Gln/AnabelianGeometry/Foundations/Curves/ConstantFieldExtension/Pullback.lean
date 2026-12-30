import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Places

noncomputable section

open Classical

namespace PadicSections.G.DivisorPullbackClause

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ValuationComapComparison₂

variable {K0 Ω : Type} [Field K0] [Field Ω] [Algebra K0 Ω] {L0 : IntermediateField K0 Ω}
  {k : Type} [Field k] [Algebra k Ω]

theorem pu_mapDomain (hU : CurveMapOnPlacesParts.PlaceBelowExists) {C C₁ : Cv K0 Ω} {g g₁ : ℕ} {Fk Fk₁ : Type} [Field Fk]
    [Field Fk₁] [Algebra k Fk] [Algebra k Fk₁] (hFk : IsFunField k Fk) (hFk₁ : IsFunField k Fk₁)
    {j : Fk →+* C.F} {e : HPlace k Fk → C.CurvePlace₂} {j₁ : Fk₁ →+* C₁.F} {e₁ : HPlace k Fk₁ → C₁.CurvePlace₂}
    (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C L0 g j e) (hL₁ : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ L0 g₁ j₁ e₁) (a : Fk →ₐ[k] Fk₁) (J : C.F →ₐ[Ω] C₁.F)
    (hJ : ∀ x, J (j x) = j₁ (a x)) (D : HDiv k Fk) (D₁ : HDiv k Fk₁) (hP : ZarhinThetaJacobians.IsDivisorPullback₂ a D D₁) :
    ZarhinThetaJacobians.IsDivisorPullback₂ J (Finsupp.mapDomain e D) (Finsupp.mapDomain e₁ D₁) := by
  intro W V t u hWV ht hu
  have hcV : V.1.comap j = (W.1.comap j₁).comap (a : Fk →+* Fk₁) := by
    rw [← hWV]
    ext x
    simp only [ValuationSubring.mem_comap]
    show J (j x) ∈ W.1 ↔ j₁ (a x) ∈ W.1
    rw [hJ]
  by_cases hW : W.1.comap j₁ = ⊤
  · have hV : V.1.comap j = ⊤ := by
      rw [hcV, hW]; ext x; simp [ValuationSubring.mem_comap]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (not_mem_range_of_lk_of_comap_eq_top hL V hV),
      Finsupp.mapDomain_of_notMem_range _ _ (not_mem_range_of_lk_of_comap_eq_top hL₁ W hW), zpow_zero, zpow_zero]
  · obtain ⟨w, rfl, hw⟩ := exists_eq_of_lk_of_comap_ne_top hL₁ W hW
    obtain ⟨v, hv⟩ := hU k Fk Fk₁ hFk hFk₁ a w
    have hVe : V = e v := (hL.2.2.2.1 v V).2 (by rw [hcV, ← hw, hv])
    subst hVe
    rw [Finsupp.mapDomain_apply_of_injective (injective_of_lk hL), Finsupp.mapDomain_apply_of_injective (injective_of_lk hL₁)]
    obtain ⟨⟨t₀, ht₀, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds k Fk hFk v
    obtain ⟨⟨u₀, hu₀, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds k Fk₁ hFk₁ w
    have h1 := hP w v t₀ u₀ hv.symm ht₀ hu₀
    have h2 := zpow_comap j₁ w.1 (e₁ w).1 hw (a t₀) u₀ ((map_ne_zero a).2 (unif_ne v ht₀))
      (unif_ne w hu₀) _ _ h1
    have ht₁ : (e v).1.valuation t = (e v).1.valuation (j t₀) :=
      unif_val_eq _ ht (hL.2.2.2.2.2.1 v t₀ ht₀)
    have hu₁ : (e₁ w).1.valuation u = (e₁ w).1.valuation (j₁ u₀) :=
      unif_val_eq _ hu (hL₁.2.2.2.2.2.1 w u₀ hu₀)
    have ht₂ := (val_eq_comap (J : C.F →+* C₁.F) (e v).1 (e₁ w).1 hWV.symm t (j t₀) (unif_ne _ ht)
      (unif_ne _ (hL.2.2.2.2.2.1 v t₀ ht₀))).1 ht₁
    have ht₃ : (e₁ w).1.valuation (J t) = (e₁ w).1.valuation (j₁ (a t₀)) := by
      rw [← hJ]; exact ht₂
    rw [ht₃, hu₁]
    exact h2

end PadicSections.G.DivisorPullbackClause
