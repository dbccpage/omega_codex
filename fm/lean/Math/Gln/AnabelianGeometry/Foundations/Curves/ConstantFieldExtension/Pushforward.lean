import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Places

noncomputable section

open Classical

namespace PadicSections.G.DivisorPushforwardClause

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ValuationComapComparison₂

variable {K0 Ω : Type} [Field K0] [Field Ω] [Algebra K0 Ω] {L0 : IntermediateField K0 Ω}
  {k : Type} [Field k] [Algebra k Ω]

theorem ph_mapDomain (hU : CurveMapOnPlacesParts.PlaceBelowExists) {C C₁ : Cv K0 Ω} {g g₁ : ℕ} {Fk Fk₁ : Type} [Field Fk]
    [Field Fk₁] [Algebra k Fk] [Algebra k Fk₁] (hC : IsFunField Ω C.F) (hC₁ : IsFunField Ω C₁.F)
    (hFk : IsFunField k Fk) (hFk₁ : IsFunField k Fk₁)
    {j : Fk →+* C.F} {e : HPlace k Fk → C.CurvePlace₂} {j₁ : Fk₁ →+* C₁.F} {e₁ : HPlace k Fk₁ → C₁.CurvePlace₂}
    (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C L0 g j e) (hL₁ : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ L0 g₁ j₁ e₁) (a : Fk →ₐ[k] Fk₁) (J : C.F →ₐ[Ω] C₁.F)
    (hJ : ∀ x, J (j x) = j₁ (a x)) (D₁ : HDiv k Fk₁) (D : HDiv k Fk) (hP : ZarhinThetaJacobians.IsDivisorPushforward a D₁ D) :
    ZarhinThetaJacobians.IsDivisorPushforward J (Finsupp.mapDomain e₁ D₁) (Finsupp.mapDomain e D) := by
  intro V
  have hfw : ∀ w : HPlace k Fk₁, (e₁ w).1.comap j₁ = w.1 := fun w => (hL₁.2.2.2.1 w (e₁ w)).1 rfl
  have hcomp : ∀ w : HPlace k Fk₁,
      ((e₁ w).1.comap (J : C.F →+* C₁.F)).comap j = w.1.comap (a : Fk →+* Fk₁) := by
    intro w
    rw [← hfw w]
    ext x
    simp only [ValuationSubring.mem_comap]
    show J (j x) ∈ _ ↔ j₁ (a x) ∈ _
    rw [hJ]
  have hto : ∀ w : HPlace k Fk₁, (e₁ w).1.comap (J : C.F →+* C₁.F) = V.1 →
      ∃ v, V = e v ∧ w.1.comap (a : Fk →+* Fk₁) = v.1 := by
    intro w h
    obtain ⟨v, hv⟩ := hU k Fk Fk₁ hFk hFk₁ a w
    refine ⟨v, (hL.2.2.2.1 v V).2 ?_, hv.symm⟩
    rw [← h, hcomp w, hv]
  have hfrom : ∀ (w : HPlace k Fk₁) (v : HPlace k Fk), w.1.comap (a : Fk →+* Fk₁) = v.1 →
      (e₁ w).1.comap (J : C.F →+* C₁.F) = (e v).1 := by
    intro w v h
    obtain ⟨V', hV'⟩ := hU Ω C.F C₁.F hC hC₁ J (e₁ w)
    have : V' = e v := (hL.2.2.2.1 v V').2 (by rw [hV', hcomp w, h])
    rw [← hV', this]
  rw [Finsupp.sum_mapDomain_index (fun _ => by split_ifs <;> rfl) (fun _ _ _ => by split_ifs <;> simp)]
  by_cases hVr : V ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hVr
    rw [Finsupp.mapDomain_apply_of_injective (injective_of_lk hL), hP v]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun w _ => if_congr ⟨fun h => hfrom w v h, fun h => ?_⟩ rfl rfl)
    obtain ⟨v', hv', hw⟩ := hto w h
    rw [injective_of_lk hL hv']
    exact hw
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hVr]
    unfold Finsupp.sum
    symm
    exact Finset.sum_eq_zero (fun w _ => if_neg (fun h => hVr (by
      obtain ⟨v, hv, -⟩ := hto w h
      exact ⟨v, hv.symm⟩)))

end PadicSections.G.DivisorPushforwardClause
