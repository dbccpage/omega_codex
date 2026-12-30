import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.DimensionShiftingLemmas

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.CoinducedDimensionShift

open CategoryTheory Limits

theorem isZero_mid {S : ShortComplex (ModuleCat.{0} ℤ)} (h : S.Exact) (h₁ : S.f = 0)
    (h₃ : S.g = 0) : IsZero S.X₂ :=
  h.isZero_X₂ h₁ h₃

noncomputable def emb {Γ : Type} [Group Γ] (S : Subgroup Γ) (X : Rep.{0} ℤ Γ) :
    X ⟶ Rep.coind S.subtype (Rep.res S.subtype X) :=
  (Rep.resCoindHomEquiv S.subtype X (Rep.res S.subtype X)) (𝟙 _)

theorem emb_injective {Γ : Type} [Group Γ] (S : Subgroup Γ) (X : Rep.{0} ℤ Γ) :
    Function.Injective (emb S X).hom := by
  intro a b h
  have h1 := congrFun (congrArg Subtype.val h) 1
  simpa [emb, Rep.resCoindToHom] using h1

theorem ac_coker (hN : ArtinAllFieldsProofs.Dim.NakayamaRim) {Γ : Type} [Group Γ]
    {S : ShortComplex (Rep.{0} ℤ Γ)} (hS : S.ShortExact) (h₁ : AcyclicOnFiniteSubgroups S.X₁) (h₂ : AcyclicOnFiniteSubgroups S.X₂) :
    AcyclicOnFiniteSubgroups S.X₃ := by
  intro F hF i hi
  have hr : (S.map (Rep.resFunctor F.subtype)).ShortExact :=
    (Rep.shortExact_res F.subtype).2 hS
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine isZero_mid (groupHomology.mapShortComplex₃_exact hr (i := j + 1) (j := j) rfl)
    ((h₂ F hF (j + 1) hi).eq_of_src _ _) ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hm : Mono (groupHomology.map (A := Rep.res F.subtype S.X₁) (B := Rep.res F.subtype S.X₂)
        (MonoidHom.id F) (S.map (Rep.resFunctor F.subtype)).f 0) := by
      refine mono_map_zero hN _ _ (fun H k hk => ?_) _ ?_
      · exact isZero_sub F H S.X₁ k (h₁ _
          (Finite.of_equiv H (H.equivMapOfInjective F.subtype Subtype.coe_injective).toEquiv) k hk)
      · exact (Rep.mono_iff_injective _).1 hr.mono_f
    exact hm.right_cancellation _ _ ((groupHomology.mapShortComplex₁ hr (i := 0 + 1) (j := 0) rfl).zero.trans
      zero_comp.symm)
  · exact (h₁ F hF j hj).eq_of_tgt _ _

theorem shift (hN : ArtinAllFieldsProofs.Dim.NakayamaRim) (hM : ArtinAllFieldsProofs.Dim.MackeyInd) {Γ : Type} [Group Γ]
    (S : Subgroup Γ) [S.FiniteIndex] {b B : ℕ} (hS : ArtinAllFieldsProofs.Dim.HomologicalDimensionLE S b) (hB : ArtinAllFieldsProofs.Dim.HomologicalDimensionLEOnAcyclic Γ B)
    (n : ℕ) : ∀ X : Rep.{0} ℤ Γ, AcyclicOnFiniteSubgroups X → ∀ i > b, B < i + n → IsZero (groupHomology X i) := by
  classical
  induction n with
  | zero => exact fun X hX i _ hi => isZero_groupHomology_of_acyclicOnFiniteSubgroups hB X hX i hi
  | succ n ih =>
    intro X hX i hi hin
    have : Mono (emb S X) := (Rep.mono_iff_injective _).2 (emb_injective S X)
    let T : ShortComplex (Rep.{0} ℤ Γ) :=
      ShortComplex.mk (emb S X) (cokernel.π (emb S X)) (cokernel.condition _)
    have hT : T.ShortExact :=
      { exact := ShortComplex.exact_cokernel _, mono_f := this, epi_g := inferInstance }
    let e : Rep.ind S.subtype (Rep.res S.subtype X) ≅ T.X₂ := Rep.indCoindIso _
    have h₂ : AcyclicOnFiniteSubgroups T.X₂ := fun F hF k hk =>
      (mackey_apply hM S _ (ac_res S hX) F hF k hk).of_iso
        ((groupHomology.functor ℤ F k).mapIso ((Rep.resFunctor F.subtype).mapIso e.symm))
    have h₂' : IsZero (groupHomology T.X₂ i) :=
      (isZero_groupHomology_of_dimension_bound hS (Rep.res S.subtype X) i hi).of_iso
        ((groupHomology.functor ℤ Γ i).mapIso e.symm ≪≫ groupHomology.indIso S _ i)
    have h₃ : IsZero (groupHomology T.X₃ (i + 1)) :=
      ih _ (ac_coker hN hT hX h₂) (i + 1) (by omega) (by omega)
    exact isZero_mid (groupHomology.mapShortComplex₁_exact hT (i := i + 1) (j := i) rfl)
      (h₃.eq_of_src _ _) (h₂'.eq_of_tgt _ _)

end ArtinAllFieldsLemmas.CoinducedDimensionShift

theorem ArtinAllFieldsProofs.Dim.shiftUp_holds : ArtinAllFieldsProofs.Dim.ShiftUp := by
  unfold ArtinAllFieldsProofs.Dim.ShiftUp ArtinAllFieldsProofs.Dim.OfFiniteIndex
  intro hSB hN hM Γ _ _ S _ b hS A _ ρ hA i hi
  exact ArtinAllFieldsLemmas.CoinducedDimensionShift.shift hN hM S hS (hSB Γ S b hS) ((b + 1) * S.index + 1)
    (Rep.of ρ) hA i hi (by omega)
