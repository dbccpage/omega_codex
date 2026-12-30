import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DiscDegree
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section RDbK3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem eq_of_good_of_over (hM : M2) (M : GaussModel b F) {Q : HPlace Ω F} {w w' : M.SpecialFibrePlace} (hw : M.Gd w) (hQ : M.PlaceReducesTo₂ Q w)
    (hQ' : M.PlaceReducesTo₂ Q w') : w' = w :=
  hw.1 w' ((((hM l Ω κ F b M).2.2 w).2.1 Q w' hQ).1 hQ')

theorem single_place_apply_eq_ite (M : GaussModel b F) (w0 w : M.SpecialFibrePlace) :
    (Pi.single w0.1 (Finsupp.single w0.2 (1 : ℤ)) : ∀ i, HDiv κ (M.Fb i)) w.1 w.2 = if w = w0 then 1 else 0 := by
  obtain ⟨i0, W0⟩ := w0
  obtain ⟨i, W⟩ := w
  by_cases hi : i = i0
  · subst hi
    simp only [Pi.single_eq_same, Finsupp.single_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    by_cases h : W0 = W
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [Pi.single_eq_of_ne hi]
    simp [hi]

theorem divisorReductionHom_single_of_good (hM : M2) (M : GaussModel b F) (Q : HPlace Ω F) (w0 : M.SpecialFibrePlace) (hw0 : M.Gd w0) (hQ : M.PlaceReducesTo₂ Q w0) :
    DivisorReductionHom M (Finsupp.single Q 1) = Pi.single w0.1 (Finsupp.single w0.2 1) := by
  have hex : ∃ w : M.SpecialFibrePlace, M.Gd w ∧ M.PlaceReducesTo₂ Q w := ⟨w0, hw0, hQ⟩
  have he : hex.choose = w0 := eq_of_good_of_over hM M hw0 hQ hex.choose_spec.2
  rw [DivisorReductionHom, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul, PlaceReduction, dif_pos hex, he]
end RDbK3

section RDbK3b
theorem kernelGoodDiscDegree_of (hM : M2) : KernelGoodDiscDegree := by
  intro l _ Ω κ F _ _ _ _ b M
  have hM' := hM l Ω κ F b M
  refine ⟨?_, ?_, ?_⟩
  · rw [GoodDifferenceDivisors, AddSubgroup.closure_le]
    rintro _ ⟨Q, Q', w, w', hw, hw', hQ, hQ', -, rfl⟩
    exact sub_mem (AddSubgroup.subset_closure ⟨Q, w, hw, hQ, rfl⟩) (AddSubgroup.subset_closure ⟨Q', w', hw', hQ', rfl⟩)
  · intro E hE w hw
    refine AddSubgroup.closure_induction (p := fun E _ => DiscDegreeHom M w E = DivisorReductionHom M E w.1 w.2) ?_ ?_ ?_ ?_ hE
    · rintro _ ⟨Q, w0, hw0, hQ, rfl⟩
      rw [divisorReductionHom_single_of_good hM M Q w0 hw0 hQ, single_place_apply_eq_ite]
      simp only [DiscDegreeHom, Finsupp.liftAddHom_apply_single]
      by_cases h : w = w0
      · subst h; simp [hQ]
      · have hn : ¬ M.PlaceReducesTo₂ Q w := fun h' => h (eq_of_good_of_over hM M hw h' hQ).symm
        simp [h, hn]
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]
    · intro x _ hx
      simp only [map_neg, Pi.neg_apply, Finsupp.neg_apply, hx]
  · intro E hE h0
    choose rep hrep using fun w : M.SpecialFibrePlace => (hM'.2.2 w).1
    let g : HPlace Ω F → HDiv Ω F := fun Q =>
      if h : ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w then Finsupp.single (rep h.choose) 1 else 0
    let ψ : HDiv Ω F →+ HDiv Ω F := Finsupp.liftAddHom fun Q => zmultiplesHom _ (g Q)
    have hg : ∀ Q w, M.Gd w → M.PlaceReducesTo₂ Q w → g Q = Finsupp.single (rep w) 1 := by
      intro Q w hw hQ
      have hex : ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w := ⟨w, hw, hQ⟩
      have he : hex.choose = w := eq_of_good_of_over hM M hw hQ hex.choose_spec.2
      simp only [g, dif_pos hex, he]
    have hψ1 : ∀ Q, ψ (Finsupp.single Q 1) = g Q := by
      intro Q; simp [ψ]
    have hi : ∀ E ∈ DivisorsOverGoodDiscs M, (QuotientAddGroup.mk (E - ψ E) : Pic Ω F) ∈ M.SameDiscClasses := by
      intro E hE
      refine AddSubgroup.closure_induction (p := fun E _ => (QuotientAddGroup.mk (E - ψ E) : Pic Ω F) ∈ M.SameDiscClasses)
        ?_ ?_ ?_ ?_ hE
      · rintro _ ⟨Q, w, hw, hQ, rfl⟩
        rw [hψ1, hg Q w hw hQ]
        exact AddSubgroup.subset_closure ⟨Q, rep w, w, hw, hQ, hrep w, rfl⟩
      · simp
      · intro x y _ _ hx hy
        have e : x + y - ψ (x + y) = (x - ψ x) + (y - ψ y) := by rw [map_add]; abel
        rw [e, QuotientAddGroup.mk_add]; exact add_mem hx hy
      · intro x _ hx
        have e : -x - ψ (-x) = -(x - ψ x) := by rw [map_neg]; abel
        rw [e, QuotientAddGroup.mk_neg]; exact neg_mem hx
    have hii : ∀ P : HPlace Ω F, ∀ E ∈ DivisorsOverGoodDiscs M,
        ψ E P = if h : ∃ w, M.Gd w ∧ rep w = P then DiscDegreeHom M h.choose E else 0 := by
      intro P E hE
      refine AddSubgroup.closure_induction
        (p := fun E _ => ψ E P = if h : ∃ w, M.Gd w ∧ rep w = P then DiscDegreeHom M h.choose E else 0) ?_ ?_ ?_ ?_ hE
      · rintro _ ⟨Q, w0, hw0, hQ, rfl⟩
        rw [hψ1, hg Q w0 hw0 hQ, Finsupp.single_apply]
        by_cases hP : rep w0 = P
        · have hex : ∃ w, M.Gd w ∧ rep w = P := ⟨w0, hw0, hP⟩
          have h1 : M.PlaceReducesTo₂ (rep w0) hex.choose := by
            have e : rep w0 = rep hex.choose := hP.trans hex.choose_spec.2.symm
            rw [e]; exact hrep _
          have he : hex.choose = w0 := eq_of_good_of_over hM M hw0 (hrep w0) h1
          rw [if_pos hP, dif_pos hex, he]
          simp [DiscDegreeHom, hQ]
        · rw [if_neg hP]
          split_ifs with hex
          · simp only [DiscDegreeHom, Finsupp.liftAddHom_apply_single]
            have hne : ¬ M.PlaceReducesTo₂ Q hex.choose := fun h' => hP (by
              rw [eq_of_good_of_over hM M hex.choose_spec.1 h' hQ]; exact hex.choose_spec.2)
            simp [hne]
          · rfl
      · split_ifs <;> simp
      · intro x y _ _ hx hy
        rw [map_add, Finsupp.add_apply, hx, hy]
        split_ifs <;> simp
      · intro x _ hx
        rw [map_neg, Finsupp.neg_apply, hx]
        split_ifs <;> simp
    have hψ0 : ψ E = 0 := by
      ext P
      rw [hii P E hE]
      split_ifs with h
      · exact h0 _ h.choose_spec.1
      · rfl
    have e : E = E - ψ E := by rw [hψ0, sub_zero]
    rw [e]
    exact hi E hE
end RDbK3b
end PadicSections.G.LocalCurveModels
