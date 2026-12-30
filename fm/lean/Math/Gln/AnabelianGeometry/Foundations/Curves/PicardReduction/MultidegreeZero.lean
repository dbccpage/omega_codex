import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.FinitePoles
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem good_place_unique_of_over (h2 : PadicSections.G.LocalCurveModels.M2) {Q : HPlace Ω F} {w w' : M.SpecialFibrePlace} (hg : M.Gd w) (hw : M.PlaceReducesTo₂ Q w)
    (hw' : M.PlaceReducesTo₂ Q w') : w' = w :=
  hg.1 w' ((((h2 l Ω κ F b M).2.2 w).2.1 Q w' hw).1 hw')

theorem exists_over_component_iff (h2 : PadicSections.G.LocalCurveModels.M2) {Q : HPlace Ω F} {w : M.SpecialFibrePlace} (hg : M.Gd w) (hw : M.PlaceReducesTo₂ Q w)
    (i : Fin M.n) : (∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩) ↔ i = w.1 := by
  constructor
  · rintro ⟨W, hW⟩
    have h := good_place_unique_of_over M h2 hg hw hW
    subst h
    rfl
  · rintro rfl
    exact ⟨w.2, hw⟩

theorem dg_eq_liftAddHom (E : HDiv Ω F) (i : Fin M.n) :
    M.dg E i = Finsupp.liftAddHom (fun Q => if (∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩) then AddMonoidHom.id ℤ else 0) E := by
  unfold GaussModel.dg
  rw [Finsupp.liftAddHom_apply]
  apply Finsupp.sum_congr
  intro Q _
  split_ifs <;> simp

theorem multidegree_add (E E' : HDiv Ω F) (i : Fin M.n) : M.dg (E + E') i = M.dg E i + M.dg E' i := by
  simp only [dg_eq_liftAddHom, map_add]

theorem multidegree_neg (E : HDiv Ω F) (i : Fin M.n) : M.dg (-E) i = - M.dg E i := by
  simp only [dg_eq_liftAddHom, map_neg]

theorem multidegree_sub (E E' : HDiv Ω F) (i : Fin M.n) : M.dg (E - E') i = M.dg E i - M.dg E' i := by
  simp only [dg_eq_liftAddHom, map_sub]

theorem multidegree_single (Q : HPlace Ω F) (m : ℤ) (i : Fin M.n) :
    M.dg (Finsupp.single Q m) i = if (∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩) then m else 0 := by
  rw [dg_eq_liftAddHom, Finsupp.liftAddHom_apply_single]
  split_ifs <;> simp

theorem multidegree_zero (i : Fin M.n) : M.dg (0 : HDiv Ω F) i = 0 := by
  simp only [dg_eq_liftAddHom, map_zero]

theorem supportedOn_add {E E' : HDiv Ω F} (h : M.IsSupportedOverGoodPoints E) (h' : M.IsSupportedOverGoodPoints E') : M.IsSupportedOverGoodPoints (E + E') := by
  intro Q hQ
  rcases Finset.mem_union.1 (Finsupp.support_add hQ) with hQ | hQ
  · exact h Q hQ
  · exact h' Q hQ

theorem supportedOn_neg {E : HDiv Ω F} (h : M.IsSupportedOverGoodPoints E) : M.IsSupportedOverGoodPoints (-E) := by
  intro Q hQ
  rw [Finsupp.support_neg] at hQ
  exact h Q hQ

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_multidegree_zero_of_mem_Pm (h2 : PadicSections.G.LocalCurveModels.M2) (x : Pic Ω F) (hx : x ∈ M.SameComponentClasses) :
    ∃ E, M.IsSupportedOverGoodPoints E ∧ (∀ i, M.dg E i = 0) ∧ x = QuotientAddGroup.mk E := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨Q, Q', w, w', hg, hg', hQ, hQ', he, rfl⟩ := hx
    refine ⟨Finsupp.single Q 1 - Finsupp.single Q' 1, ?_, ?_, rfl⟩
    · intro P hP
      rcases Finset.mem_union.1 (Finsupp.support_sub hP) with hP | hP
      · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hP
        have : Q = P := by by_contra h; exact hP (if_neg h)
        subst this
        exact ⟨w, hg, hQ⟩
      · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hP
        have : Q' = P := by by_contra h; exact hP (if_neg h)
        subst this
        exact ⟨w', hg', hQ'⟩
    · intro i
      rw [multidegree_sub, multidegree_single, multidegree_single,
        if_congr (exists_over_component_iff M h2 hg hQ i) rfl rfl, if_congr (exists_over_component_iff M h2 hg' hQ' i) rfl rfl, he]
      simp
  | zero => exact ⟨0, fun Q hQ => by simp at hQ, fun i => multidegree_zero M i, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨E, hE, hd, rfl⟩ := hx
    obtain ⟨E', hE', hd', rfl⟩ := hy
    exact ⟨E + E', supportedOn_add M hE hE', fun i => by rw [multidegree_add, hd, hd', add_zero], rfl⟩
  | neg x _ hx =>
    obtain ⟨E, hE, hd, rfl⟩ := hx
    exact ⟨-E, supportedOn_neg M hE, fun i => by rw [multidegree_neg, hd, neg_zero], rfl⟩

theorem exists_reduction_deg_eq_multidegree (h2 : PadicSections.G.LocalCurveModels.M2) (E : HDiv Ω F) (hE : M.IsSupportedOverGoodPoints E) :
    ∃ E', IsDivisorReductionOnDiscs M E E' ∧ ∀ i, HDiv.deg (E' i) = M.dg E i := by
  have hk : IsAlgClosed κ := b.ok.1.2.1
  refine ⟨fun i => E.sum fun Q m => if h : ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩ then Finsupp.single (Classical.choose h) m else 0,
    ⟨hE, ?_⟩, ?_⟩
  · intro i W
    simp only [Finsupp.sum]
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro Q hQ
    by_cases h : ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩
    · rw [dif_pos h, Finsupp.single_apply]
      obtain ⟨w, hg, hw⟩ := hE Q hQ
      have h0 := good_place_unique_of_over M h2 hg hw (Classical.choose_spec h)
      have hg0 : M.Gd ⟨i, Classical.choose h⟩ := h0 ▸ hg
      by_cases hW : M.PlaceReducesTo₂ Q ⟨i, W⟩
      · have h1 := good_place_unique_of_over M h2 hg0 (Classical.choose_spec h) hW
        have h1' : W = Classical.choose h := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
        rw [if_pos h1'.symm, if_pos hW]
      · rw [if_neg hW, if_neg]
        intro h1
        exact hW (h1 ▸ Classical.choose_spec h)
    · rw [dif_neg h, if_neg (fun hW => h ⟨W, hW⟩)]
      rfl
  · intro i
    have hF := (M.rd i).1
    show degHom κ (M.Fb i) _ = _
    rw [map_finsuppSum]
    unfold GaussModel.dg
    apply Finsupp.sum_congr
    intro Q _
    by_cases h : ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩
    · rw [dif_pos h, if_pos h]
      show HDiv.deg _ = _
      unfold HDiv.deg
      rw [Finsupp.sum_single_index (by simp), PadicSections.G.place_deg_eq_one_of_isAlgClosed₂ hF]
      simp
    · rw [dif_neg h, if_neg h, map_zero]

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem mk_mem_Pm_of_dg_eq_zero (h2 : PadicSections.G.LocalCurveModels.M2) (E : HDiv Ω F) (hE : M.IsSupportedOverGoodPoints E) (hd : ∀ i, M.dg E i = 0) :
    (QuotientAddGroup.mk E : Pic Ω F) ∈ M.SameComponentClasses := by
  let ix : HPlace Ω F → Option (Fin M.n) := fun Q =>
    if h : ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w then some (Classical.choose h).1 else none
  have hixQ : ∀ Q ∈ E.support, ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w ∧ ix Q = some w.1 := by
    intro Q hQ
    have h := hE Q hQ
    exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, by
      simp only [ix, dif_pos h]⟩
  have hon : ∀ Q ∈ E.support, ∀ i, (∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩) ↔ ix Q = some i := by
    intro Q hQ i
    obtain ⟨w, hg, hw, he⟩ := hixQ Q hQ
    rw [exists_over_component_iff M h2 hg hw i, he, Option.some_inj, eq_comm]
  let g : Option (Fin M.n) → Pic Ω F := fun j =>
    if h : ∃ Q ∈ E.support, ix Q = j then QuotientAddGroup.mk (Finsupp.single (Classical.choose h) 1) else 0
  have hs : ∀ (P : HPlace Ω F) (m : ℤ), (QuotientAddGroup.mk (Finsupp.single P m) : Pic Ω F) =
      m • QuotientAddGroup.mk (Finsupp.single P 1) := by
    intro P m
    rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single_one]
  have key : ∀ Q ∈ E.support,
      (QuotientAddGroup.mk (Finsupp.single Q (E Q)) : Pic Ω F) - E Q • g (ix Q) ∈ M.SameComponentClasses := by
    intro Q hQ
    have h : ∃ Q' ∈ E.support, ix Q' = ix Q := ⟨Q, hQ, rfl⟩
    obtain ⟨hB, hBe⟩ := Classical.choose_spec h
    have hgQ : g (ix Q) = QuotientAddGroup.mk (Finsupp.single (Classical.choose h) 1) := by
      simp only [g, dif_pos h]
    rw [hgQ, hs, ← zsmul_sub]
    apply AddSubgroup.zsmul_mem
    apply AddSubgroup.subset_closure
    obtain ⟨w, hgw, hw, he⟩ := hixQ Q hQ
    obtain ⟨w', hgw', hw', he'⟩ := hixQ _ hB
    refine ⟨Q, Classical.choose h, w, w', hgw, hgw', hw, hw', ?_, ?_⟩
    · rw [hBe, he] at he'
      exact Option.some_inj.1 he'
    · simp only [df, QuotientAddGroup.mk_sub]
  have hsum : (QuotientAddGroup.mk E : Pic Ω F) =
      ∑ Q ∈ E.support, (QuotientAddGroup.mk (Finsupp.single Q (E Q)) : Pic Ω F) := by
    show QuotientAddGroup.mk' (Prin Ω F) E = _
    conv_lhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    rfl
  have hz : ∑ Q ∈ E.support, E Q • g (ix Q) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ix) (t := E.support.image ix)
      (fun Q hQ => Finset.mem_image_of_mem ix hQ)]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨Q0, hQ0, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨w, _, _, he⟩ := hixQ Q0 hQ0
    have hc : ∑ Q ∈ E.support with ix Q = ix Q0, E Q • g (ix Q) =
        ∑ Q ∈ E.support with ix Q = ix Q0, E Q • g (ix Q0) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [(Finset.mem_filter.1 hQ).2]
    rw [hc, ← Finset.sum_smul]
    have hd' : ∑ Q ∈ E.support with ix Q = ix Q0, E Q = 0 := by
      rw [Finset.sum_filter, he]
      refine Eq.trans ?_ (hd w.1)
      unfold GaussModel.dg
      simp only [Finsupp.sum]
      apply Finset.sum_congr rfl
      intro Q hQ
      exact if_congr (hon Q hQ w.1).symm rfl rfl
    rw [hd', zero_smul]
  have hsplit : ∑ Q ∈ E.support, (QuotientAddGroup.mk (Finsupp.single Q (E Q)) : Pic Ω F) =
      ∑ Q ∈ E.support, ((QuotientAddGroup.mk (Finsupp.single Q (E Q)) : Pic Ω F) - E Q • g (ix Q)) +
      ∑ Q ∈ E.support, E Q • g (ix Q) := by
    rw [← Finset.sum_add_distrib]
    simp
  rw [hsum, hsplit, hz, add_zero]
  exact AddSubgroup.sum_mem _ key

theorem mem_Pm_iff_exists_multidegree_zero (h2 : PadicSections.G.LocalCurveModels.M2) : ∀ x, x ∈ M.SameComponentClasses ↔ ∃ E, M.IsSupportedOverGoodPoints E ∧ (∀ i, M.dg E i = 0) ∧ x = QuotientAddGroup.mk E := by
  intro x
  refine ⟨exists_multidegree_zero_of_mem_Pm M h2 x, ?_⟩
  rintro ⟨E, hE, hd, rfl⟩
  exact mk_mem_Pm_of_dg_eq_zero M h2 E hE hd

end
end PadicSections.G.LocalCurveModels.X
