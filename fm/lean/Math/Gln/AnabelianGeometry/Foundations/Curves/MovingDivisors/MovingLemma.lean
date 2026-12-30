import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.PartialDegrees
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem partial_degree_sub {K L : Type} [Field K] [Field L] [Algebra K L] (P : HPlace K L → Prop) [DecidablePred P] (D D' : HDiv K L) :
    ((D - D').sum fun R n => if P R then n else 0) =
      (D.sum fun R n => if P R then n else 0) - (D'.sum fun R n => if P R then n else 0) :=
  Finsupp.sum_sub_index fun _ _ _ => by split_ifs <;> simp

theorem partial_degree_add {K L : Type} [Field K] [Field L] [Algebra K L] (P : HPlace K L → Prop) [DecidablePred P] (D D' : HDiv K L) :
    ((D + D').sum fun R n => if P R then n else 0) =
      (D.sum fun R n => if P R then n else 0) + (D'.sum fun R n => if P R then n else 0) :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp

theorem partial_degree_discMap_fiber (h2 : M2) (M : GaussModel b F) (D0 : HDiv Ω F) (δ : HPlace Ω F → M.SpecialFibrePlace) (hδ : ∀ R, M.PlaceReducesTo₂ R (δ R))
    (hg : ∀ R ∈ D0.support, M.Gd (δ R)) (k : M.SpecialFibrePlace) :
    (D0.sum fun R n => if δ R = k then n else 0) =
      if M.Gd k then (D0.sum fun R n => if M.PlaceReducesTo₂ R k then n else 0) else 0 := by
  split_ifs with hk
  · simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    have hiff : δ R = k ↔ M.PlaceReducesTo₂ R k := ⟨fun h => h ▸ hδ R, fun h => (eq_of_Ov_of_Gd h2 M hk h (hδ R))⟩
    simp only [hiff]
  · simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun R hR => ?_
    rw [if_neg]
    intro h; exact hk (h ▸ hg R hR)

theorem goodPairMovingLemma_of_simplePole (h2 : M2) (h3 : M3) (hc : ModelConstantsStatement) (hPh : ExistsSimplePoleOverGoodPlace) : GoodPairMovingLemma := by
  intro l _ Ω κ F _ _ _ _ b M T hT Q Q' w w' hw hw' hQ hQ' hww
  set T1 : Set M.SpecialFibrePlace := T ∪ {v | ¬ M.Gd v} ∪ {w, w'} with hyp297
  have hT1 : T1.Finite := (hT.union (h3 l Ω κ F b M).1).union (Set.toFinite _)
  have hbad1 : ∀ v, ¬ M.Gd v → v ∈ T1 := fun v h => Or.inl (Or.inr h)
  have hwT1 : w ∈ T1 := Or.inr (Or.inl rfl)
  have hw'T1 : w' ∈ T1 := Or.inr (Or.inr rfl)
  have hTT1 : ∀ v, v ∉ T1 → v ∉ T := fun v h h' => h (Or.inl (Or.inl h'))
  choose δ hδ using (h2 l Ω κ F b M).2.1
  set G := AddSubgroup.closure {x | ∃ (R R' : HPlace Ω F) (v v' : M.SpecialFibrePlace), v ∉ T ∧ v' ∉ T ∧ M.Gd v ∧ M.Gd v' ∧
      M.PlaceReducesTo₂ R v ∧ M.PlaceReducesTo₂ R' v' ∧ v.1 = v'.1 ∧ (w = w' → v = v') ∧ x = df R R'} with hG
  by_cases hQQ : Q = Q'
  · subst hQQ
    have : df Q Q = 0 := by simp [df]
    rw [this]; exact G.zero_mem
  have hdf : ∀ D : HDiv Ω F, D ∈ Prin Ω F → df Q Q' = (QuotientAddGroup.mk (D + (Finsupp.single Q 1 - Finsupp.single Q' 1)) : Pic Ω F) := by
    intro D hD
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff D).2 hD, zero_add]; rfl
  by_cases hweq : w = w'
  · subst hweq
    obtain ⟨ph, E, e, hDph, hDe, hphV, hEQ, polarization_condition, hew, -, -⟩ := hPh l Ω κ F b M T1 hT1 hbad1 Q w hw hQ
    obtain ⟨Ef, hPrin, hEfQ, hEfQ', hsupp, hzero⟩ :=
      exists_function_zero_pole_in_good_disc h2 hc M T1 Q Q' w hw hwT1 hQ hQ' hQQ ph E e hDph hDe hphV hEQ polarization_condition hew
    set D0 := Ef + (Finsupp.single Q 1 - Finsupp.single Q' 1) with hD0
    have hD0v : ∀ R, D0 R ≠ 0 → R ≠ Q ∧ R ≠ Q' ∧ Ef R ≠ 0 := by
      intro R hR
      have hRQ : R ≠ Q := by
        rintro rfl; apply hR
        rw [hD0, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hQQ, hEfQ]; norm_num
      have hRQ' : R ≠ Q' := by
        rintro rfl; apply hR
        rw [hD0, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hQQ), hEfQ']; norm_num
      refine ⟨hRQ, hRQ', ?_⟩
      rw [hD0, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne hRQ,
        Finsupp.single_eq_of_ne hRQ', sub_zero, add_zero] at hR
      exact hR
    have hgd : ∀ R ∈ D0.support, M.Gd (δ R) ∧ δ R ∉ T1 := by
      intro R hR
      obtain ⟨h1, h2', h3'⟩ := hD0v R (Finsupp.mem_support_iff.1 hR)
      have hnT := hsupp R h1 h2' h3' (δ R) (hδ R)
      exact ⟨Classical.byContradiction fun h => hnT (hbad1 _ h), hnT⟩
    rw [hdf Ef hPrin]
    refine class_mem_of_partial_degrees_eq_zero G D0 δ (fun R hR R' hR' hk => ?_) (fun k => ?_)
    · refine AddSubgroup.subset_closure ⟨R, R', δ R, δ R', hTT1 _ (hgd R hR).2, hTT1 _ (hgd R' hR').2,
        (hgd R hR).1, (hgd R' hR').1, hδ R, hδ R', by rw [hk], fun _ => hk, rfl⟩
    · have exists_place_above₆ := partial_degree_discMap_fiber h2 M D0 δ hδ (fun R hR => (hgd R hR).1) k
      suffices hr : (if M.Gd k then (D0.sum fun R n => if M.PlaceReducesTo₂ R k then n else 0) else 0) = 0 by
        convert exists_place_above₆.trans hr
      split_ifs with hk
      · rw [hD0, partial_degree_add, partial_degree_sub, Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), hzero k]
        by_cases hkw : k = w
        · subst hkw; rw [if_pos hQ, if_pos hQ']; norm_num
        · have h1 : ¬ M.PlaceReducesTo₂ Q k := fun h => hkw (eq_of_Ov_of_Gd h2 M hw hQ h)
          have h2' : ¬ M.PlaceReducesTo₂ Q' k := fun h => hkw (eq_of_Ov_of_Gd h2 M hw hQ' h)
          rw [if_neg h1, if_neg h2']; norm_num
      · rfl
  · obtain ⟨ph, E, e, hDph, hDe, hphV, hEQ, polarization_condition, hew, jumpPattern_of_ne, hT0⟩ := hPh l Ω κ F b M T1 hT1 hbad1 Q w hw hQ
    obtain ⟨ph', E', e2, hDph', hDe', hphV', hEQ', hpol', hew2, hoth', hT0'⟩ :=
      hPh l Ω κ F b M T1 hT1 hbad1 Q' w' hw' hQ'
    obtain ⟨Ef, ea, hPrin, hEfQ, hsupp, hcn, h0, hTa, hewa, hdeg⟩ :=
      exists_function_one_add_simple_pole h2 hc M T1 hbad1 Q w hw hwT1 hQ ph E e hDph hDe hphV hEQ polarization_condition hew jumpPattern_of_ne hT0
    obtain ⟨Ef', eb, hPrin', hEfQ', hsupp', hcn', h0', hTb, hewb, hdeg'⟩ :=
      exists_function_one_add_simple_pole h2 hc M T1 hbad1 Q' w' hw' hw'T1 hQ' ph' E' e2 hDph' hDe' hphV' hEQ' hpol' hew2 hoth' hT0'
    obtain ⟨hg1, hp1⟩ := partial_degree_one_add_simple_pole h2 M T1 hbad1 Q w hw hwT1 hQ Ef ea hEfQ hsupp hcn h0 hTa hewa hdeg δ hδ
    obtain ⟨hg2, hp2⟩ := partial_degree_one_add_simple_pole h2 M T1 hbad1 Q' w' hw' hw'T1 hQ' Ef' eb hEfQ' hsupp' hcn' h0' hTb hewb hdeg' δ hδ
    set D1 := Ef + Finsupp.single Q (1 : ℤ) with hD1
    set D2 := Ef' + Finsupp.single Q' (1 : ℤ) with hD2
    have hP : Ef - Ef' ∈ Prin Ω F := sub_mem hPrin hPrin'
    have he : Ef - Ef' + (Finsupp.single Q 1 - Finsupp.single Q' 1) = D1 - D2 := by
      rw [hD1, hD2]; abel
    rw [hdf _ hP, he]
    have hgd : ∀ R ∈ (D1 - D2).support, M.Gd (δ R) ∧ δ R ∉ T1 := by
      intro R hR
      rcases Finset.mem_union.1 (Finsupp.support_sub hR) with h | h
      · exact hg1 R h
      · exact hg2 R h
    refine class_mem_of_partial_degrees_eq_zero G (D1 - D2) (fun R => (δ R).1) (fun R hR R' hR' hk => ?_) (fun k => ?_)
    · exact AddSubgroup.subset_closure ⟨R, R', δ R, δ R', hTT1 _ (hgd R hR).2, hTT1 _ (hgd R' hR').2,
        (hgd R hR).1, (hgd R' hR').1, hδ R, hδ R', hk, fun h => absurd h hweq, rfl⟩
    · have e3 : ((D1 - D2).sum fun R n => if (δ R).1 = k then n else 0) = 0 := by
        rw [partial_degree_sub, hp1 k, hp2 k, hww]; simp
      convert e3

end
end PadicSections.G.LocalCurveModels
