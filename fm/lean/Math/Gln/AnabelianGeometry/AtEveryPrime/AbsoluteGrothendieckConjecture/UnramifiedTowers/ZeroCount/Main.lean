import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.ZeroCount.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.ZeroCount.LogarithmicForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.ZeroCount.ZerosOfPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointFromStatements

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FormZeroCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section

theorem number_of_zeros_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.Cnt_Cut_atEveryPrime p := by
  intro X A T M z g hE hL hf hz hg
  obtain ⟨d, a, hd, ha, hr, hN⟩ := hL
  have h := (W82.towerBranchPoint_hypotheses_atEveryPrime p).h
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  have := (h.gal X A T.toPre0AtEveryPrime M.V hV).1
  let f0 : Fin (d + 1) → RatFunc (Qb p) := fun j => (RatFunc.X - algebraMap (Qb p) (RatFunc (Qb p)) (a j))⁻¹
  have hX : Transcendental (Qb p) (RatFunc.X : RatFunc (Qb p)) := RatFunc.transcendental_X
  have hf0 : LinearIndependent (Qb p) f0 := hX.linearIndependent_sub_inv.comp a ha
  have hsum : ∀ i, algebraMap (RatFunc (Qb p)) T.KK (f0 i) ∈ Submodule.span (Qb p) (Set.range g) := fun i => by
    obtain ⟨r, r0, r1⟩ := hr i
    obtain ⟨w, h1, h2⟩ := inv_sub_const_mem_frm_atEveryPrime T.toPre0AtEveryPrime hE (a i) r r0 r1
    obtain ⟨h4, h5⟩ := characterDifferential_restrict_atEveryPrime h.gal h.om T isOpen_univ h1 h2 hV le_top
    obtain ⟨c, hc⟩ := exists_eq_sum_of_mem_forms_atEveryPrime h (algebraicFormsSpan_holds₉_atEveryPrime p h) T z hf hz hg ⟨w, h4, h5⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    simp only [f0, Algebra.smul_def, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply]
    exact hc.symm
  have hne : g ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsum 0)
    refine hf0.ne_zero 0 ((map_eq_zero (algebraMap (RatFunc (Qb p)) T.KK)).1 ?_)
    rw [← hc]
    simp [h0]
  obtain ⟨m, f, h1, h2, -, h4⟩ := exists_distinct_zeros_of_point_atEveryPrime T z hz hg hne
  refine h4 _ ?_
  have hmono := hyperplaneSectionPullback_holds (Qb p) (RatFunc (Qb p)) (T.M M.V) (Algebra.ofId _ _) _ _ f0 f d.succ_pos hf0 h1
    fun i => h2 _ (hsum i)
  have hdeg := (FunctionFieldAdelesRiemannRoch.le_sysDeg_and_rational_of_eq f0 hf0 hd).1
  have hrank := (h.gal X A T.toPre0AtEveryPrime ⊤ isOpen_univ).2.2.2.1 M.V hV le_top
  have hD : T.D = ⊤ := by rw [Pre0AtEveryPrime.D, hE, Subgroup.comap_top]
  rw [hD, top_inf_eq, top_inf_eq, Subgroup.relIndex_top_right] at hrank
  have hR := rankFormula_holds₂_atEveryPrime p h X M
  rw [← hN, mul_add, ← mul_assoc, ← hrank] at hR
  rw [Module.finrank_self, Nat.cast_one, one_mul] at hmono
  have e : M.R - 1 = Module.finrank (RatFunc (Qb p)) (T.M M.V) * d := by omega
  rw [e, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _)).trans hmono

theorem all_classes_are_zeros_atEveryPrime (p : ℕ) [Fact p.Prime] (hS : AbsoluteGrothendieck.UnramifiedTowerOpen.Sep_Cut_atEveryPrime p) : AbsoluteGrothendieck.UnramifiedTowerOpen.All_Cut_atEveryPrime p := by
  classical
  intro X A T M z g B U hE hL ⟨hf, hz, hg, hg0, hB, hU⟩ hsep XX hXX
  have h := W82.towerBranchPoint_hypotheses_atEveryPrime p
  obtain ⟨io, c1, c2⟩ := number_of_zeros_atEveryPrime p X A T M z g hE hL hf hz hg
  obtain ⟨-, io0, -⟩ := zeros_of_point_atEveryPrime p X A T M z g hz hg hsep.1
  choose x q hx using fun i => W82.pointClassEigensectionValues_holds_of_hypotheses_atEveryPrime p h X A T M z g B U (io i) hz hg hg0 hB hU (c1 i).1 (c1 i).2
  choose r r1 r2 using fun i => hXX.2.2 (x i) (hx i).2.1
  have hEp : ∀ i j k, W82.EptAtEveryPrime z (q i) j k = - z.E (r i) j k := fun i j k => by
    have e := (((h.h.cl X M z).2.2.2.2.2.2.1 (r i)).2.2.2.1 (x i) (r2 i)).2.symm.trans (hx i).2.2.2.1
    simp [W82.EptAtEveryPrime, PtAtEveryPrime.E, GaussField₂.frm, e]
  have hinj : Function.Injective r := fun i i' e => c2 i i' fun a ha =>
    (hS X A T M z g (io i) (io i') (q i) (q i') hE hz hg hsep (hx i).2.2.1 (hx i').2.2.1 (c1 i).2
      (fun j k => by rw [hEp, hEp, e]) a ha).symm
  have hsum := (h.h.cl X M z).2.2.2.2.1 XX hXX
  have hsub : Finset.univ.image r ⊆ XX := fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact r1 i
  have hcard : (Finset.univ.image r).card = M.R - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h1 : ∀ y ∈ XX, 1 ≤ z.m y := fun y hy => hXX.1 y hy
  have h2 : ∑ _y ∈ XX, 1 ≤ ∑ y ∈ XX, z.m y := Finset.sum_le_sum h1
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_eq_sum_ones XX
  have himg : Finset.univ.image r = XX := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hm := (Finset.sum_eq_sum_iff_of_le h1).1 (by omega)
  have hex : ∀ y ∈ XX, ∃ i, r i = y := fun y hy => by
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 (himg.symm ▸ hy)
    exact ⟨i, e⟩
  choose s hs using hex
  refine ⟨fun y => if hy : y ∈ XX then io (s y hy) else io0, fun y => if hy : y ∈ XX then q (s y hy) else fun _ => 1,
    fun y hy => ?_⟩
  simp only [dif_pos hy]
  refine ⟨(hm y hy).symm, (hx _).2.2.1, (c1 _).2, fun j k => by rw [hEp, hs], fun y' hy' e => ?_⟩
  simp only [dif_pos hy'] at e
  rw [← hs y hy, ← hs y' hy', c2 _ _ e]

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.FormZeroCount
