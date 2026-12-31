import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthArgument.LimitMarkedPlaces
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.Forth
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.ExtensionExistence

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForthSteps

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField BackAndForthLevels BackAndForthLimitLabels FrameLevelRelation

variable (F : Fam) (U : Ultrafilter ℕ) {n : ℕ} (s t : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n)
  (ht : ∀ i, (t i).s = n) (D : GeneralUltralimitData F U fun i => (s i).i) (D' : GeneralUltralimitData F U fun i => (t i).i)

theorem real_nil : Real F U s hs D [] s (fun _ => rfl) hs := by
  intro a ha
  have h : a < n := by simpa using ha
  unfold ptL
  rw [dif_pos h]
  rfl

def BackAndForthRelation (zl : List (NewLimitPlace F U s hs D)) (zl' : List (NewLimitPlace F U t ht D')) : Prop :=
  zl.length = zl'.length ∧ ∃ (o o' : ℕ → MarkedFamilyMember F) (hoi : ∀ i, (o i).i = (s i).i)
    (hoi' : ∀ i, (o' i).i = (t i).i) (ho : ∀ i, (o i).s = n + zl.length)
    (ho' : ∀ i, (o' i).s = n + zl'.length),
    Real F U s hs D zl o hoi ho ∧ Real F U t ht D' zl' o' hoi' ho' ∧
    ∀ r, ∀ᶠ i in (U : Filter ℕ), rel (fr F U) r (F.m + r) (o i) (o' i)

theorem backAndForthRelation_swap (zl : List (NewLimitPlace F U s hs D)) (zl' : List (NewLimitPlace F U t ht D'))
    (h : BackAndForthRelation F U s t hs ht D D' zl zl') : BackAndForthRelation F U t s ht hs D' D zl' zl := by
  obtain ⟨hl, o, o', hoi, hoi', ho, ho', hR, hR', hr⟩ := h
  refine ⟨hl.symm, o', o, hoi', hoi, ho', ho, hR', hR, fun r => (hr r).mono fun i hi => ?_⟩
  exact (GradedDefinability.lev_equiv (Ext F) (fun o o' => Same (objectDatum F (F.m + r) o) (objectDatum F (F.m + r) o'))
    (SameDataEquivalence.same_equiv _) r).symm hi

theorem backAndForthRelation_nil (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hF : PrimeCharFamilyHypotheses F) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (hst : ∀ i, rel (fr F U) i (F.m + i) (s i) (t i)) : BackAndForthRelation F U s t hs ht D D' [] [] :=
  ⟨rfl, s, t, fun _ => rfl, fun _ => rfl, hs, ht, real_nil F U s hs D, real_nil F U t ht D',
    rel_ae F hOp hF U hU s t hst⟩

theorem gamePosition_infinite (hF : PrimeCharFamilyHypotheses F) : Infinite (NewLimitPlace F U s hs D) := by
  have key : ∀ N, ∃ zl : List (NewLimitPlace F U s hs D), zl.Nodup ∧ zl.length = N ∧
      ∃ (o : ℕ → MarkedFamilyMember F) (hoi : ∀ i, (o i).i = (s i).i) (ho : ∀ i, (o i).s = n + zl.length),
        Real F U s hs D zl o hoi ho := by
    intro N
    induction N with
    | zero => exact ⟨[], List.nodup_nil, rfl, s, fun _ => rfl, hs, real_nil F U s hs D⟩
    | succ N ih =>
      obtain ⟨zl, hnd, hlen, o, hoi, ho, hR⟩ := ih
      choose xs hxs using fun i => ExtensionExistence.extEx_holds F hF (o i)
      obtain ⟨hxi, hxsz, hv, hnz, hx', hRx⟩ := ext_state F U s hs D zl o hoi ho hR xs hxs
      refine ⟨zl ++ [(⟨_, hv⟩ : NewLimitPlace F U s hs D)], ?_, by simp [hlen], xs, hxi, hx', hRx⟩
      rw [← List.concat_eq_append]
      exact hnd.concat hnz
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (NewLimitPlace F U s hs D)
  obtain ⟨zl, hnd, hlen, -⟩ := key (Fintype.card (NewLimitPlace F U s hs D) + 1)
  have := hnd.length_le_card
  omega

theorem backAndForthRelation_forth (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hF : PrimeCharFamilyHypotheses F) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (zl : List (NewLimitPlace F U s hs D)) (zl' : List (NewLimitPlace F U t ht D'))
    (h : BackAndForthRelation F U s t hs ht D D' zl zl') (x : NewLimitPlace F U s hs D) (hxz : x ∉ zl) :
    ∃ x' : NewLimitPlace F U t ht D', x' ∉ zl' ∧ BackAndForthRelation F U s t hs ht D D' (zl ++ [x]) (zl' ++ [x']) := by
  obtain ⟨hl, o, o', hoi, hoi', ho, ho', hR, hR', hr⟩ := h
  obtain ⟨y, hy⟩ := limitPlace_surjective F U s D x.1
  have hne : ∀ a : Fin (n + zl.length), D.pl (tp F s o hoi ho a) ≠ x.1 := by
    intro a he
    have h1 := hR a.1 a.2
    unfold ptL at h1
    split_ifs at h1 with ha
    · exact x.2 (Or.inr ⟨⟨a.1, ha⟩, (Option.some.inj h1).symm.trans he⟩)
    · have hk : a.1 - n < zl.length := by omega
      rw [List.getElem?_eq_getElem hk] at h1
      apply hxz
      have e : zl[a.1 - n] = x := Subtype.ext ((Option.some.inj h1).symm.trans he)
      rw [← e]
      exact List.getElem_mem hk
  have hlab : ∀ c, D.pl (GeneralLabelSequence F _ c) ≠ x.1 := fun c he => x.2 (Or.inl ⟨c, he⟩)
  have good : ∀ᶠ i in (U : Filter ℕ),
      (∀ a, y i ≠ objectPointsInMember F (o i) (hoi i) (ho i) a) ∧ ∀ c, y i ≠ F.S (s i).i c := by
    refine (Filter.eventually_all.2 fun a => ?_).and (Filter.eventually_all.2 fun c => ?_)
    · refine Ultrafilter.eventually_not.2 fun h => hne a ?_
      rw [← hy]
      exact (limitPlace_eq_iff_eventually F U s D _ _).2 (h.mono fun i hi => hi.symm)
    · refine Ultrafilter.eventually_not.2 fun h => hlab c ?_
      rw [← hy]
      exact (limitPlace_eq_iff_eventually F U s D _ _).2 (h.mono fun i hi => hi.symm)
  classical
  have hext : ∀ i, ∃ xi, Ext F (o i) xi ∧
      ((∀ a, y i ≠ objectPointsInMember F (o i) (hoi i) (ho i) a) ∧ (∀ c, y i ≠ F.S (s i).i c) →
        ∃ (hx : xi.i = (s i).i) (hxs : xi.s = n + zl.length + 1),
          objectPointsInMember F xi hx hxs (Fin.last _) = y i) := by
    intro i
    by_cases hg : (∀ a, y i ≠ objectPointsInMember F (o i) (hoi i) (ho i) a) ∧ ∀ c, y i ≠ F.S (s i).i c
    · obtain ⟨xi, hE, hx, hxs, hl⟩ := ext_pt F (o i) (hoi i) (ho i) (y i) hg.1 hg.2
      exact ⟨xi, hE, fun _ => ⟨hx, hxs, hl⟩⟩
    · obtain ⟨xi, hE⟩ := ExtensionExistence.extEx_holds F hF (o i)
      exact ⟨xi, hE, fun h => absurd h hg⟩
  choose xs hxs hxl using hext
  obtain ⟨hxi, hxsz, hv, -, hx', hRx⟩ := ext_state F U s hs D zl o hoi ho hR xs hxs
  have hvx : (⟨_, hv⟩ : NewLimitPlace F U s hs D) = x := by
    apply Subtype.ext
    show D.pl _ = x.1
    rw [← hy]
    refine (limitPlace_eq_iff_eventually F U s D _ _).2 (good.mono fun i hi => ?_)
    obtain ⟨h1, h2, h3⟩ := hxl i hi
    exact h3
  obtain ⟨xs', hxs', hrel⟩ := ForthExtensionProof.g1_holds (MarkedFamilyMember F) U hU (Ext F)
    (fun j o o' => Same (objectDatum F j o) (objectDatum F j o')) (fun j o o' h => e0_mono F hOp hF j o o' h)
    (ExtensionExistence.extEx_holds F hF) F.m o o' xs hr hxs
  obtain ⟨hxi', hxsz', hv', hnz', hx'', hRx'⟩ := ext_state F U t ht D' zl' o' hoi' ho' hR' xs' hxs'
  refine ⟨⟨_, hv'⟩, hnz', ?_⟩
  rw [← hvx]
  exact ⟨by simp [hl], xs, xs', hxi, hxi', hx', hx'', hRx, hRx', hrel⟩

theorem backAndForthRelation_back (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hF : PrimeCharFamilyHypotheses F) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (zl : List (NewLimitPlace F U s hs D)) (zl' : List (NewLimitPlace F U t ht D'))
    (h : BackAndForthRelation F U s t hs ht D D' zl zl') (x' : NewLimitPlace F U t ht D') (hx : x' ∉ zl') :
    ∃ x : NewLimitPlace F U s hs D, x ∉ zl ∧ BackAndForthRelation F U s t hs ht D D' (zl ++ [x]) (zl' ++ [x']) := by
  obtain ⟨x, hx, hR⟩ := backAndForthRelation_forth F U t s ht hs D' D hOp hF hU zl' zl
    (backAndForthRelation_swap F U s t hs ht D D' zl zl' h) x' hx
  exact ⟨x, hx, backAndForthRelation_swap F U t s ht hs D' D _ _ hR⟩

end BackAndForthSteps
end G
end PadicSections
