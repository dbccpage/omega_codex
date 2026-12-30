import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthArgument.Points

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForthLimitLabels

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField BackAndForthLevels

variable (F : Fam) (U : Ultrafilter ℕ) {n : ℕ} (s : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n)
  (D : GeneralUltralimitData F U fun i => (s i).i)

def limitLabels : Set (HPlace (UP U (kS F)) D.Sf) :=
  labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a))

abbrev NewLimitPlace : Type := {x : HPlace (UP U (kS F)) D.Sf // x ∉ limitLabels F U s hs D}

def ptL (zl : List (NewLimitPlace F U s hs D)) (a : ℕ) : Option (HPlace (UP U (kS F)) D.Sf) :=
  if h : a < n then some (D.pl (PS F s hs ⟨a, h⟩)) else (zl[a - n]?).map Subtype.val

def tp (o : ℕ → MarkedFamilyMember F) (hoi : ∀ i, (o i).i = (s i).i) {N : ℕ} (ho : ∀ i, (o i).s = N)
    (a : Fin N) : ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F (fun i => (s i).i) i) :=
  fun i => objectPointsInMember F (o i) (hoi i) (ho i) a

def Real (zl : List (NewLimitPlace F U s hs D)) (o : ℕ → MarkedFamilyMember F) (hoi : ∀ i, (o i).i = (s i).i)
    (ho : ∀ i, (o i).s = n + zl.length) : Prop :=
  ∀ a (ha : a < n + zl.length), some (D.pl (tp F s o hoi ho ⟨a, ha⟩)) = ptL F U s hs D zl a

theorem limitPlace_eq_iff_eventually (P P' : ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F (fun i => (s i).i) i)) :
    D.pl P = D.pl P' ↔ ∀ᶠ i in (U : Filter ℕ), P i = P' i :=
  D.lay.2.2.2.2.2.2.2.2.2.2.2.1 P P'

theorem limitPlace_surjective : Function.Surjective D.pl := D.lay.2.2.2.2.2.2.2.2.2.2.1

theorem ext_state (zl : List (NewLimitPlace F U s hs D)) (o : ℕ → MarkedFamilyMember F) (hoi : ∀ i, (o i).i = (s i).i)
    (ho : ∀ i, (o i).s = n + zl.length) (hR : Real F U s hs D zl o hoi ho) (x : ℕ → MarkedFamilyMember F)
    (hx : ∀ i, Ext F (o i) (x i)) :
    ∃ (hxi : ∀ i, (x i).i = (s i).i) (hxs : ∀ i, (x i).s = n + zl.length + 1)
      (hv : D.pl (tp F s x hxi hxs (Fin.last _)) ∉ limitLabels F U s hs D),
      (⟨_, hv⟩ : NewLimitPlace F U s hs D) ∉ zl ∧
      ∃ hx' : ∀ i, (x i).s = n + (zl ++ [(⟨_, hv⟩ : NewLimitPlace F U s hs D)]).length,
        Real F U s hs D (zl ++ [(⟨_, hv⟩ : NewLimitPlace F U s hs D)]) x hxi hx' := by
  have hE := fun i => extension_transportedPoint_castSucc F (o i) (x i) (hx i) (hoi i) (ho i)
  choose hxi hxs hpre using hE
  have hne : ∀ a : Fin (n + zl.length),
      D.pl (tp F s x hxi hxs (Fin.last _)) ≠ D.pl (tp F s o hoi ho a) := by
    intro a h
    obtain ⟨i, hi⟩ := ((limitPlace_eq_iff_eventually F U s D _ _).1 h).exists
    have := (objectPoints_spec F (x i) (hxi i) (hxs i)).1 (hi.trans (hpre i a).symm)
    exact (Fin.castSucc_lt_last a).ne' this
  have hlab : ∀ c, D.pl (tp F s x hxi hxs (Fin.last _)) ≠ D.pl (GeneralLabelSequence F _ c) := by
    intro c h
    obtain ⟨i, hi⟩ := ((limitPlace_eq_iff_eventually F U s D _ _).1 h).exists
    exact (objectPoints_spec F (x i) (hxi i) (hxs i)).2.1 _ c hi
  have hv : D.pl (tp F s x hxi hxs (Fin.last _)) ∉ limitLabels F U s hs D := by
    intro hm
    unfold limitLabels labelledPlaces at hm
    rcases hm with ⟨c, hc⟩ | ⟨a, ha⟩
    · exact hlab c hc.symm
    · have h1 := hR a.1 (by omega)
      rw [ptL, dif_pos a.2] at h1
      exact hne ⟨a.1, by omega⟩ (ha.symm.trans (Option.some.inj h1).symm)
  have hnz : (⟨_, hv⟩ : NewLimitPlace F U s hs D) ∉ zl := by
    intro hm
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hm
    have h1 := hR (n + k) (by omega)
    rw [ptL, dif_neg (by omega), show n + k - n = k by omega, List.getElem?_eq_getElem hk,
      hkv] at h1
    exact hne ⟨n + k, by omega⟩ (Option.some.inj h1).symm
  have hx' : ∀ i, (x i).s = n + (zl ++ [(⟨_, hv⟩ : NewLimitPlace F U s hs D)]).length := fun i => by
    rw [hxs i, List.length_append, List.length_singleton, Nat.add_assoc]
  refine ⟨hxi, hxs, hv, hnz, hx', fun a ha => ?_⟩
  have ha2 : a < n + zl.length + 1 := by simpa [Nat.add_assoc] using ha
  rcases Nat.lt_or_ge a (n + zl.length) with h | h
  · have e : tp F s x hxi hx' ⟨a, ha⟩ = tp F s o hoi ho ⟨a, h⟩ := funext fun i =>
      (transportedPoint_congr F (x i) (hxi i) (hx' i) (hxs i) a ha (by omega)).trans (hpre i ⟨a, h⟩)
    rw [e, hR a h]
    unfold ptL
    split_ifs with h'
    · rfl
    · rw [List.getElem?_append_left (by omega)]
  · have ha' : a = n + zl.length := by omega
    subst ha'
    have e : tp F s x hxi hx' ⟨n + zl.length, ha⟩ = tp F s x hxi hxs (Fin.last _) :=
      funext fun i => transportedPoint_congr F (x i) (hxi i) (hx' i) (hxs i) _ ha (by omega)
    rw [e]
    unfold ptL
    rw [dif_neg (by omega), show n + zl.length - n = zl.length by omega,
      List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl

end BackAndForthLimitLabels
end G
end PadicSections
