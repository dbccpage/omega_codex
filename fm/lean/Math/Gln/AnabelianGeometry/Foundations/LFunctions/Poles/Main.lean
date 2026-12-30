import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem isHecke_union {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    (f T : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) (h : IsHecke f ch) : IsHecke (f ∪ T) ch :=
  ⟨h.1, h.2.1, fun x hx hxf => h.2.2 x hx (fun v hv => hxf v (Finset.mem_union_left _ hv))⟩

theorem galOf_union {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (pi : B.HPlace ka K → Kˣ) (f T : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) (et : HE.GK K →* Rˣ)
    (h : GalOf pi f ch et) : GalOf pi (f ∪ T) ch et :=
  ⟨h.1, fun w hw hwf i hi => h.2.1 w hw (fun x hx => hwf x (Finset.mem_union_left _ hx)) i hi,
    fun x hx g hg => h.2.2 x (fun h' => hx (Finset.mem_union_left _ h')) g hg⟩

theorem powerSum_multiset_sub {F : Type} [CommRing F] (A B : Multiset F) (h : B ≤ A) (m : ℕ) :
    ps (A - B) m = ps A m - ps B m := by
  have e : A = (A - B) + B := (Multiset.sub_add_cancel h).symm
  conv_rhs => rw [e]
  simp [ps, Multiset.map_add, Multiset.sum_add]

theorem pole_of (hLoc : PoleLoc) (hU : PoleUniq) (hPl : FunFieldHasInfinitelyManyPlaces) (hCheb : PoleCheb) : Pole := by
  intro hX l p _ hp hlp ka K _ _ _ _ _ hFun pi hUnif E _ _ _ _ _ j W hG hnD s hsc hs2 hs1 f ch et hH hGal
  have rep : ∀ T : Finset (B.HPlace ka K), Disjoint f T → T.card = 3 →
      ∃ A BT : Multiset (EllAdicAlgClosure l), (∀ a ∈ A, ‖a‖ = 1) ∧ (∀ b ∈ BT, b ≠ 0 ∧ ∃ x ∈ T, twistedFrobeniusCharpolyEval pi j W s ch x b = 0) ∧
        ∀ m : ℕ, 1 ≤ m → tS pi f (y0 j W s) ch m = -ps A m + ps BT m := by
    intro T hd hc
    have hcard : 3 ≤ (f ∪ T).card := hc ▸ Finset.card_le_card Finset.subset_union_right
    obtain ⟨A, hA, hAt⟩ := hX l p hp hlp ka K hFun pi hUnif E j W hG hnD s hsc hs2 hs1 (f ∪ T) ch et hcard
      (isHecke_union f T ch hH) (galOf_union pi f T ch et hGal)
    obtain ⟨BT, hBT, hBt⟩ := hLoc l ka K hFun pi E j W s hs2 f T ch hd
    exact ⟨A, BT, hA, hBT, fun m hm => by rw [hBt m hm, hAt m hm]⟩
  have hInf : (Set.univ \ (f : Set (B.HPlace ka K))).Infinite := (hPl ka K hFun).sdiff f.finite_toSet
  obtain ⟨T0, hT0s, hT0c⟩ := hInf.exists_subset_card_eq 3
  have hd0 : Disjoint f T0 := by
    rw [Finset.disjoint_left]; intro x hxf hxT
    exact (hT0s hxT).2 hxf
  obtain ⟨A0, B0, hA0, hB0, ht0⟩ := rep T0 hd0 hT0c
  have hle : B0 ≤ A0 := by
    rw [← tsub_eq_zero_iff_le, Multiset.eq_zero_iff_forall_notMem]
    intro b hb
    set bad : Set (B.HPlace ka K) := {x | x ∉ f ∪ T0 ∧ twistedFrobeniusCharpolyEval pi j W s ch x b ≠ 0} with hbad
    have hbadfin : bad.Finite := by
      by_contra hinf
      obtain ⟨T1, hT1s, hT1c⟩ := Set.Infinite.exists_subset_card_eq hinf 3
      have hd1 : Disjoint f T1 := by
        rw [Finset.disjoint_left]; intro x hxf hxT
        exact (hT1s hxT).1 (Finset.mem_union_left _ hxf)
      obtain ⟨A1, B1, hA1, hB1, ht1⟩ := rep T1 hd1 hT1c
      have heq := hU (EllAdicAlgClosure l) B0 A0 B1 A1 (by
          intro a ha
          simp only [Multiset.mem_add] at ha
          rcases ha with ((h | h) | h) | h
          · exact (hB0 a h).1
          · intro h0; have := hA0 a h; rw [h0, norm_zero] at this; norm_num at this
          · exact (hB1 a h).1
          · intro h0; have := hA1 a h; rw [h0, norm_zero] at this; norm_num at this)
        (fun m hm => by
          have e0 := ht0 m hm
          have e1 := ht1 m hm
          linear_combination e1 - e0)
      have hcnt : Multiset.count b A0 < Multiset.count b B0 := by
        have := Multiset.count_pos.2 hb
        rw [Multiset.count_sub] at this; omega
      have hcnt2 := congrArg (Multiset.count b) heq
      simp only [Multiset.count_add] at hcnt2
      have hbB1 : b ∈ B1 := Multiset.count_pos.1 (by omega)
      obtain ⟨-, x, hxT, hx⟩ := hB1 b hbB1
      exact (hT1s hxT).2 hx
    have hDeg := hCheb l p hp hlp ka K hFun pi hUnif E j W hG s hsc hs2 hs1 f ch et hH hGal b
      (f ∪ T0 ∪ hbadfin.toFinset) (fun x hx => by
        by_contra hne
        exact hx (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2
          ⟨fun h => hx (Finset.mem_union_left _ h), hne⟩)))
    exact hnD hDeg
  refine ⟨A0 - B0, fun a ha => hA0 a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha), fun m hm => ?_⟩
  rw [ht0 m hm, powerSum_multiset_sub A0 B0 hle]; ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
