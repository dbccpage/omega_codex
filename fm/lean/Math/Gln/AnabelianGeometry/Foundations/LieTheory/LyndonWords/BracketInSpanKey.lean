import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.StandardBracket

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PadicSections
namespace G

namespace LynKeyOf

variable {X : Type} [LinearOrder X]

def T (l m : List X) : Set (List X) :=
  {n | LyndonWordBrackets.IsLyndon n ∧ n.length = l.length + m.length ∧ l ++ m ≤ n ∧ n < m ∧ ∀ x ∈ n, x ∈ l ++ m}

def C (R : Type) [CommRing R] {L : Type} [LieRing L] [LieAlgebra R L] (f : X → L)
    (l m : List X) : Prop :=
  LyndonWordBrackets.IsLyndon l → LyndonWordBrackets.IsLyndon m → l < m →
    ⁅LyndonWordBrackets.std f l, LyndonWordBrackets.std f m⁆ ∈ Submodule.span R (LyndonWordBrackets.std f '' T l m)

theorem app_le {a b c : List X} (h : b ≤ c) : a ++ b ≤ a ++ c := by
  rcases h.lt_or_eq with h | rfl
  · exact (List.append_left_lt h).le
  · exact le_rfl

omit [LinearOrder X] in
theorem finite_lists_mem_length_le (s : Set X) (hs : s.Finite) (N : ℕ) :
    {w : List X | (∀ x ∈ w, x ∈ s) ∧ w.length ≤ N}.Finite := by
  have : Finite s := hs.to_subtype
  refine ((List.finite_length_le s N).image (List.map Subtype.val)).subset ?_
  rintro w ⟨hw, hl⟩
  lift w to List s using hw
  exact ⟨w, by simpa using hl, rfl⟩

theorem span_lie_left {R : Type} [CommRing R] {L : Type} [LieRing L] [LieAlgebra R L]
    (a : L) {A B : Set L} (h : ∀ y ∈ A, ⁅a, y⁆ ∈ Submodule.span R B) :
    ∀ y ∈ Submodule.span R A, ⁅a, y⁆ ∈ Submodule.span R B := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx

variable {R : Type} [CommRing R] {L : Type} [LieRing L] [LieAlgebra R L] (f : X → L)

theorem main (hF : LyndonWordBrackets.FactSt) :
    ∀ N (l m : List X), l.length + m.length = N → C R f l m := by
  intro N
  refine Nat.strong_induction_on N ?_
  intro N IHo l0 m0 hN0
  let S0 : Set X := {x | x ∈ l0 ++ m0}
  have hS0 : S0.Finite := (l0 ++ m0).finite_toSet
  let W : Set (List X) := {w | (∀ x ∈ w, x ∈ S0) ∧ w.length ≤ N}
  have hW : W.WellFoundedOn (· < ·) := (finite_lists_mem_length_le S0 hS0 N).wellFoundedOn
  have key : ∀ m ∈ W, ∀ l : List X, (∀ x ∈ l ++ m, x ∈ S0) → l.length + m.length = N →
      C R f l m := by
    intro m hmW
    refine hW.induction (P := fun m => ∀ l : List X, (∀ x ∈ l ++ m, x ∈ S0) →
      l.length + m.length = N → C R f l m) hmW ?_
    intro m _ IHi l hS hN hl hm hlm
    have hl0 : 0 < l.length := List.length_pos_iff.mpr hl.1
    have hm0 : 0 < m.length := List.length_pos_iff.mpr hm.1
    by_cases hA : l.length = 1 ∨ m ≤ l.drop (LyndonWordBrackets.split l)
    · have hsp := LyndonStandardFactorisation.split_app hl hm hA
      have hmem : l ++ m ∈ T l m :=
        ⟨LyndonStandardFactorisation.isLyndon_append_of_lt hl hm hlm, by simp, le_rfl, LyndonPrefixOrder.app_lt_right hm hl.1 hlm, fun x hx => hx⟩
      refine Submodule.subset_span ⟨l ++ m, hmem, ?_⟩
      rw [LyndonStandardFactorisation.std_two f (l ++ m) (by simp; omega), hsp, List.take_left, List.drop_left]
    · have hA1 : l.length ≠ 1 := fun h => hA (Or.inl h)
      have hvm : l.drop (LyndonWordBrackets.split l) < m := lt_of_not_ge (fun h => hA (Or.inr h))
      have hl2 : 2 ≤ l.length := by omega
      obtain ⟨s1, s2, hu, hv, huv⟩ := hF X l hl hl2
      have hstd := LyndonStandardFactorisation.std_two f l hl2
      have hlv' : l < l.drop (LyndonWordBrackets.split l) := hl.2 _ s1 s2
      have hluv : l = l.take (LyndonWordBrackets.split l) ++ l.drop (LyndonWordBrackets.split l) := (List.take_append_drop _ l).symm
      have hmu : ∀ x ∈ l.take (LyndonWordBrackets.split l), x ∈ l := fun x hx => List.mem_of_mem_take hx
      have hmv : ∀ x ∈ l.drop (LyndonWordBrackets.split l), x ∈ l := fun x hx => List.mem_of_mem_drop hx
      have hul : l.take (LyndonWordBrackets.split l) ≤ l := LyndonPrefixOrder.pre_le (List.take_prefix _ l)
      generalize l.take (LyndonWordBrackets.split l) = u at hu huv hstd hluv hmu hul
      generalize l.drop (LyndonWordBrackets.split l) = v at hv huv hstd hluv hmv hvm hlv'
      have hlen : u.length + v.length = l.length := by rw [hluv]; simp
      have hu0 : 0 < u.length := List.length_pos_iff.mpr hu.1
      have hv0 : 0 < v.length := List.length_pos_iff.mpr hv.1
      have hum : u < m := lt_of_le_of_lt hul hlm
      have hlmv : l ++ m < v := by simpa using LyndonPrefixOrder.lt_of_len hlv' (by omega) m []
      have hvmm : v ++ m < m := LyndonPrefixOrder.app_lt_right hm hv.1 hvm
      have hlm_eq : l ++ m = u ++ (v ++ m) := by rw [hluv]; simp
      have memA : ∀ x, x ∈ u ∨ x ∈ v ∨ x ∈ m → x ∈ l ++ m := by
        intro x hx
        rw [hluv]; simp only [List.mem_append]; tauto
      have hvW : v ∈ W := ⟨fun x hx => hS x (memA x (Or.inr (Or.inl hx))), by omega⟩
      rw [hstd, lie_lie]
      refine sub_mem ?_ ?_
      · have h1 := IHo (v.length + m.length) (by omega) v m rfl hv hm hvm
        refine span_lie_left (LyndonWordBrackets.std f u) ?_ _ h1
        rintro _ ⟨w', ⟨hw1, hw2, hw3, hw4, hw5⟩, rfl⟩
        have huw : u < w' :=
          lt_of_lt_of_le huv (le_trans (LyndonPrefixOrder.pre_le (List.prefix_append v m)) hw3)
        have memw : ∀ x ∈ w', x ∈ l ++ m := by
          intro x hx
          have := hw5 x hx; simp only [List.mem_append] at this
          exact memA x (Or.inr this)
        have hw'W : w' ∈ W := ⟨fun x hx => hS x (memw x hx), by omega⟩
        have h2 := IHi w' hw'W hw4 u (by
          intro x hx; simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hS x (memA x (Or.inl hx))
          · exact hS x (memw x hx)) (by omega) hu hw1 huw
        refine Submodule.span_mono (Set.image_mono ?_) h2
        rintro n ⟨n1, n2, n3, n4, n5⟩
        refine ⟨n1, by omega, ?_, lt_trans n4 hw4, ?_⟩
        · rw [hlm_eq]; exact le_trans (app_le hw3) n3
        · intro x hx
          have := n5 x hx; simp only [List.mem_append] at this
          rcases this with h | h
          · exact memA x (Or.inl h)
          · exact memw x h
      · have h1 := IHo (u.length + m.length) (by omega) u m rfl hu hm hum
        refine span_lie_left (LyndonWordBrackets.std f v) ?_ _ h1
        rintro _ ⟨w', ⟨hw1, hw2, hw3, hw4, hw5⟩, rfl⟩
        have memw : ∀ x ∈ w', x ∈ l ++ m := by
          intro x hx
          have := hw5 x hx; simp only [List.mem_append] at this
          rcases this with h | h
          · exact memA x (Or.inl h)
          · exact memA x (Or.inr (Or.inr h))
        have hw'W : w' ∈ W := ⟨fun x hx => hS x (memw x hx), by omega⟩
        have hlw : l ++ m ≤ w' := by
          rw [hlm_eq]; exact le_trans (app_le hvmm.le) hw3
        rcases lt_trichotomy v w' with hc | rfl | hc
        · have h2 := IHi w' hw'W hw4 v (by
            intro x hx; simp only [List.mem_append] at hx
            rcases hx with hx | hx
            · exact hS x (memA x (Or.inr (Or.inl hx)))
            · exact hS x (memw x hx)) (by omega) hv hw1 hc
          refine Submodule.span_mono (Set.image_mono ?_) h2
          rintro n ⟨n1, n2, n3, n4, n5⟩
          refine ⟨n1, by omega, ?_, lt_trans n4 hw4, ?_⟩
          · exact le_trans hlmv.le (le_trans (LyndonPrefixOrder.pre_le (List.prefix_append v w')) n3)
          · intro x hx
            have := n5 x hx; simp only [List.mem_append] at this
            rcases this with h | h
            · exact memA x (Or.inr (Or.inl h))
            · exact memw x h
        · rw [lie_self]; exact Submodule.zero_mem _
        · have h2 := IHi v hvW hvm w' (by
            intro x hx; simp only [List.mem_append] at hx
            rcases hx with hx | hx
            · exact hS x (memw x hx)
            · exact hS x (memA x (Or.inr (Or.inl hx)))) (by omega) hw1 hv hc
          rw [← lie_skew]
          refine Submodule.neg_mem _ (Submodule.span_mono (Set.image_mono ?_) h2)
          rintro n ⟨n1, n2, n3, n4, n5⟩
          refine ⟨n1, by omega, ?_, lt_trans n4 hvm, ?_⟩
          · exact le_trans hlw (le_trans (LyndonPrefixOrder.pre_le (List.prefix_append w' v)) n3)
          · intro x hx
            have := n5 x hx; simp only [List.mem_append] at this
            rcases this with h | h
            · exact memw x h
            · exact memA x (Or.inr (Or.inl h))
  exact key m0 ⟨fun x hx => List.mem_append_right l0 hx, by omega⟩ l0 (fun x hx => hx) hN0

end LynKeyOf

theorem LyndonWordBrackets.keyOf (hF : LyndonWordBrackets.FactSt) : LyndonWordBrackets.KeySt := by
  intro R _ X _ L _ _ f l m hl hm hlm
  have h := LynKeyOf.main (R := R) f hF _ l m rfl hl hm hlm
  refine Submodule.span_mono (Set.image_mono ?_) h
  intro n hn; exact ⟨hn.1, hn.2.1⟩

end G
end PadicSections
