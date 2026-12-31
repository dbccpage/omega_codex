import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.IntermediateStatementsKey

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PadicSections
namespace G

open MonoidAlgebra in
theorem LyndonLeadingTerm.coeff_mul_ne {R : Type} [CommRing R] {X : Type}
    (a b : FreeAlgebra R X) (x : List X) (h : LyndonWordBrackets.coeff R (a * b) x ≠ 0) :
    ∃ p q : List X, p ++ q = x ∧ LyndonWordBrackets.coeff R a p ≠ 0 ∧ LyndonWordBrackets.coeff R b q ≠ 0 := by
  classical
  unfold LyndonWordBrackets.coeff at h ⊢
  rw [map_mul, coeff_mul] at h
  obtain ⟨m₁, hm₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨m₂, hm₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  by_cases he : m₁ * m₂ = FreeMonoid.ofList x
  · refine ⟨m₁.toList, m₂.toList, ?_, ?_, ?_⟩
    · rw [← FreeMonoid.toList_mul, he, FreeMonoid.toList_ofList]
    · simpa using Finsupp.mem_support_iff.1 hm₁
    · simpa using Finsupp.mem_support_iff.1 hm₂
  · simp [he] at h2

open MonoidAlgebra in
theorem LyndonLeadingTerm.coeff_mul_eq {R : Type} [CommRing R] {X : Type} (a b : FreeAlgebra R X)
    (p q : List X) (ha : ∀ y, LyndonWordBrackets.coeff R a y ≠ 0 → y.length = p.length) :
    LyndonWordBrackets.coeff R (a * b) (p ++ q) = LyndonWordBrackets.coeff R a p * LyndonWordBrackets.coeff R b q := by
  unfold LyndonWordBrackets.coeff at ha ⊢
  rw [map_mul, FreeMonoid.ofList_append]
  apply coeff_mul_mul_of_uniqueMul
  intro m₁ m₂ h1 _ he
  have l1 := ha m₁.toList (by simpa using Finsupp.mem_support_iff.1 h1)
  have e := congrArg FreeMonoid.toList he
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
    FreeMonoid.toList_ofList] at e
  obtain ⟨e1, e2⟩ := List.append_inj e l1
  exact ⟨by rw [← e1]; simp, by rw [← e2]; simp⟩

theorem LyndonLeadingTerm.coeff_sub {R : Type} [CommRing R] {X : Type} (a b : FreeAlgebra R X)
    (x : List X) : LyndonWordBrackets.coeff R (a - b) x = LyndonWordBrackets.coeff R a x - LyndonWordBrackets.coeff R b x := by
  unfold LyndonWordBrackets.coeff
  rw [map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]

theorem LyndonLeadingTerm.coeff_iota {R : Type} [CommRing R] {X : Type} (x : X) (y : List X) :
    (LyndonWordBrackets.coeff R (FreeAlgebra.ι R x) y ≠ 0 → y = [x]) ∧ LyndonWordBrackets.coeff R (FreeAlgebra.ι R x) [x] = 1 := by
  classical
  unfold LyndonWordBrackets.coeff
  have : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [this, MonoidAlgebra.coeff_single]
  refine ⟨fun h => ?_, ?_⟩
  · rw [Finsupp.single_apply] at h
    by_cases e : FreeMonoid.of x = FreeMonoid.ofList y
    · have := congrArg FreeMonoid.toList e
      simpa using this.symm
    · simp [e] at h
  · rw [Finsupp.single_apply, if_pos]; rfl


theorem LyndonLeadingTerm.lex_app {X : Type} [LinearOrder X] {s t : List X}
    (h : List.Lex (· < ·) s t) (hl : s.length = t.length) (v b : List X) :
    List.Lex (· < ·) (s ++ v) (t ++ b) := by
  induction h with
  | nil => simp at hl
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hl))
  | rel h' => exact List.Lex.rel h'

theorem LyndonLeadingTerm.le_app {X : Type} [LinearOrder X] {u a v b : List X} (h1 : u ≤ a)
    (hl : u.length = a.length) (h2 : v ≤ b) : u ++ v ≤ a ++ b := by
  rcases le_iff_lt_or_eq.1 h1 with h | rfl
  · exact le_of_lt (LyndonLeadingTerm.lex_app h hl v b)
  · rcases le_iff_lt_or_eq.1 h2 with h | rfl
    · exact le_of_lt (List.Lex.append_left _ h u)
    · exact le_rfl

theorem LyndonLeadingTerm.le_self_app {X : Type} [LinearOrder X] (v u : List X) : v ≤ v ++ u := by
  cases u with
  | nil => simp
  | cons c u =>
    apply le_of_lt
    show List.Lex (· < ·) v (v ++ c :: u)
    induction v with
    | nil => exact List.Lex.nil
    | cons d v ih => exact List.Lex.cons ih

def LyndonLeadingTerm.Good {R : Type} [CommRing R] {X : Type} [LinearOrder X] (a : FreeAlgebra R X)
    (w : List X) : Prop :=
  (∀ x, LyndonWordBrackets.coeff R a x ≠ 0 → x.length = w.length ∧ w ≤ x) ∧ LyndonWordBrackets.coeff R a w = 1

theorem LyndonLeadingTerm.main (hF : LyndonWordBrackets.FactSt) (R : Type) [CommRing R] (X : Type) [LinearOrder X] :
    ∀ (n : ℕ) (w : List X), LyndonWordBrackets.IsLyndon w → w.length ≤ n →
      LyndonLeadingTerm.Good (R := R) (LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n w) w
  | 0, w, hw, hn => absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)) hw.1
  | _ + 1, [], hw, _ => absurd rfl hw.1
  | _ + 1, [x], _, _ => by
    simp only [LyndonWordBrackets.standardBracketAux]
    refine ⟨fun y hy => ?_, (LyndonLeadingTerm.coeff_iota (R := R) x [x]).2⟩
    have := (LyndonLeadingTerm.coeff_iota (R := R) x y).1 hy
    subst this
    exact ⟨rfl, le_rfl⟩
  | n + 1, (c :: d :: l), hw, hn => by
    have hl : 2 ≤ (c :: d :: l).length := by simp
    obtain ⟨h0, h1, hu, hv, -⟩ := hF X _ hw hl
    have hwv := hw.2 _ h0 h1
    have key : LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) (n + 1) (c :: d :: l) =
        LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n ((c :: d :: l).take (LyndonWordBrackets.split (c :: d :: l))) *
          LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n ((c :: d :: l).drop (LyndonWordBrackets.split (c :: d :: l))) -
        LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n ((c :: d :: l).drop (LyndonWordBrackets.split (c :: d :: l))) *
          LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n ((c :: d :: l).take (LyndonWordBrackets.split (c :: d :: l))) := by
      rw [LyndonWordBrackets.standardBracketAux, Ring.lie_def]
    rw [key]
    generalize hwdef : (c :: d :: l) = w at *
    generalize hk : LyndonWordBrackets.split w = k at *
    have hlu : (w.take k).length = k := by simp; omega
    have hlv : (w.drop k).length = w.length - k := by simp
    have Gu := LyndonLeadingTerm.main hF R X n (w.take k) hu (by omega)
    have Gv := LyndonLeadingTerm.main hF R X n (w.drop k) hv (by omega)
    generalize LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n (w.take k) = A at *
    generalize LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι R) n (w.drop k) = B at *
    have hwuv : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
    have hlw : w.length = (w.take k).length + (w.drop k).length := by omega
    have P1 : ∀ x, LyndonWordBrackets.coeff R (A * B) x ≠ 0 → x.length = w.length ∧ w ≤ x := by
      intro x hx
      obtain ⟨p, q, rfl, hp, hq⟩ := LyndonLeadingTerm.coeff_mul_ne A B x hx
      obtain ⟨lp, up⟩ := Gu.1 p hp
      obtain ⟨lq, uq⟩ := Gv.1 q hq
      refine ⟨by rw [List.length_append, lp, lq]; omega, ?_⟩
      rw [hwuv]
      exact LyndonLeadingTerm.le_app up lp.symm uq
    have P2 : ∀ x, LyndonWordBrackets.coeff R (B * A) x ≠ 0 → x.length = w.length ∧ w < x := by
      intro x hx
      obtain ⟨p, q, rfl, hp, hq⟩ := LyndonLeadingTerm.coeff_mul_ne B A x hx
      obtain ⟨lp, up⟩ := Gv.1 p hp
      obtain ⟨lq, uq⟩ := Gu.1 q hq
      refine ⟨by rw [List.length_append, lp, lq]; omega, ?_⟩
      exact lt_of_lt_of_le hwv (le_trans (LyndonLeadingTerm.le_self_app _ (w.take k))
        (LyndonLeadingTerm.le_app up lp.symm uq))
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [LyndonLeadingTerm.coeff_sub] at hx
      by_cases h : LyndonWordBrackets.coeff R (A * B) x = 0
      · rw [h, zero_sub, neg_ne_zero] at hx
        exact (P2 x hx).imp id le_of_lt
      · exact P1 x h
    · rw [LyndonLeadingTerm.coeff_sub]
      have e2 : LyndonWordBrackets.coeff R (B * A) w = 0 := by
        by_contra h
        exact lt_irrefl w (P2 w h).2
      rw [e2, sub_zero]
      conv_lhs => rw [hwuv]
      rw [LyndonLeadingTerm.coeff_mul_eq A B _ _ (fun y hy => (Gu.1 y hy).1), Gu.2, Gv.2, mul_one]

theorem LyndonWordBrackets.leadOf (hF : LyndonWordBrackets.FactSt) : LyndonWordBrackets.LeadSt :=
  fun R _ X _ w hw => (LyndonLeadingTerm.main hF R X w.length w hw le_rfl).2

theorem LyndonWordBrackets.triOf (hF : LyndonWordBrackets.FactSt) : LyndonWordBrackets.TriSt :=
  fun R _ X _ w u hw h => ((LyndonLeadingTerm.main hF R X w.length w hw le_rfl).1 u h).2

end G
end PadicSections
