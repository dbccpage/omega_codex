import DitaTorus_Arithmetic

namespace DitaTorus
open Std Lean.Grind
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F]
  [OrderedRing F] [DecidableEq F]

theorem off_sound {b : Rect} {z : Pair F} (h : off b = true) (hz : b.Has z)
    (unit : z.normSq = ((1000000:Int):F)) : False :=
  Span.misses_sound h (Rect.norm_has hz) (by rw [unit]; exact ⟨Std.le_refl _,Std.le_refl _⟩)

theorem trim_sound {a b : Rect} {z : Pair F} (h : trimOK a b = true) (hz : a.Has z)
    (unit : z.normSq = ((1000000:Int):F)) : b.Has z := by
  simp only [trimOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hrl,hrh⟩,hil⟩,hih⟩ := h
  constructor <;> constructor
  · cases hrl with
    | inl o => exact Std.le_trans (castLe o) hz.1.1
    | inr m =>
      rcases Std.le_total (a := (b.re.lo:F)) (b := z.re) with c|c
      · exact c
      · exact False.elim (off_sound m ⟨⟨hz.1.1,c⟩,hz.2⟩ unit)
  · cases hrh with
    | inl o => exact Std.le_trans hz.1.2 (castLe o)
    | inr m =>
      rcases Std.le_total (a := z.re) (b := (b.re.hi:F)) with c|c
      · exact c
      · exact False.elim (off_sound m ⟨⟨c,hz.1.2⟩,hz.2⟩ unit)
  · cases hil with
    | inl o => exact Std.le_trans (castLe o) hz.2.1
    | inr m =>
      rcases Std.le_total (a := (b.im.lo:F)) (b := z.im) with c|c
      · exact c
      · exact False.elim (off_sound m ⟨hz.1,⟨hz.2.1,c⟩⟩ unit)
  · cases hih with
    | inl o => exact Std.le_trans hz.2.2 (castLe o)
    | inr m =>
      rcases Std.le_total (a := z.im) (b := (b.im.hi:F)) with c|c
      · exact c
      · exact False.elim (off_sound m ⟨hz.1,⟨c,hz.2.2⟩⟩ unit)

theorem halves_cover {p : Rect} (v : Bool) (k : Int) {z : Pair F} (hz : p.Has z) :
    (half p v false k).Has z ∨ (half p v true k).Has z := by
  cases v
  · rcases Std.le_total (a:=z.im) (b:=(k:F)) with h|h
    · exact .inl ⟨hz.1,hz.2.1,h⟩
    · exact .inr ⟨hz.1,h,hz.2.2⟩
  · rcases Std.le_total (a:=z.re) (b:=(k:F)) with h|h
    · exact .inl ⟨⟨hz.1.1,h⟩,hz.2⟩
    · exact .inr ⟨⟨h,hz.1.2⟩,hz.2⟩

theorem Arc.frame_good {a : Arc} (h : a.good = true) : a.frame.good = true := by
  cases a with
  | tip => exact h
  | fork => simp only [Arc.good,Bool.and_eq_true] at h; exact h.1.1.1.1

theorem frame_product {a : Arc} (ha : a.good = true) {p : Nat} (hp : p < 12) :
    a.frame.product p = (coeff p).times a.box := by
  have all := List.all_eq_true.mp (Arc.frame_good ha)
  exact of_decide_eq_true (all p (List.mem_range.mpr hp))

theorem phase_zero (j : Nat) : phase j 0 = 0 := by simp [phase]
theorem phase_lt (j k : Nat) : phase j k < 12 := Nat.mod_lt _ (by decide)

def fixedPoint : Pair F := ⟨((1000:Int):F),((0:Int):F)⟩
def total (c : Nat → Pair F) (v : Five (Pair F)) : Pair F :=
  ((((((c 0).times fixedPoint).plus ((c 1).times v.a)).plus ((c 2).times v.b)).plus
      ((c 3).times v.c)).plus ((c 4).times v.d)).plus ((c 5).times v.e)

def CoefficientBoxes (c : Nat → Nat → Pair F) : Prop :=
  ∀ j, j < 12 → ∀ k, k < 6 → (coeff (phase j k)).Has (c j k)
def UnitPhases (z : Five (Pair F)) : Prop := ∀ s, (z.get s).normSq = ((1000000:Int):F)
def Region (v : Five Arc) (z : Five (Pair F)) : Prop :=
  ∀ s, (v.get s).good = true ∧ (v.get s).box.Has (z.get s)
def Separated (c : Nat → Nat → Pair F) (z : Five (Pair F)) : Prop :=
  ∃ j, j < 12 ∧ ¬ (Span.mk gapLow gapHigh).Has (total (c j) z).normSq

theorem image_sound {c : Nat → Nat → Pair F} (hc : CoefficientBoxes c) {z v}
    (hv : Region v z) {j : Nat} (hj : j < 12) : (imageBox j v).Has (total (c j) z) := by
  have member (s : Slot) (i : Nat) (hi : i < 6) :
      ((v.get s).frame.product (phase j i)).Has ((c j i).times (z.get s)) := by
    rw [frame_product (hv s).1 (phase_lt j i)]
    exact Rect.times_has (hc j hj i hi) (hv s).2
  have h0 := hc j hj 0 (by decide)
  rw [phase_zero] at h0
  have hf : fixed.Has (fixedPoint (F:=F)) :=
    ⟨⟨Std.le_refl _, Std.le_refl _⟩,⟨Std.le_refl _,Std.le_refl _⟩⟩
  exact Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has
    (Rect.plus_has (Rect.times_has h0 hf) (member .a 1 (by decide)))
    (member .b 2 (by decide))) (member .c 3 (by decide))) (member .d 4 (by decide)))
    (member .e 5 (by decide))

private theorem put_region {z : Five (Pair F)} {v : Five Arc} (hv : Region v z)
    (s : Slot) {a : Arc} (ha : a.good=true ∧ a.box.Has (z.get s)) : Region (v.put s a) z := by
  intro k
  have aa := hv .a; have bb := hv .b; have cc := hv .c; have dd := hv .d; have ee := hv .e
  cases s <;> cases k <;> assumption

theorem split_region {v : Five Arc} {s f axis k a b} (h : v.get s = .fork f axis k a b)
    {z : Five (Pair F)} (hu : UnitPhases z) (hv : Region v z) :
    Region (v.put s a) z ∨ Region (v.put s b) z := by
  obtain ⟨good, inside⟩ := hv s
  rw [h] at good inside
  simp only [Arc.good,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨_,left⟩,right⟩,ga⟩,gb⟩ := good
  cases halves_cover axis k inside with
  | inl hl => exact .inl (put_region hv s ⟨ga,trim_sound left hl (hu s)⟩)
  | inr hr => exact .inr (put_region hv s ⟨gb,trim_sound right hr (hu s)⟩)

theorem check_sound (p : Plan) {v : Five Arc} {z : Five (Pair F)} {c}
    (hc : CoefficientBoxes c) (hu : UnitPhases z) (hv : Region v z)
    (hp : check p v = true) : Separated c z := by
  induction p generalizing v with
  | hit j =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact ⟨j,hp.1,Span.misses_sound hp.2 (Rect.norm_has (image_sound hc hv hp.1))⟩
  | split s l r ihl ihr =>
    cases e : v.get s with
    | tip => simp [check,e] at hp
    | fork f axis k a b =>
      simp only [check,e,Bool.and_eq_true] at hp
      cases split_region e hu hv with
      | inl hl => exact ihl hl hp.1
      | inr hr => exact ihr hr hp.2

theorem certified_sound {v : Five Arc} (proof : Certified v) {z : Five (Pair F)} {c}
    (hc : CoefficientBoxes c) (hu : UnitPhases z) (hv : Region v z) : Separated c z := by
  induction proof with
  | checked p hp => exact check_sound p hc hu hv hp
  | split s h _ _ ihl ihr =>
    cases split_region h hu hv with
    | inl hl => exact ihl hl
    | inr hr => exact ihr hr
end DitaTorus
