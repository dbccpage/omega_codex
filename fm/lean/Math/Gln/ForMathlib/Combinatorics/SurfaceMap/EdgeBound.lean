import Gln.ForMathlib.Combinatorics.SurfaceMap.Basic
later_mathlib

open Finset
open Fintype (card)

namespace PlaneNet

variable {E V C : Type} {M : V → List (Dart E)} {γ : ℕ}

structure IsQuasimorphism {G : Type} [Group G] (φ : G → ℤ) (D : ℤ) : Prop where
  add_le : ∀ g h, φ g + φ h ≤ φ (g * h) + D
  inv : ∀ g, φ g⁻¹ = -φ g

namespace IsQuasimorphism

variable {G ι : Type} [Group G] {φ : G → ℤ} {D : ℤ} (hφ : IsQuasimorphism φ D)
include hφ

theorem le_mul_of_mem_commutators_pow (g : G) {c : G} (hc : c ∈ (commutators G ^ γ).1) :
    φ g ≤ φ (g * c) + 4 * γ * D := by
  induction γ generalizing c with
  | zero =>
    obtain rfl : c = 1 := hc
    simp
  | succ γ ih =>
    rw [pow_succ] at hc
    obtain ⟨c, hc, _, ⟨a, b, rfl⟩, rfl⟩ := hc
    have commutator : 0 ≤ φ (a * b * a⁻¹ * b⁻¹) + 3 * D := by
      linear_combination hφ.add_le a b + hφ.add_le (a * b) a⁻¹ + hφ.add_le (a * b * a⁻¹) b⁻¹ -
        hφ.inv a - hφ.inv b
    simp only [commutatorElement_def, ← mul_assoc g c]
    push_cast
    linear_combination ih hc + commutator + hφ.add_le (g * c) (a * b * a⁻¹ * b⁻¹)

theorem sum_le_of_mem_prod {s : Finset ι} {r : ι → G} {g : G}
    (hg : g ∈ (∏ i ∈ s, conjClass (r i)).1) : ∑ i ∈ s, φ (r i) ≤ φ g + 3 * #s * D := by
  induction s using cons_induction generalizing g with
  | empty =>
    obtain rfl : g = 1 := hg
    grind [hφ.inv 1, inv_one]
  | cons i s hi ih =>
    rw [prod_cons] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    obtain ⟨a, rfl⟩ := isConj_iff.1 hx
    have conjugate : φ (r i) ≤ φ (a * r i * a⁻¹) + 2 * D := by
      linear_combination hφ.add_le a (r i) + hφ.add_le (a * r i) a⁻¹ - hφ.inv a
    rw [sum_cons, card_cons]
    push_cast
    linear_combination ih hy + conjugate + hφ.add_le (a * r i * a⁻¹) y

end IsQuasimorphism

section Changes
open FreeGroup
variable [DecidableEq C]

def changes : List C → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0

theorem changes_append (l m : List C) :
    changes l + changes m ≤ changes (l ++ m) ∧ changes (l ++ m) ≤ changes l + changes m + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [changes]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> cases m <;> grind [changes]

theorem card_toFinset_le_changes (l : List C) : #l.toFinset ≤ changes l + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [List.toFinset_cons, card_insert_le a (b :: l).toFinset]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> simp_all

theorem changes_eq_zero {l : List C} {a} (same : ∀ b ∈ l, b = a) : changes l = 0 := by
  fun_induction changes l <;> simp_all

theorem exists_cancel {l m : List (Dart E)} (hl : IsReduced l) (hm : IsReduced m) :
    ∃ x y z, l = x ++ y ∧ m = invRev y ++ z ∧ IsReduced (x ++ z) := by
  induction m generalizing l with
  | nil => exact ⟨l, [], [], by simpa⟩
  | cons b m ih =>
    by_cases h : IsReduced (l ++ b :: m)
    · exact ⟨l, [], _, by simp, rfl, h⟩
    rcases l.eq_nil_or_concat' with rfl | ⟨l, a, rfl⟩
    · exact absurd hm h
    have cancels : ¬(a.1 = b.1 → a.2 = b.2) := fun ab =>
      h (List.isChain_append.2 ⟨hl, hm, by simpa using ab⟩)
    obtain ⟨x, y, z, rfl, rfl, reduced⟩ :=
      ih (hl.infix (List.prefix_append ..).isInfix) (hm.infix (List.suffix_cons ..).isInfix)
    refine ⟨x, y ++ [a], z, by simp, ?_, reduced⟩
    have partner : b = (a.1, !a.2) := Prod.ext (by tauto) (by grind)
    simp [invRev, partner]

variable [DecidableEq E] (colour : Dart E → C)

def surplus (g : FreeGroup E) : ℤ :=
  changes (g⁻¹.toWord.map colour) - changes (g.toWord.map colour)

theorem isQuasimorphism_surplus : IsQuasimorphism (surplus colour) 3 := by
  refine ⟨fun g h => ?_, by simp [surplus]⟩
  obtain ⟨x, y, z, hg, hh, reduced⟩ := exists_cancel g.isReduced_toWord h.isReduced_toWord
  have product : (g * h).toWord = x ++ z := by
    rw [← reduced.reduce_eq, ← toWord_mk, ← g.mk_toWord, ← h.mk_toWord, hg, hh]
    simp [← mul_mk, ← inv_mk, mul_assoc]
  let β (l : List (Dart E)) := changes (l.map colour)
  have lower (l m) : β l + β m ≤ β (l ++ m) := by simp [β, changes_append]
  have upper (l m) : β (l ++ m) ≤ β l + β m + 1 := by simp [β, changes_append]
  suffices β (invRev y ++ invRev x) + β (invRev z ++ y) + β (x ++ z) ≤
      β (x ++ y) + β (invRev y ++ z) + β (invRev z ++ invRev x) + 3 by
    simp only [surplus, toWord_inv, hg, hh, product, invRev_append, invRev_invRev]
    lia
  grw [upper, upper, upper, ← lower, ← lower, ← lower]
  lia

theorem card_colours_le_surplus {l : List (Dart E)} {own : C} (same : ∀ d ∈ l, colour d = own)
    (loopless : ∀ d ∈ l, d.flip ∉ l) :
    #(l.map (colour ·.flip)).toFinset ≤ surplus colour (mk l) + 1 := by
  have reduced : IsReduced l :=
    (List.pairwise_of_forall_mem_list fun a ha b hb edge => (Dart.eq_or_eq_flip edge).elim
      (congrArg _) fun eq => absurd (eq ▸ ha) (loopless b hb)).isChain
  have constant : changes (l.map colour) = 0 := changes_eq_zero (List.forall_mem_map.2 same)
  have partners := card_toFinset_le_changes ((invRev l).map colour)
  simp only [surplus, toWord_inv, toWord_mk, reduced.reduce_eq, constant]
  simpa [invRev, Function.comp_def, Dart.flip, ← Nat.cast_le (α := ℤ)] using partners

end Changes

variable [Fintype V] [Nonempty V] (hγ : GenusLE M γ) (once : (dartsOf M).Nodup)
include hγ once

open FreeGroup in
theorem GenusLE.card_le (loopless : ∀ v, ∀ d ∈ M v, d.flip ∉ M v) {U : Finset V}
    {T : Finset (V × V)}
    (hU : T ⊆ U ×ˢ U) (near : ∀ p ∈ T, ∃ d ∈ M p.1, d.flip ∈ M p.2) : #T ≤ 10 * #U + 12 * γ := by
  classical
  have apart := (nodup_dartsOf.1 once).2
  let Kept (a : E) := ∀ b, ∃ v ∈ U, (a, b) ∈ M v
  let W (v) := (M v).filter (Kept ·.1)
  have legs (d) (absent : ∀ v, d ∉ M v) : (if Kept d.1 then of d.1 else 1) = 1 :=
    if_neg fun kept => (kept d.2).elim fun v h => absent v h.2
  have empty (v) (hv : v ∉ U) : W v = [] :=
    List.filter_eq_nil_iff.2 fun d hd kept => by grind [of_decide_eq_true kept d.2]
  have null : 1 ≤ (∏ v ∈ U, conjClass (mk (W v))) * commutators _ ^ γ := by
    rw [prod_subset U.subset_univ (by simp +contextual [empty, ← one_eq_mk])]
    have word (l : List (Dart E)) : wordValue of l = mk l := lift_of_apply _
    have e (v) : wordValue (fun a => if Kept a then of a else 1) (M v) = mk (W v) :=
      (wordValue_ite Kept of _).trans (word _)
    simpa only [e] using hγ (fun a => if Kept a then of a else 1) legs
  let ends (v) := ((W v).map (vertexOf M ·.flip)).toFinset
  have seen : T ⊆ U.biUnion fun v => (ends v).image (v, ·) := fun p hp => by
    obtain ⟨d, here, there⟩ := near p hp
    obtain ⟨first, second⟩ := mem_product.1 (hU hp)
    have kept : Kept d.1 := fun b => by
      obtain rfl | rfl := b.eq_or_eq_not d.2
      · exact ⟨_, first, here⟩
      · exact ⟨_, second, there⟩
    refine mem_biUnion.2 ⟨p.1, first, mem_image_of_mem _ (a := p.2) ?_⟩
    simpa [ends, W, -Prod.exists] using ⟨d, ⟨here, kept⟩, vertexOf_eq once there⟩
  let φ := surplus (vertexOf M)
  have few (v) : #(ends v) ≤ φ (mk (W v)) + 1 :=
    card_colours_le_surplus _ (fun _ hd => vertexOf_eq once (List.mem_of_mem_filter hd))
      (by grind only [List.mem_filter])
  obtain ⟨g, hg, c, hc, product : g * c = 1⟩ := null rfl
  have conjugates : ∑ v ∈ U, φ (mk (W v)) ≤ φ g + 3 * #U * 3 :=
    (isQuasimorphism_surplus _).sum_le_of_mem_prod hg
  have commutators : φ g ≤ φ 1 + 4 * γ * 3 :=
    product ▸ (isQuasimorphism_surplus _).le_mul_of_mem_commutators_pow g hc
  have one : φ 1 = 0 := rfl
  zify
  calc (#T : ℤ) ≤ ∑ v ∈ U, (#(ends v) : ℤ) := by
        norm_cast
        grw [seen, card_biUnion_le, card_image_le]
    _ ≤ ∑ v ∈ U, φ (mk (W v)) + #U := by
        simpa [sum_add_distrib] using sum_le_sum fun v (_ : v ∈ U) => few v
    _ ≤ _ := by linear_combination conjugates + commutators + one

end PlaneNet
