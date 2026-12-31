import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Magnus
open Relation Filter

theorem exists_walk {α : Type} {r : α → α → Prop} (refl : ∀ v, r v v)
    (connected : ∀ v w, ReflTransGen r v w) (s : Finset α) (v : α) :
    ∃ l : ℕ → α, l 0 = v ∧ (∀ j, r (l j) (l (j + 1))) ∧ ∀ w ∈ s, ∃ j, l j = w := by
  induction s using Finset.cons_induction generalizing v with
  | empty => exact ⟨fun _ => v, rfl, fun _ => refl v, by simp⟩
  | cons w s _ ih =>
    induction connected v w using ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨l, h0, hl, hs⟩ := ih w
      exact ⟨l, h0, hl, (Finset.forall_mem_cons _ _).2 ⟨⟨0, h0⟩, hs⟩⟩
    | @head v u h _ ih =>
      obtain ⟨l, rfl, hl, hs⟩ := ih
      exact ⟨fun j => j.casesOn v l, rfl, fun j => j.casesOn h hl,
        fun u hu => (hs u hu).imp' Nat.succ fun _ => id⟩

variable {k : Type} [Field k] {g : ℕ}

def cup : LinearMap.BilinForm k (Fin g ⊕ Fin g → k) :=
  ∑ i, (.linMulLin (.proj (.inl i)) (.proj (.inr i)) - .linMulLin (.proj (.inr i)) (.proj (.inl i)))

theorem cup_apply (l m : Fin g ⊕ Fin g → k) :
    cup l m = ∑ i, (l (.inl i) * m (.inr i) - l (.inr i) * m (.inl i)) := by
  simp [cup]

theorem cup_self (l : Fin g ⊕ Fin g → k) : cup l l = 0 := by simp [cup_apply, mul_comm]

theorem cup_swap (l m : Fin g ⊕ Fin g → k) : cup l m = -cup m l := by simp [cup_apply, mul_comm]

theorem exists_dual (x : Fin g ⊕ Fin g → k) : ∃ u, ∀ l, cup l u = l ⬝ᵥ x :=
  ⟨Sum.elim (-x ∘ .inr) (x ∘ .inl), fun l => by simp [cup_apply, dotProduct, Finset.sum_add_distrib]⟩

theorem cup_surjective {l : Fin g ⊕ Fin g → k} (hl : l ≠ 0) : Function.Surjective (cup l) := by
  intro t
  obtain ⟨i, hi : l i ≠ 0⟩ := Function.ne_iff.1 hl
  obtain ⟨u, hu⟩ := exists_dual (Pi.single i ((l i)⁻¹ * t))
  exact ⟨u, by simp [hu, hi]⟩

variable {x : Fin g ⊕ Fin g → k}

theorem exists_hyperbolic_pair (hg : 2 ≤ g) (hx : x ≠ 0) :
    ∃ w w', w ⬝ᵥ x = 0 ∧ w' ⬝ᵥ x = 0 ∧ cup w w' = 1 := by
  obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 hx
  have := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨j, hj⟩ := exists_ne (i.elim id id)
  let w (s) : Fin g ⊕ Fin g → k := Pi.single s 1 - Pi.single i (x s / x i)
  refine ⟨w (.inl j), w (.inr j), by simp [w, hi], by simp [w, hi], ?_⟩
  simp only [w, map_sub, LinearMap.sub_apply]
  obtain i | i := i <;> replace hj : j ≠ i := hj <;> simp [cup_apply, Pi.single_apply, hj, hj.symm]

theorem orthogonal_connected (hg : 2 ≤ g) (hx : x ≠ 0) (l l' : {l // l ⬝ᵥ x = 1}) :
    ReflTransGen (fun l l' => cup l.1 l'.1 = 0) l l' := by
  obtain ⟨w, w', hw, hw', h, hl, hl'⟩ :
      ∃ w w', w ⬝ᵥ x = 0 ∧ w' ⬝ᵥ x = 0 ∧ cup w w' = 1 ∧ cup l.1 w = 0 ∧ cup l'.1 w' = 0 := by
    obtain ⟨w, w', hw, hw', h⟩ := exists_hyperbolic_pair hg hx
    obtain ⟨u, hu⟩ := exists_dual x
    have h0 := (hu u).symm.trans (cup_self u)
    exact ⟨w - cup l.1 w • u, w' - cup l'.1 w' • u,
      by simp [cup_swap u w', hu, hw, hw', h, h0, l.2, l'.2]⟩
  obtain ⟨m, hm, hwm⟩ : ∃ m : {l // l ⬝ᵥ x = 1}, cup m.1 l'.1 = 0 ∧ cup w m.1 = 1 :=
    ⟨⟨l'.1 + (1 - cup w l'.1) • w', by simp [hw', l'.2]⟩, by simp [cup_self, cup_swap w', hl', h]⟩
  exact .tail (.head (b := ⟨l.1 - cup l.1 m.1 • w, by simp [hw, l.2]⟩) (by simp [cup_self, hl])
    (.single (by simp [hwm]))) hm

theorem exists_smul_eq (hx : x ≠ 0) {y : Fin g ⊕ Fin g → k} (h : ∀ l, l ⬝ᵥ x = 1 → l ⬝ᵥ y ≠ 0) :
    ∃ c : k, c • x = y := by
  obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 hx
  refine ⟨y i / x i, funext fun j => ?_⟩
  obtain e | e := eq_or_ne (y i * x j - y j * x i) 0
  · simp [div_mul_eq_mul_div, sub_eq_zero.1 e, hi]
  · refine (h ((y i * x j - y j * x i)⁻¹ • (Pi.single j (y i) - Pi.single i (y j))) ?_ ?_).elim
    · simp [e]
    · simp [mul_comm]

theorem exists_chain [Finite k] (hg : 2 ≤ g) (hx : x ≠ 0) :
    ∃ l : ℕ → Fin g ⊕ Fin g → k, (∀ j, l j ⬝ᵥ x = 1) ∧ (∀ j, cup (l j) (l (j + 1)) = 0) ∧
      ∀ᶠ d in atTop, ∀ y, ∏ j ∈ Finset.range d, l j ⬝ᵥ y ≠ 0 → ∃ c : k, c • x = y := by
  obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 hx
  have := Fintype.ofFinite {l // l ⬝ᵥ x = 1}
  obtain ⟨l, -, hl, visits⟩ := exists_walk (fun _ => cup_self _) (orthogonal_connected hg hx) .univ
    ⟨Pi.single i (x i)⁻¹, by simp [hi]⟩
  choose j hj using fun m => visits m (Finset.mem_univ m)
  refine ⟨fun j => l j, fun j => (l j).2, hl, ?_⟩
  filter_upwards [eventually_all.2 fun m => eventually_gt_atTop (j m)] with d hd y hy
  refine exists_smul_eq hx fun m hm => ?_
  simpa [hj] using Finset.prod_ne_zero_iff.1 hy _ (Finset.mem_range.2 (hd ⟨m, hm⟩))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Magnus
