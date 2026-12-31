import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.Bounds

noncomputable section
namespace FiniteCoverTheory.Converse.Directions
open Entropy Finset Function

variable {Ω ι β : Type} [DecidableEq ι] {S : Finset ι} {k : Ω → ι → ℤ} {a : Ω → β} {η δ : ℝ}

def hide (S : Finset ι) (k : Ω → ι → ℤ) (x : Ω) (p : ι) : ℤ := if p ∈ S then 0 else k x p

@[simp] theorem hide_eq_iff {x y} : hide S k x = hide S k y ↔ ∀ p ∉ S, k x p = k y p :=
  funext_iff.trans (forall_congr' fun p => by by_cases h : p ∈ S <;> simp [hide, h])

variable [Fintype Ω] [Fintype ι]

theorem ent_hide_le (S : Finset ι) (k : Ω → ι → ℤ) : ent (hide S k) ≤ ∑ p ∈ Sᶜ, ent (k · p) := by
  refine (ent_pi_le _).trans_eq ?_
  rw [← sum_compl_add_sum S, sum_eq_zero (s := S) fun p h => by simp [hide, h], add_zero]
  exact sum_congr rfl fun p h => by simp [hide, mem_compl.1 h]

structure Chart (a : Ω → β) (k : Ω → ι → ℤ) (η : ℝ) : Prop where
  count : ent a + ∑ p, ent (k · p) ≤ ent (id : Ω → Ω) + η
  full : given id (fun x => (a x, k x)) ≤ η

structure BlindNegFlagPairingRules (ψ : ∀ {α : Type}, (Ω → α) → ℝ) (η δ : ℝ) : Prop where
  zero : ψ id = 0
  congr {α β : Type} {k : Ω → α} {k' : Ω → β} : (∀ x y, k x = k y ↔ k' x = k' y) → ψ k = ψ k'
  both {α β κ : Type} {k : Ω → α} {k' : Ω → β} {k₀ : Ω → κ} : Modular k k' k₀ id η → ψ k + ψ k' - δ ≤ ψ k₀
  less {α β κ : Type} {k : Ω → α} {k' : Ω → β} {k₁ : Ω → κ} : Modular k k' (fun _ => ()) k₁ η → ψ k' - 2 * δ ≤ ψ k₁

theorem given_le_of_factors {α : Type} {k : Ω → α} (p : 0 ≤ η) (h : ∀ x y, a x = a y → k x = k y) : given k a ≤ η :=
  (given_eq_zero.2 h).trans_le p

namespace BlindNegFlagPairingRules
variable {ψ : ∀ {α : Type}, (Ω → α) → ℝ} (B : BlindNegFlagPairingRules ψ η δ)
include B

theorem le_pair (c : Chart a k η) (h : ∀ p ∈ S, -δ ≤ ψ fun x => (a x, hide {p} k x)) :
    -(2 * #S + 2) * δ ≤ ψ fun x => (a x, hide S k x) := by
  have pos : 0 ≤ η := (given_nonneg ..).trans c.full
  induction S using Finset.induction with
  | empty =>
    have := B.less (k := fun _ => ()) (k' := id) (k₁ := fun x => (a x, hide ∅ k x)) ⟨given_le_of_factors pos (by simp),
      given_le_of_factors pos (by simp), given_le_of_factors pos (by simp),
      (given_mono (by simp) fun x y => by simp [funext_iff (f := k x)]).trans c.full, by
        have := ent_le_add (k := id) (k' := fun x => (a x, k x))
        have e : hide ∅ k = k := by ext; simp [hide]
        simp only [ent_const, e]; linarith [c.full]⟩
    simpa [B.zero] using this
  | insert p S n ih =>
    have := B.both (k := fun x => (a x, hide {p} k x)) (k' := fun x => (a x, hide S k x)) (k₀ := fun x => (a x, hide (insert p S) k x))
      ⟨given_le_of_factors pos (by simp +contextual), given_le_of_factors pos (by simp +contextual),
      (given_mono (by simp) fun x y => by simp [funext_iff (f := k x)]; grind).trans c.full, given_le_of_factors pos (by simp), by
        have e : ent (fun x => (a x, hide S k x)) ≤ ent (fun x => (k x p, a x, hide (insert p S) k x)) :=
          ent_mono fun x y => by simp; grind
        have := sum_compl_add_sum {p} fun p => ent (k · p)
        rw [sum_singleton] at this
        linarith [e.trans (ent_pair_le ..), ent_pair_le (k := a) (k' := hide {p} k), ent_hide_le {p} k, c.count]⟩
    rw [card_insert_of_notMem n]; push_cast
    linarith [h p (by simp), ih fun q m => h q (by simp [m])]

theorem le_hide (c : Chart a k η) (S) : (ψ fun x => (a x, hide S k x)) + ψ k - δ ≤ ψ (hide S k) :=
  have pos : 0 ≤ η := (given_nonneg ..).trans c.full
  B.both ⟨given_le_of_factors pos (by simp +contextual), given_le_of_factors pos (by simp +contextual),
    (given_mono (by simp) fun x y => by simp +contextual).trans c.full, given_le_of_factors pos (by simp),
    by linarith [ent_pair_le (k := a) (k' := hide S k), ent_pi_le k, c.count]⟩

theorem hide_le (f : k.FactorsThrough a) (full : given a k ≤ η) (count : ∑ p, ent (k · p) ≤ ent a + η) (S) :
    ψ (hide S k) - 2 * δ ≤ ψ a :=
  have pos : 0 ≤ η := (given_nonneg ..).trans full
  B.less (k := hide Sᶜ k) ⟨given_le_of_factors pos (by simp), given_le_of_factors pos (by simp),
    (given_mono (by simp) fun x y => by simp [funext_iff (f := k x)]; grind).trans full,
    given_le_of_factors pos fun x y e => by simp [f e], by
      have := ent_hide_le Sᶜ k
      rw [compl_compl] at this
      rw [ent_const]; linarith [ent_hide_le S k, sum_compl_add_sum S fun p => ent (k · p)]⟩

end BlindNegFlagPairingRules
end FiniteCoverTheory.Converse.Directions
