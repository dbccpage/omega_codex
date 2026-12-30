import Mathlib.GroupTheory.Perm.Option
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open Equiv Finset Function

section euler
variable {U Q V : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]

abbrev T3 (U Q : Type) : Type := Unit ⊕ U ⊕ Q

theorem sum_perm_option {T M : Type} [Fintype T] [DecidableEq T] [AddCommMonoid M] (G : Perm (Option T) → M) :
    ∑ π, G π = ∑ σ : Perm T, G σ.optionCongr + ∑ t₀ : T, ∑ σ : Perm T, G (swap none (some t₀) * σ.optionCongr) := by
  rw [← (Equiv.Perm.decomposeOption (α := T)).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Equiv.Perm.decomposeOption_symm_apply, swap_self, Equiv.Perm.refl_mul]

variable (α : V → ℂ) (Bk : V → (U → V) → ℂ) (E : (Q → V) → ℂ)

def M3 (g : T3 U Q → V) : ℂ := Bk (g (.inl ())) (fun u => g (.inr (.inl u))) * E (fun j => g (.inr (.inr j)))

def SR (f : T3 U Q → V) : ℂ := ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * M3 Bk E (fun t => f (σ t))

def SlotInsertionSum (f : T3 U Q → V) (σ : Perm (T3 U Q)) (p : V) : ℂ :=
  ∑ s, α (f (σ s)) * M3 Bk E (update (fun t => f (σ t)) s p)

def OptionProductTerm (v : Option (T3 U Q) → V) : ℂ := α (v none) * M3 Bk E (fun t => v (some t))

def Tm (f : T3 U Q → V) (R : V) (σ : Perm (T3 U Q)) : ℂ :=
  α (f (σ (.inl ()))) * Bk R (fun u => f (σ (.inr (.inl u)))) * E (fun j => f (σ (.inr (.inr j))))

def UpdatedPermutationTerm (f : T3 U Q → V) (R : V) (u : U) (σ : Perm (T3 U Q)) : ℂ :=
  α (f (σ (.inr (.inl u)))) * Bk (f (σ (.inl ()))) (update (fun u' => f (σ (.inr (.inl u')))) u R) *
    E (fun j => f (σ (.inr (.inr j))))

theorem alt_zero (w : Option (T3 U Q) → V) (k : T3 U Q) (hw : ∀ o, w (swap none (some k) o) = w o) :
    ∑ π : Perm (Option (T3 U Q)), ((Perm.sign π : ℤ) : ℂ) * OptionProductTerm α Bk E (fun o => w (π o)) = 0 := by
  have hs : Perm.sign (swap (none : Option (T3 U Q)) (some k)) = -1 := Perm.sign_swap (by simp)
  have h := Equiv.sum_comp (Equiv.mulLeft (swap (none : Option (T3 U Q)) (some k))) (fun π : Perm (Option (T3 U Q)) =>
    ((Perm.sign π : ℤ) : ℂ) * OptionProductTerm α Bk E (fun o => w (π o)))
  simp only [Equiv.coe_mulLeft, Perm.sign_mul, hs, Perm.coe_mul, comp_apply, hw] at h
  push_cast at h
  simp only [neg_mul, one_mul, Finset.sum_neg_distrib] at h
  linear_combination -h / 2

theorem M3_inl (g : T3 U Q → V) (u₀ : Unit) (p : V) :
    M3 Bk E (update g (.inl u₀) p) = Bk p (fun u => g (.inr (.inl u))) * E (fun j => g (.inr (.inr j))) := by
  cases u₀; simp [M3, update_apply]

theorem M3_u (g : T3 U Q → V) (u : U) (p : V) :
    M3 Bk E (update g (.inr (.inl u)) p) =
      Bk (g (.inl ())) (update (fun u' => g (.inr (.inl u'))) u p) * E (fun j => g (.inr (.inr j))) := by
  simp only [M3]
  congr 2 <;> funext x <;> simp [update_apply]

theorem M3_q (g : T3 U Q → V) (j : Q) (p : V) :
    M3 Bk E (update g (.inr (.inr j)) p) =
      Bk (g (.inl ())) (fun u => g (.inr (.inl u))) * E (update (fun j' => g (.inr (.inr j'))) j p) := by
  simp only [M3]
  congr 2 <;> funext x <;> simp [update_apply]

theorem per_k (f : T3 U Q → V) (k : T3 U Q) :
    α (f k) * SR Bk E f = ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * SlotInsertionSum α Bk E f σ (f k) := by
  set w : Option (T3 U Q) → V := fun o => o.elim (f k) f with hwdef
  have hw : ∀ o, w (swap none (some k) o) = w o := by
    intro o
    rcases o with _ | t
    · simp [w]
    · by_cases ht : t = k
      · subst ht; simp [w]
      · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using ht)]
  have h0 := alt_zero α Bk E w k hw
  rw [sum_perm_option] at h0
  have hnone : ∑ σ : Perm (T3 U Q), ((Perm.sign (σ.optionCongr) : ℤ) : ℂ) *
      OptionProductTerm α Bk E (fun o => w (σ.optionCongr o)) = α (f k) * SR Bk E f := by
    rw [SR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.optionCongr_sign, OptionProductTerm, optionCongr_apply, Option.map_none, Option.map_some, w, Option.elim]
    ring
  have hsome : ∀ t₀ : T3 U Q, ∑ σ : Perm (T3 U Q), ((Perm.sign (swap none (some t₀) * σ.optionCongr) : ℤ) : ℂ) *
      OptionProductTerm α Bk E (fun o => w ((swap none (some t₀) * σ.optionCongr) o)) =
      -∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) *
        (α (f t₀) * M3 Bk E (fun t => if σ t = t₀ then f k else f (σ t))) := by
    intro t₀
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs : Perm.sign (swap (none : Option (T3 U Q)) (some t₀)) = -1 := Perm.sign_swap (by simp)
    rw [Perm.sign_mul, hs, Equiv.optionCongr_sign]
    have hv : (fun o => w ((swap none (some t₀) * σ.optionCongr) o)) =
        fun o => o.elim (f t₀) (fun t => if σ t = t₀ then f k else f (σ t)) := by
      funext o
      rcases o with _ | t
      · simp [w]
      · simp only [Perm.coe_mul, comp_apply, optionCongr_apply, Option.map_some, Option.elim]
        by_cases ht : σ t = t₀
        · rw [ht, swap_apply_right, if_pos rfl]; rfl
        · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using ht), if_neg ht]; rfl
    rw [hv]
    simp only [OptionProductTerm, Option.elim]
    push_cast; ring
  have hW : ∀ σ : Perm (T3 U Q), ∑ t₀, ((Perm.sign σ : ℤ) : ℂ) *
      (α (f t₀) * M3 Bk E (fun t => if σ t = t₀ then f k else f (σ t))) =
      ((Perm.sign σ : ℤ) : ℂ) * SlotInsertionSum α Bk E f σ (f k) := by
    intro σ
    rw [← Finset.mul_sum, SlotInsertionSum, ← Equiv.sum_comp σ]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    funext t
    simp only [update_apply, σ.injective.eq_iff]
  have h1 : ∑ t₀ : T3 U Q, ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) *
      (α (f t₀) * M3 Bk E (fun t => if σ t = t₀ then f k else f (σ t))) =
      ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * SlotInsertionSum α Bk E f σ (f k) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ => hW σ
  rw [hnone, Finset.sum_congr rfl fun t₀ _ => hsome t₀, Finset.sum_neg_distrib, h1] at h0
  linear_combination h0

theorem sum_Y (f : T3 U Q → V) (R : V) (u : U)
    (hsw : ∀ y₀ y₁ yU u, Bk y₀ (update yU u y₁) = -Bk y₁ (update yU u y₀)) :
    ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * UpdatedPermutationTerm α Bk E f R u σ =
      ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * Tm α Bk E f R σ := by
  have hs : Perm.sign (swap (.inl () : T3 U Q) (.inr (.inl u))) = -1 := Perm.sign_swap (by simp)
  rw [← Equiv.sum_comp (Equiv.mulRight (swap (.inl () : T3 U Q) (.inr (.inl u))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, Perm.sign_mul, hs, UpdatedPermutationTerm, Tm, Perm.coe_mul, comp_apply]
  have e1 : swap (.inl () : T3 U Q) (.inr (.inl u)) (.inr (.inl u)) = .inl () := swap_apply_right _ _
  have e2 : swap (.inl () : T3 U Q) (.inr (.inl u)) (.inl ()) = .inr (.inl u) := swap_apply_left _ _
  have e3 : ∀ j : Q, swap (.inl () : T3 U Q) (.inr (.inl u)) (.inr (.inr j)) = .inr (.inr j) :=
    fun j => swap_apply_of_ne_of_ne (by simp) (by simp)
  have e4 : update (fun u' => f (σ (swap (.inl () : T3 U Q) (.inr (.inl u)) (.inr (.inl u'))))) u R =
      update (fun u' => f (σ (.inr (.inl u')))) u R := by
    funext u'
    by_cases h : u' = u
    · subst h; simp
    · simp only [update_apply, h, if_false]
      rw [swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
  have e5 : update (fun u' => f (σ (.inr (.inl u')))) u (f (σ (.inr (.inl u)))) = fun u' => f (σ (.inr (.inl u'))) := by
    funext u'
    by_cases h : u' = u
    · subst h; simp
    · simp [update_apply, h]
  rw [e1, e2, e4]
  simp only [e3]
  rw [hsw (f (σ (.inr (.inl u)))) R, e5]
  push_cast; ring

theorem euler (f : T3 U Q → V) (ρ : T3 U Q → ℂ) (R : V)
    (hα : α R = ∑ k, ρ k * α (f k))
    (hB0 : ∀ yU, Bk R yU = ∑ k, ρ k * Bk (f k) yU)
    (hBu : ∀ y₀ yU u, Bk y₀ (update yU u R) = ∑ k, ρ k * Bk y₀ (update yU u (f k)))
    (hE : ∀ g j, ∑ k, ρ k * E (update g j (f k)) = 0)
    (hsw : ∀ y₀ y₁ yU u, Bk y₀ (update yU u y₁) = -Bk y₁ (update yU u y₀)) :
    ((Fintype.card U + 1 : ℕ) : ℂ) * ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * Tm α Bk E f R σ =
      α R * SR Bk E f := by
  have h1 : α R * SR Bk E f = ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * ∑ k, ρ k * SlotInsertionSum α Bk E f σ (f k) := by
    rw [hα, Finset.sum_mul]
    simp_rw [mul_assoc, per_k α Bk E f, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : ∀ σ : Perm (T3 U Q), ∑ k, ρ k * SlotInsertionSum α Bk E f σ (f k) = Tm α Bk E f R σ + ∑ u, UpdatedPermutationTerm α Bk E f R u σ := by
    intro σ
    set g : T3 U Q → V := fun t => f (σ t) with hg
    have e : ∀ k, SlotInsertionSum α Bk E f σ (f k) = α (g (.inl ())) * (Bk (f k) (fun u => g (.inr (.inl u))) * E (fun j => g (.inr (.inr j)))) +
        ((∑ u, α (g (.inr (.inl u))) * (Bk (g (.inl ())) (update (fun u' => g (.inr (.inl u'))) u (f k)) *
          E (fun j => g (.inr (.inr j))))) +
        ∑ j, α (g (.inr (.inr j))) * (Bk (g (.inl ())) (fun u => g (.inr (.inl u))) *
          E (update (fun j' => g (.inr (.inr j'))) j (f k)))) := by
      intro k
      rw [SlotInsertionSum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [M3_inl, M3_u, M3_q]
      rfl
    have hA : ∑ k, ρ k * (α (g (.inl ())) * (Bk (f k) (fun u => g (.inr (.inl u))) * E (fun j => g (.inr (.inr j))))) =
        Tm α Bk E f R σ := by
      rw [Tm, hB0]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hB : ∑ k, ρ k * ∑ u, α (g (.inr (.inl u))) * (Bk (g (.inl ())) (update (fun u' => g (.inr (.inl u'))) u (f k)) *
          E (fun j => g (.inr (.inr j)))) = ∑ u, UpdatedPermutationTerm α Bk E f R u σ := by
      simp only [UpdatedPermutationTerm, hBu, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have hC : ∑ k, ρ k * ∑ j, α (g (.inr (.inr j))) * (Bk (g (.inl ())) (fun u => g (.inr (.inl u))) *
          E (update (fun j' => g (.inr (.inr j'))) j (f k))) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := hE (fun j' => g (.inr (.inr j'))) j
      calc _ = α (g (.inr (.inr j))) * Bk (g (.inl ())) (fun u => g (.inr (.inl u))) *
            ∑ k, ρ k * E (update (fun j' => g (.inr (.inr j'))) j (f k)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
        _ = 0 := by rw [h, mul_zero]
    simp only [e, mul_add, Finset.sum_add_distrib]
    rw [hA, hB, hC, add_zero]
  have h3 : ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * ∑ u, UpdatedPermutationTerm α Bk E f R u σ =
      (Fintype.card U : ℂ) * ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * Tm α Bk E f R σ := by
    calc _ = ∑ u, ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * UpdatedPermutationTerm α Bk E f R u σ := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ _u : U, ∑ σ : Perm (T3 U Q), ((Perm.sign σ : ℤ) : ℂ) * Tm α Bk E f R σ :=
          Finset.sum_congr rfl fun u _ => sum_Y α Bk E f R u hsw
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h1]
  simp only [h2, mul_add, Finset.sum_add_distrib]
  rw [h3]
  push_cast; ring

end euler
end ArtinGaloisProofs.RayFormEdgeVectors
