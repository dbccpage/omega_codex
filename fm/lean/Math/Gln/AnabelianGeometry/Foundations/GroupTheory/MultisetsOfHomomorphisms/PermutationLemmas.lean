import Mathlib

namespace PadicSections.G.FreeT2Aux

open scoped BigOperators

theorem exists_perm {α : Type*} {n : ℕ} (f g : Fin n → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  classical
  have e1 : ∀ (u : Fin n → α) (c : α), Fintype.card {i // u i = c}
      = Multiset.count c (Finset.univ.val.map u) := by
    intro u c
    rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  have hc : ∀ c, Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    intro c
    rw [e1 f, e1 g, h]
  refine ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ i).symm

theorem exists_enum {α : Type*} (M : Multiset α) :
    ∃ g : Fin (Multiset.card M) → α, M = Finset.univ.val.map g := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨Fin.elim0, by simp; exact Finset.univ_eq_empty⟩
  | cons a M ih =>
    obtain ⟨g, hg⟩ := ih
    have hc : Multiset.card (a ::ₘ M) = Multiset.card M + 1 := Multiset.card_cons a M
    refine ⟨fun i => (Fin.cons a g : Fin (Multiset.card M + 1) → α) (Fin.cast hc i), ?_⟩
    simp only [Fin.univ_val_map] at *
    conv_lhs => rw [hg]
    simp only [Multiset.cons_coe]
    congr 1
    apply List.ext_get
    · simp
    · intro k h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_cons]
      rcases k with _ | k
      · simp [Fin.cast]
      · simp [Fin.cast]
        rfl

theorem exists_enum' {α : Type*} {n : ℕ} (M : Multiset α) (h : Multiset.card M = n) :
    ∃ g : Fin n → α, M = Finset.univ.val.map g := by
  subst h
  exact exists_enum M

theorem perm_map {α : Type*} {n : ℕ} (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    Finset.univ.val.map (fun i => f (σ i)) = Finset.univ.val.map f :=
  by rw [show (fun i => f (σ i)) = f ∘ σ from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem fiber {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] (s : Finset α)
    (f : α → β) : ∃ b, s.card ≤ (s.filter (fun x => f x = b)).card * Fintype.card β := by
  by_contra hne
  push Not at hne
  have h1 : s.card = ∑ b : β, (s.filter (fun x => f x = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))
  have h2 : ∑ b : β, (s.filter (fun x => f x = b)).card * Fintype.card β
      < ∑ _b : β, s.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => hne b)
  rw [← Finset.sum_mul, ← h1, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  exact lt_irrefl _ (by rw [mul_comm] at h2; exact h2)

theorem two_mul_le (n : ℕ) : 2 * n ≤ n.factorial ^ 2 + 1 := by
  have h := Nat.self_le_factorial n
  have h2 : n * n ≤ n.factorial ^ 2 := by rw [sq]; exact Nat.mul_le_mul h h
  have h3 : 2 * n ≤ n * n + 1 := by
    rcases n with _ | n
    · simp
    · nlinarith
  omega

end PadicSections.G.FreeT2Aux
