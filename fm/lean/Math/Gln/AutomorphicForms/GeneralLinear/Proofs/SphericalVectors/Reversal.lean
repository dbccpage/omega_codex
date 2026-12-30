import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue

open Polynomial Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalVectorReversal
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SphericalVectors

variable {n : ℕ}

def IncreasingIndexPairs₂ (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

theorem pairs (f : Fin n → Fin n → ℂ) : ∏ i : Fin n, ∏ j : Fin n with i < j, f i j = ∏ p ∈ IncreasingIndexPairs₂ n, f p.1 p.2 := by
  unfold IncreasingIndexPairs₂
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_filter]

theorem swap_lt_swap_of_adjacent {a b i j : Fin n} (hab : a.val + 1 = b.val) (hij : i < j) (hne : (i, j) ≠ (a, b)) :
    Equiv.swap a b i < Equiv.swap a b j ∧ (Equiv.swap a b i, Equiv.swap a b j) ≠ (a, b) := by
  have hne' : ¬ (i.val = a.val ∧ j.val = b.val) := by
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
  have hij' : i.val < j.val := hij
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def, ne_eq, Prod.mk.injEq]
  split_ifs <;> constructor <;> omega

theorem rest (Q : ℂ) (β : Fin n → ℂ) {a b : Fin n} (hab : a.val + 1 = b.val) :
    ∏ p ∈ (IncreasingIndexPairs₂ n).erase (a, b), (1 - (β ∘ Equiv.swap a b) p.2 / (Q * (β ∘ Equiv.swap a b) p.1))
      = ∏ p ∈ (IncreasingIndexPairs₂ n).erase (a, b), (1 - β p.2 / (Q * β p.1)) := by
  have key : ∀ p ∈ (IncreasingIndexPairs₂ n).erase (a, b), (Equiv.swap a b p.1, Equiv.swap a b p.2) ∈ (IncreasingIndexPairs₂ n).erase (a, b) := by
    intro p hp
    rw [Finset.mem_erase, IncreasingIndexPairs₂, Finset.mem_filter] at hp
    have := swap_lt_swap_of_adjacent hab hp.2.2 hp.1
    rw [Finset.mem_erase, IncreasingIndexPairs₂, Finset.mem_filter]
    exact ⟨this.2, Finset.mem_univ _, this.1⟩
  apply Finset.prod_nbij' (fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2)) (fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2)) key key
  · intro p _; simp
  · intro p _; simp
  · intro p _; rfl

theorem mul_comp_swap_eq_of_adjacent (Q : ℂ) (Ω : (Fin n → ℂ) → ℂ) (h : TorusSwapFunctionalEquation Q Ω) (β : Fin n → ℂ) (hβ : β ∈ Tor n) {a b : Fin n} (hab : a.val + 1 = b.val) :
    Ω (β ∘ Equiv.swap a b) * NegativeRootProduct Q (β ∘ Equiv.swap a b) = Ω β * NegativeRootProduct Q β := by
  have hm : (a, b) ∈ IncreasingIndexPairs₂ n := by
    rw [IncreasingIndexPairs₂, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Fin.lt_def.2 (by show a.val < b.val; omega)⟩
  unfold NegativeRootProduct
  rw [pairs (fun i j => 1 - (β ∘ Equiv.swap a b) j / (Q * (β ∘ Equiv.swap a b) i)), pairs (fun i j => 1 - β j / (Q * β i)),
    ← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _ _ hm, rest Q β hab]
  have := h β hβ a b hab
  simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right] at this ⊢
  linear_combination (∏ p ∈ (IncreasingIndexPairs₂ n).erase (a, b), (1 - β p.2 / (Q * β p.1))) * this

theorem rev_eq (Q : ℂ) (β : Fin n → ℂ) : NegativeRootProduct Q (β ∘ Fin.rev) = PositiveRootProduct Q β := by
  unfold NegativeRootProduct PositiveRootProduct
  rw [pairs (fun i j => 1 - (β ∘ Fin.rev) j / (Q * (β ∘ Fin.rev) i)), pairs (fun i j => 1 - β i / (Q * β j))]
  have key : ∀ p ∈ IncreasingIndexPairs₂ n, (Fin.rev p.2, Fin.rev p.1) ∈ IncreasingIndexPairs₂ n := by
    intro p hp
    rw [IncreasingIndexPairs₂, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, Fin.rev_lt_rev.2 hp.2⟩
  apply Finset.prod_nbij' (fun p => (Fin.rev p.2, Fin.rev p.1)) (fun p => (Fin.rev p.2, Fin.rev p.1)) key key
  · intro p _; simp
  · intro p _; simp
  · intro p _; rfl

theorem tor_comp (β : Fin n → ℂ) (hβ : β ∈ Tor n) (σ : Equiv.Perm (Fin n)) : β ∘ σ ∈ Tor n := by
  intro i
  exact hβ (σ i)

theorem phi_all (Q : ℂ) (Ω : (Fin n → ℂ) → ℂ) (h : TorusSwapFunctionalEquation Q Ω) (σ : Equiv.Perm (Fin n)) :
    ∀ β ∈ Tor n, Ω (β ∘ σ) * NegativeRootProduct Q (β ∘ σ) = Ω β * NegativeRootProduct Q β := by
  cases n with
  | zero =>
    intro β _
    rw [Subsingleton.elim (β ∘ σ) β]
  | succ m =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro β hβ
      exact mul_comp_swap_eq_of_adjacent Q Ω h β hβ (by simp)
    | one => intro β _; rfl
    | mul x y _ _ hx hy =>
      intro β hβ
      have := hy (β ∘ x) (tor_comp β hβ x)
      rw [← hx β hβ, ← this]
      rfl

theorem main : St_rev := by
  intro n Q Ω h β hβ
  rw [← rev_eq, ← phi_all Q Ω h Fin.revPerm β hβ]
  rfl

end GeneralLinearForms.Proofs₂.SphericalVectorReversal
