import Mathlib

noncomputable section

namespace PadicSections
namespace G

def SumsOfProducts {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M) (β : T →+* M) : Set M :=
  {x | ∃ (n : ℕ) (b : Fin n → A) (y : Fin n → T), x = ∑ i, α (b i) * β (y i)}

theorem sumsOfProducts_mul_mem {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M) (β : T →+* M)
    {x x' : M} (hx : x ∈ SumsOfProducts α β) (hx' : x' ∈ SumsOfProducts α β) :
    x * x' ∈ SumsOfProducts α β := by
  obtain ⟨n, b, y, rfl⟩ := hx
  obtain ⟨m, b', y', rfl⟩ := hx'
  refine ⟨n * m, fun i => b (finProdFinEquiv.symm i).1 * b' (finProdFinEquiv.symm i).2,
    fun i => y (finProdFinEquiv.symm i).1 * y' (finProdFinEquiv.symm i).2, ?_⟩
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv finProdFinEquiv _ _ (fun p => ?_)
  simp only [Equiv.symm_apply_apply, map_mul]
  ring

theorem sumsOfProducts_add_mem {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M) (β : T →+* M)
    {x x' : M} (hx : x ∈ SumsOfProducts α β) (hx' : x' ∈ SumsOfProducts α β) :
    x + x' ∈ SumsOfProducts α β := by
  obtain ⟨n, b, y, rfl⟩ := hx
  obtain ⟨m, b', y', rfl⟩ := hx'
  exact ⟨n + m, Fin.append b b', Fin.append y y', by rw [Fin.sum_univ_add]; simp⟩

theorem sumsOfProducts_neg_mem {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M) (β : T →+* M)
    {x : M} (hx : x ∈ SumsOfProducts α β) : -x ∈ SumsOfProducts α β := by
  obtain ⟨n, b, y, rfl⟩ := hx
  exact ⟨n, fun i => - b i, y, by simp [Finset.sum_neg_distrib]⟩

theorem left_mem_sumsOfProducts {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M) (β : T →+* M)
    (a : A) : α a ∈ SumsOfProducts α β :=
  ⟨1, fun _ => a, fun _ => 1, by simp⟩

theorem right_mem_sumsOfProducts {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M) (β : T →+* M)
    (t : T) : β t ∈ SumsOfProducts α β :=
  ⟨1, fun _ => 1, fun _ => t, by simp⟩

theorem mem_sumsOfProducts_of_mem_closure {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M)
    (β : T →+* M) {x : M} (hx : x ∈ Subring.closure (Set.range α ∪ Set.range β)) :
    x ∈ SumsOfProducts α β := by
  induction hx using Subring.closure_induction with
  | mem x h =>
    rcases h with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · exact left_mem_sumsOfProducts α β a
    · exact right_mem_sumsOfProducts α β t
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | one => simpa using left_mem_sumsOfProducts α β 1
  | add _ _ _ _ h1 h2 => exact sumsOfProducts_add_mem α β h1 h2
  | neg _ _ h => exact sumsOfProducts_neg_mem α β h
  | mul _ _ _ _ h1 h2 => exact sumsOfProducts_mul_mem α β h1 h2

theorem exists_div_sumsOfProducts_eq {A T M : Type} [Field A] [Field T] [Field M] (α : A →+* M)
    (β : T →+* M) {x : M} (hx : x ∈ Subfield.closure (Set.range α ∪ Set.range β)) :
    ∃ r ∈ SumsOfProducts α β, ∃ s ∈ SumsOfProducts α β, r / s = x := by
  obtain ⟨r, hr, s, hs, e⟩ := Subfield.mem_closure_iff.1 hx
  exact ⟨r, mem_sumsOfProducts_of_mem_closure α β hr, s, mem_sumsOfProducts_of_mem_closure α β hs, e⟩

end G
end PadicSections
