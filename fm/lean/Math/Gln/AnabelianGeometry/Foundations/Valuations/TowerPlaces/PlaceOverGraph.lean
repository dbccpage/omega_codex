import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.BasisExpansion

noncomputable section

namespace PadicSections
namespace G

section
variable {k A T M : Type} [Field k] [Field A] [Field T] [Field M] [Algebra k A]

def IsTensorEvalRep (α : A →+* M) (io : T →+* M) (xi : T →+* A) (x : M) (a : A) : Prop :=
  ∃ (n : ℕ) (b : Fin n → A) (y : Fin n → T), x = ∑ i, α (b i) * io (y i) ∧
    a = ∑ i, b i * xi (y i)

variable {α : A →+* M} {io : T →+* M} {xi : T →+* A}

theorem isTensorEvalRep_add {x x' : M} {a a' : A} (h : IsTensorEvalRep α io xi x a)
    (h' : IsTensorEvalRep α io xi x' a') : IsTensorEvalRep α io xi (x + x') (a + a') := by
  obtain ⟨n, b, y, rfl, rfl⟩ := h
  obtain ⟨m, b', y', rfl, rfl⟩ := h'
  exact ⟨n + m, Fin.append b b', Fin.append y y', by rw [Fin.sum_univ_add]; simp,
    by rw [Fin.sum_univ_add]; simp⟩

theorem isTensorEvalRep_neg {x : M} {a : A} (h : IsTensorEvalRep α io xi x a) :
    IsTensorEvalRep α io xi (-x) (-a) := by
  obtain ⟨n, b, y, rfl, rfl⟩ := h
  exact ⟨n, fun i => - b i, y, by simp [Finset.sum_neg_distrib],
    by simp [Finset.sum_neg_distrib]⟩

theorem isTensorEvalRep_mul {x x' : M} {a a' : A} (h : IsTensorEvalRep α io xi x a)
    (h' : IsTensorEvalRep α io xi x' a') : IsTensorEvalRep α io xi (x * x') (a * a') := by
  obtain ⟨n, b, y, rfl, rfl⟩ := h
  obtain ⟨m, b', y', rfl, rfl⟩ := h'
  refine ⟨n * m, fun i => b (finProdFinEquiv.symm i).1 * b' (finProdFinEquiv.symm i).2,
    fun i => y (finProdFinEquiv.symm i).1 * y' (finProdFinEquiv.symm i).2, ?_, ?_⟩
  · rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv finProdFinEquiv _ _ (fun p => ?_)
    simp only [Equiv.symm_apply_apply, map_mul]
    ring
  · rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv finProdFinEquiv _ _ (fun p => ?_)
    simp only [Equiv.symm_apply_apply, map_mul]
    ring

theorem isTensorEvalRep_a (a : A) : IsTensorEvalRep α io xi (α a) a :=
  ⟨1, fun _ => a, fun _ => 1, by simp, by simp⟩

theorem isTensorEvalRep_io (y : T) : IsTensorEvalRep α io xi (io y) (xi y) :=
  ⟨1, fun _ => 1, fun _ => y, by simp, by simp⟩

theorem isTensorEvalRep_closure {x : M} (hx : x ∈ Subring.closure (Set.range α ∪ Set.range io)) :
    ∃ a, IsTensorEvalRep α io xi x a := by
  induction hx using Subring.closure_induction with
  | mem x h =>
    rcases h with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨a, isTensorEvalRep_a a⟩
    · exact ⟨xi t, isTensorEvalRep_io t⟩
  | zero => exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp, by simp⟩
  | one => exact ⟨1, by simpa using isTensorEvalRep_a (α := α) (io := io) (xi := xi) 1⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1; obtain ⟨a', ha'⟩ := h2; exact ⟨_, isTensorEvalRep_add ha ha'⟩
  | neg _ _ h => obtain ⟨a, ha⟩ := h; exact ⟨_, isTensorEvalRep_neg ha⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1; obtain ⟨a', ha'⟩ := h2; exact ⟨_, isTensorEvalRep_mul ha ha'⟩

variable (κ : k →+* T) (hκ : ∀ c, α (algebraMap k A c) = io (κ c))
  (hxi : ∀ c, xi (κ c) = algebraMap k A c)
  (hD : ∀ (m : ℕ) (e : Fin m → A), LinearIndependent k e → ∀ z : Fin m → T,
    ∑ j, α (e j) * io (z j) = 0 → ∀ j, z j = 0)
include hκ hxi hD

theorem isTensorEvalRep_zero {a : A} (h : IsTensorEvalRep α io xi 0 a) : a = 0 := by
  obtain ⟨n, b, y, h0, rfl⟩ := h
  obtain ⟨m, e, c, he, hb⟩ := exists_linearIndependent_expansion (k := k) b
  rw [sum_mul_eq_sum_of_expansion α io κ hκ b y e c hb] at h0
  have hz := hD m e he _ h0.symm
  calc ∑ i, b i * xi (y i) = ∑ j, e j * xi (∑ i, κ (c i j) * y i) := by
        simp only [hb, Finset.sum_mul, map_sum, map_mul, hxi, Finset.mul_sum, Algebra.smul_def]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [hz]

theorem isTensorEvalRep_uniq {x : M} {a a' : A} (h : IsTensorEvalRep α io xi x a)
    (h' : IsTensorEvalRep α io xi x a') : a = a' := by
  have := isTensorEvalRep_add h (isTensorEvalRep_neg h')
  rw [add_neg_cancel] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact isTensorEvalRep_zero κ hκ hxi hD this)

theorem exists_valuationSubring_sub_lt_one : ∃ B : ValuationSubring M, (∀ a, α a ∈ B) ∧
    ∀ y, B.valuation (io y - α (xi y)) < 1 := by
  let R1 : Subring M := Subring.closure (Set.range α ∪ Set.range io)
  let I : Ideal R1 :=
    { carrier := {r | IsTensorEvalRep α io xi (r : M) 0}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩
      add_mem' := fun {r s} hr hs => by
        have := isTensorEvalRep_add hr hs
        rw [add_zero] at this
        exact this
      smul_mem' := fun c {r} hr => by
        obtain ⟨a, ha⟩ := isTensorEvalRep_closure (α := α) (io := io) (xi := xi) c.2
        have := isTensorEvalRep_mul ha hr
        rw [mul_zero] at this
        exact this }
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : R1) ∈ I := h ▸ Submodule.mem_top
    have h1' : IsTensorEvalRep α io xi (1 : M) 0 := h1
    have h2 : IsTensorEvalRep α io xi (1 : M) 1 := by simpa using isTensorEvalRep_a (α := α) (io := io) (xi := xi) 1
    exact zero_ne_one (isTensorEvalRep_uniq κ hκ hxi hD h1' h2)
  obtain ⟨B, hR1B, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨B, fun a => hR1B (Subring.subset_closure (Or.inl ⟨a, rfl⟩)), fun y => ?_⟩
  have hmem : io y - α (xi y) ∈ R1 :=
    R1.sub_mem (Subring.subset_closure (Or.inr ⟨y, rfl⟩))
      (Subring.subset_closure (Or.inl ⟨xi y, rfl⟩))
  have hrep : IsTensorEvalRep α io xi (io y - α (xi y)) 0 := by
    have := isTensorEvalRep_add (isTensorEvalRep_io (α := α) (xi := xi) y)
      (isTensorEvalRep_neg (isTensorEvalRep_a (io := io) (xi := xi) (xi y)))
    rw [add_neg_cancel, ← sub_eq_add_neg] at this
    exact this
  have := hIB ⟨⟨_, hmem⟩, hrep, rfl⟩
  exact (B.mem_nonunits_iff).1 this
end

end G
end PadicSections
