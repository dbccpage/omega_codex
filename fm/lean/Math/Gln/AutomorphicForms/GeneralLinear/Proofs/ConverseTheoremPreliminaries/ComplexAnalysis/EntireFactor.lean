import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireContinuationFactor
open GeneralLinearForms.ConverseTheoremPreliminaries

def w (x : ℕ × ℂ) : Multiset (ℤ × ℂ) := (Multiset.range (x.1 + 1)).map fun i : ℕ => ((x.1 : ℤ) - 2 * i, x.2)

lemma entireFactor_eq_bind (a : Multiset (ℕ × ℂ)) : weightMultiset a = a.bind w := rfl

lemma w_nodup (x : ℕ × ℂ) : (w x).Nodup := by
  refine (Multiset.nodup_range _).map fun i i' h => ?_
  simp only [Prod.mk.injEq, and_true] at h
  omega

lemma mem_w (x : ℕ × ℂ) (m : ℤ) (α : ℂ) :
    (m, α) ∈ w x ↔ x.2 = α ∧ ∃ i : ℕ, i ≤ x.1 ∧ (x.1 : ℤ) - 2 * i = m := by
  simp only [w, Multiset.mem_map, Multiset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, e, e'⟩
    exact ⟨e', i, by omega, e⟩
  · rintro ⟨e', i, hi, e⟩
    exact ⟨i, by omega, e, e'⟩

lemma key (x : ℕ × ℂ) (n : ℕ) (α : ℂ) :
    (Multiset.count ((n : ℤ), α) (w x) : ℤ) - Multiset.count ((n : ℤ) + 2, α) (w x)
      = if (n, α) = x then 1 else 0 := by
  obtain ⟨j, β⟩ := x
  rw [Multiset.count_eq_of_nodup (w_nodup _), Multiset.count_eq_of_nodup (w_nodup _)]
  simp only [mem_w, Prod.mk.injEq]
  by_cases hb : β = α
  · subst hb
    simp only [true_and, and_true]
    by_cases h2 : ∃ i : ℕ, i ≤ j ∧ (j : ℤ) - 2 * i = n + 2
    · have h1 : ∃ i : ℕ, i ≤ j ∧ (j : ℤ) - 2 * i = n := by
        obtain ⟨i, hi, e⟩ := h2
        exact ⟨i + 1, by omega, by push_cast; omega⟩
      have h3 : ¬ n = j := by
        obtain ⟨i, hi, e⟩ := h2
        omega
      rw [if_pos h1, if_pos h2, if_neg h3]; simp
    · by_cases h1 : ∃ i : ℕ, i ≤ j ∧ (j : ℤ) - 2 * i = n
      · have h3 : n = j := by
          obtain ⟨i, hi, e⟩ := h1
          by_contra hne
          exact h2 ⟨i - 1, by omega, by omega⟩
        rw [if_pos h1, if_neg h2, if_pos h3]; simp
      · have h3 : ¬ n = j := fun e => h1 ⟨0, by omega, by simp [e]⟩
        rw [if_neg h1, if_neg h2, if_neg h3]; simp
  · have hb' : ¬ α = β := fun e => hb e.symm
    simp [hb, hb']

lemma cnt (a : Multiset (ℕ × ℂ)) (n : ℕ) (α : ℂ) :
    (Multiset.count (n, α) a : ℤ)
      = Multiset.count ((n : ℤ), α) (weightMultiset a) - Multiset.count ((n : ℤ) + 2, α) (weightMultiset a) := by
  induction a using Multiset.induction_on with
  | empty => simp [weightMultiset]
  | cons x a ih =>
    have e : weightMultiset (x ::ₘ a) = w x + weightMultiset a := Multiset.cons_bind _ _ _
    have k := key x n α
    rw [e, Multiset.count_add, Multiset.count_add, Multiset.count_cons]
    push_cast
    rw [ih, ← k]
    ring

lemma inj : Function.Injective weightMultiset := by
  intro a b h
  refine Multiset.ext.2 fun x => ?_
  have h1 := cnt a x.1 x.2
  have h2 := cnt b x.1 x.2
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

lemma rmap {β : Type} (n : ℕ) (f : ℕ → β) :
    (Multiset.range n).map f = ∑ i ∈ Finset.range n, ({f i} : Multiset β) := by
  rw [← Multiset.bind_singleton]; rfl

lemma multiset_range_bind_eq_sum {β : Type} (n : ℕ) (f : ℕ → Multiset β) :
    (Multiset.range n).bind f = ∑ i ∈ Finset.range n, f i := rfl

lemma cg (j l : ℕ) (c : ℂ) :
    (∑ i ∈ Finset.range (min j l + 1), ∑ r ∈ Finset.range (j + l - 2 * i + 1),
        ({(((j + l - 2 * i : ℕ) : ℤ) - 2 * (r : ℕ), c)} : Multiset (ℤ × ℂ)))
      = ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (l + 1),
        ({((j : ℤ) - 2 * (p : ℕ) + ((l : ℤ) - 2 * (q : ℕ)), c)} : Multiset (ℤ × ℂ)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨x.1 + (x.1 + x.2 - l), x.1 + x.2 - (x.1 + (x.1 + x.2 - l))⟩)
    (fun x => ⟨x.1 - (x.1 + x.2 - l), x.1 + x.2 - (x.1 - (x.1 + x.2 - l))⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨p, q⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨i, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨p, q⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨i, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Multiset.singleton_inj, Prod.mk.injEq, and_true]
    omega

lemma cg1 (x y : ℕ × ℂ) :
    ((Multiset.range (min x.1 y.1 + 1)).map fun i => (x.1 + y.1 - 2 * i, x.2 * y.2)).bind w
      = (w x).bind fun x' => (w y).map fun y' => (x'.1 + y'.1, x'.2 * y'.2) := by
  simp only [w, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  simp only [rmap, multiset_range_bind_eq_sum]
  exact cg x.1 y.1 _

theorem main : WeightMultisetClebschGordan := by
  refine ⟨inj, fun a b => ?_⟩
  simp only [entireFactor_eq_bind, tF, Multiset.bind_assoc, Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => ?_
  rw [Multiset.bind_bind]
  exact Multiset.bind_congr fun y _ => cg1 x y

end GeneralLinearForms.Proofs₂.EntireContinuationFactor
