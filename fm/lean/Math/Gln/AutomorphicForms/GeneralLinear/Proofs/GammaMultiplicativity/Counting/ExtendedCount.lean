import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaExtendedCount
open GeneralLinearForms.GammaMultiplicativity

theorem one {A : Type} [Group A] (x : A × ℂ) (s : ℂ) (hx : x.2 ≠ 0) : (([(x.1, (1 : ℂ))] : List (A × ℂ)).count (1, s / x.2) : ℤ) = ([x] : List (A × ℂ)).count (1, s) := by
  have h : ((x.1, (1 : ℂ)) = ((1 : A), s / x.2)) ↔ x = ((1 : A), s) := by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      refine Prod.ext h1 ?_
      show x.2 = s
      field_simp at h2
      exact h2
    · intro h
      rw [h] at hx ⊢
      simp only at hx ⊢
      rw [div_self hx]
  rw [List.count_singleton, List.count_singleton]
  by_cases hh : x = ((1 : A), s)
  · simp [hh, h.2 hh] <;> simp_all
  · have : ¬ ((x.1, (1 : ℂ)) = ((1 : A), s / x.2)) := fun e => hh (h.1 e)
    simp [hh, this]

theorem main : PairMultiplicityDifferenceSum := by
  intro A _ L t Q hL hQ
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := hL x (List.mem_cons_self)
    rw [List.map_cons, List.sum_cons, ih fun y hy => hL y (List.mem_cons_of_mem _ hy), one x t hx]
    have e : t / x.2 / Q = (t / Q) / x.2 := by field_simp
    rw [e, one x (t / Q) hx]
    have c1 : ∀ p : A × ℂ, ((x :: L).count p : ℤ) = ([x] : List (A × ℂ)).count p + L.count p := by
      intro p
      have : x :: L = [x] ++ L := rfl
      rw [this, List.count_append]; push_cast; rfl
    rw [c1, c1]; ring

end GeneralLinearForms.Proofs₂.GammaExtendedCount
