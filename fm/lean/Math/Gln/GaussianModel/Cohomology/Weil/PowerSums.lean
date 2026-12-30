import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

namespace GaussianCohomology.Weil

open Polynomial
open scoped Classical

def powerSum (s : Multiset ℂ) (r : ℕ) : ℂ := (s.map (· ^ r)).sum

variable {s t : Multiset ℂ} {α : ℂ} {r : ℕ}

@[simp] theorem powerSum_zero : powerSum 0 r = 0 := rfl

@[simp] theorem powerSum_cons : powerSum (α ::ₘ s) r = α ^ r + powerSum s r := by simp [powerSum]

@[simp] theorem powerSum_add : powerSum (s + t) r = powerSum s r + powerSum t r := by simp [powerSum]

theorem powerSum_map (τ : ℂ ≃+* ℂ) : powerSum (s.map τ) r = τ (powerSum s r) := by simp [powerSum, map_multiset_sum]

theorem exists_isolate (t : Multiset ℂ) (α : ℂ) :
    ∃ (n : ℕ) (c : ℕ → ℂ), ∀ s ⊆ t, ∀ r, s.count α * α ^ r = ∑ i ∈ .range n, powerSum s (i + r) * c i := by
  let L := Lagrange.basis (insert α t.toFinset) id α
  refine ⟨L.natDegree + 1, L.coeff, fun s h r => ?_⟩
  induction s using Multiset.induction with
  | empty => simp
  | cons β s ih =>
    rw [Multiset.cons_subset] at h
    have : ∑ i ∈ .range (L.natDegree + 1), β ^ (i + r) * L.coeff i = L.eval (id β) * β ^ r := by
      rw [eval_eq_sum_range, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [id]; ring
    simp only [powerSum_cons, add_mul, Finset.sum_add_distrib, ← ih h.2, this]
    obtain rfl | n := eq_or_ne α β
    · rw [Lagrange.eval_basis_self (Set.injOn_id _) (by simp)]; simp; ring
    · rw [Lagrange.eval_basis_of_ne n (by simp [h.1])]; simp [n]

theorem eq_of_powerSum (h : ∀ r, powerSum s r = powerSum t r) : s = t := Multiset.ext' fun α => by
  obtain ⟨n, c, e⟩ := exists_isolate (s + t) α
  have := e s Multiset.subset_add_left 0
  simp only [h, ← e t Multiset.subset_add_right 0] at this
  simpa using this

structure Counts (s t : Multiset ℂ) : Prop where
  disjoint : ∀ α ∈ s, α ∉ t
  int (r : ℕ) : ∃ n : ℤ, powerSum s r - powerSum t r = n

namespace Counts

variable (h : Counts s t)
include h

theorem symm : Counts t s := ⟨fun α a b => h.disjoint α b a, fun r => let ⟨n, e⟩ := h.int r; ⟨-n, by simp [← e]⟩⟩

theorem map_eq (τ : ℂ ≃+* ℂ) : s.map τ = s := by
  have e : s.map τ + t = s + t.map τ := eq_of_powerSum fun r => by
    obtain ⟨n, e⟩ := h.int r
    have := congr(τ $e)
    simp only [powerSum_add, powerSum_map, map_sub, map_intCast] at this ⊢
    linear_combination this - e
  refine (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun α => ?_) (by simp)).symm
  by_cases m : α ∈ s
  · have := congr(($e).count α)
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.2 (h.disjoint α m)] at this
    omega
  · simp [m]

theorem isIntegral (m : α ∈ s) : IsIntegral ℤ α := by
  obtain ⟨n, c, e⟩ := exists_isolate (s + t) α
  choose N hN using h.int
  have : (s.count α : ℂ) ≠ 0 := by simpa
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin ℤ {α}) ?_ α (Algebra.self_mem_adjoin_singleton ℤ α)
  refine (Submodule.fg_span ((Finset.range n).finite_toSet.image fun i => c i / s.count α)).of_le ?_
  rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
  rintro _ ⟨r, rfl⟩
  have : α ^ r = ∑ i ∈ .range n, N (i + r) • (c i / s.count α) := by
    simp only [zsmul_eq_mul, ← hN, ← mul_div_assoc, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, ← e s Multiset.subset_add_left,
      ← e t Multiset.subset_add_right]
    simp [h.disjoint α m, this]
  exact Set.mem_of_eq_of_mem this (sum_mem fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, m, rfl⟩))

end Counts

theorem exists_int (i : IsIntegral ℤ α) (h : ∀ τ : ℂ ≃+* ℂ, τ α = α) : ∃ a : ℤ, α = a := by
  have q : IsIntegral ℚ α := i.tower_top
  obtain ⟨x, rfl⟩ : α ∈ (⊥ : Subalgebra ℚ ℂ) := by
    by_contra n
    obtain ⟨y, ne, c⟩ := (notMem_iff_exists_ne_and_isConjRoot (minpoly.irreducible q).separable (IsAlgClosed.splits _)).1 n
    obtain ⟨τ, e⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_automorphism_root ((isConjRoot_iff_mem_minpoly_aroots q).1 c)
    exact ne (h τ ▸ e)
  exact i.exists_int_iff_exists_rat.1 ⟨x, rfl⟩

theorem exists_monic (i : ∀ α ∈ s, IsIntegral ℤ α) (h : ∀ τ : ℂ ≃+* ℂ, s.map τ = s) : ∃ P : ℤ[X], P.Monic ∧ P.aroots ℂ = s := by
  have a : (s.map (X - C ·)).prod ∈ liftsRing (integralClosure ℤ ℂ).val.toRingHom :=
    multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun α m => ⟨X - C ⟨α, i α m⟩, by simp⟩)
  have b : (s.map (X - C ·)).prod ∈ lifts (algebraMap ℤ ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨c, e⟩ := (lifts_iff_coeff_lifts _).1 a n
    refine (exists_int (e ▸ c.2) fun τ => ?_).imp fun _ => Eq.symm
    conv_rhs => rw [← h τ]
    rw [← τ.coe_toRingHom, ← coeff_map, Polynomial.map_multiset_prod]
    simp
  obtain ⟨P, e, -, m⟩ := lifts_and_degree_eq_and_monic b (monic_multisetProd_X_sub_C s)
  exact ⟨P, m, by rw [aroots_def, e, roots_multiset_prod_X_sub_C]⟩

theorem Counts.exists_polynomials (h : Counts s t) {q : ℝ} (q1 : 1 < q) {n : ℕ} (hs : ∀ α ∈ s, ∃ j < n, Even j ∧ ‖α‖ ^ 2 = q ^ j)
    (ht : ∀ α ∈ t, ∃ j < n, Odd j ∧ ‖α‖ ^ 2 = q ^ j) (pure : ∀ α ∈ s + t, ∀ τ : ℂ ≃+* ℂ, ‖τ α‖ = ‖α‖) :
    ∃ P : ℕ → ℤ[X], (∀ j, (P j).Monic ∧ ∀ α ∈ (P j).aroots ℂ, ‖α‖ ^ 2 = q ^ j) ∧
      ∀ r, powerSum s r - powerSum t r = ∑ j ∈ .range n, (-1) ^ j * powerSum ((P j).aroots ℂ) r := by
  choose P m e using fun j : ℕ => exists_monic (s := (s + t).filter (‖·‖ ^ 2 = q ^ j))
    (fun α m => (Multiset.mem_add.1 (Multiset.mem_of_mem_filter m)).elim h.isIntegral h.symm.isIntegral) fun τ => by
      conv_rhs => rw [← h.map_eq τ, ← h.symm.map_eq τ, ← Multiset.map_add, Multiset.filter_map]
      exact congrArg _ (Multiset.filter_congr fun α m => by simp [pure α m])
  refine ⟨P, fun j => ⟨m j, fun α m => by rw [e, Multiset.mem_filter] at m; exact m.2⟩, fun r => ?_⟩
  have key (s : Multiset ℂ) (c : ℂ) (h : ∀ α ∈ s, ∃ j < n, (-1) ^ j = c ∧ ‖α‖ ^ 2 = q ^ j) :
      ∑ j ∈ .range n, (-1) ^ j * powerSum (s.filter (‖·‖ ^ 2 = q ^ j)) r = c * powerSum s r := by
    induction s using Multiset.induction with
    | empty => simp
    | cons α s ih =>
      obtain ⟨⟨j, l, rfl, e⟩, h⟩ := Multiset.forall_mem_cons.1 h
      simp only [Multiset.filter_cons, powerSum_add, powerSum_cons, mul_add, Finset.sum_add_distrib, ih h, e,
        (pow_right_strictMono₀ q1).injective.eq_iff, apply_ite (powerSum · r)]
      simp [l, powerSum]
  simp only [e, Multiset.filter_add, powerSum_add, mul_add, Finset.sum_add_distrib]
  rw [key s 1 fun α m => (hs α m).imp fun _ h => ⟨h.1, h.2.1.neg_one_pow, h.2.2⟩,
    key t (-1) fun α m => (ht α m).imp fun _ h => ⟨h.1, h.2.1.neg_one_pow, h.2.2⟩]
  ring

end GaussianCohomology.Weil
