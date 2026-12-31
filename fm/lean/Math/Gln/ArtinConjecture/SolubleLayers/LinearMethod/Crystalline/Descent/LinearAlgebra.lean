import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Defs
namespace ArtinSoluble.L.Crys.Desc
open Submodule Module
variable {C A Γ ν ι V : Type} [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A] [Fintype ι] [AddCommGroup V] [Module C V]

theorem coef_mem {v : ι → Γ → A} (li : LinearIndependent C fun a => red C (v a)) {c : ι → A} {I : Ideal A}
    (h : ∀ x, ∑ a, c a * v a x ∈ I) (a) : c a ∈ I := by
  refine le_of_le_smul_of_le_jacobson_bot (I := nilradical A) (fg_span (Set.finite_range c)) Ideal.radical_le_jacobson
    (span_le.2 ?_) (subset_span ⟨a, rfl⟩)
  rintro _ ⟨a, rfl⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ((I ⊔ nilradical A • span A (.range c)).restrictScalars C) _).1 fun l hl => ?_
  rw [mem_dualAnnihilator] at hl
  refine Fintype.linearIndependent_iff.1 li (fun a => l (c a)) (funext fun x => ?_) a
  rw [Pi.zero_apply, ← hl _ (mem_sup_left (h x)), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hl _ (mem_sup_right (smul_mem_smul (I := nilradical A) (r := algebraMap C A (IsJet.r (v a x)) - v a x)
    (IsJet.nil (C := C) _ (by simp)) (subset_span (R := A) (Set.mem_range_self (f := c) a))))
  rw [sub_smul, algebraMap_smul, map_sub, sub_eq_zero, map_smul] at this
  simpa [mul_comm] using this

theorem μ_mem (T : Stage C A ν) {v : ι → Γ → A} (li : LinearIndependent C fun a => red C (v a)) {f} (m : f ∈ span A (.range v))
    (h : ∀ x, f x ∈ T.I) : ∃ d : ι → C, ∀ x, T.μ (f x) = (∑ a, d a • red C (v a)) x := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun A).1 m
  have := coef_mem li (c := c) (I := T.I) (by simpa using h)
  exact ⟨fun a => T.μ (c a), fun x => by simp [mul_comm (c _), T.small _ (this _), mul_comm (T.μ _)]⟩

def next (T : Stage C A ν) : Ideal A where
  carrier := {x | x ∈ T.I ∧ T.μ x = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩
  smul_mem' c _ a := ⟨T.I.mul_mem_left c a.1, by simp [T.small _ a.1, a.2]⟩

theorem exists_through {n a : ℕ} {Z : Submodule C V} {b : Fin n → V} (li : LinearIndependent C b) (hb : ∀ l, b l ∈ Z) (lt : a < n)
    {k} (hk : k ∈ Z) (φ : Dual C V) (z : φ k = 0) :
    ∃ x : Fin a → V, LinearIndependent C x ∧ (∀ l, x l ∈ Z ∧ φ (x l) = 0) ∧ (a ≠ 0 → k ∈ span C (.range x)) := by
  induction a with
  | zero => exact ⟨0, linearIndependent_empty_type, by simp⟩
  | succ a ih =>
    obtain ⟨x, i, m, -⟩ := ih (by omega)
    suffices h : ∃ y ∉ span C (.range x), (y ∈ Z ∧ φ y = 0) ∧ k ∈ span C (insert y (.range x)) by
      obtain ⟨y, h1, h2, h3⟩ := h
      exact ⟨Fin.cons y x, linearIndependent_fin_cons.2 ⟨i, h1⟩, Fin.cases h2 m, fun _ => by rwa [Fin.range_cons]⟩
    by_cases c : k ∈ span C (.range x)
    swap
    · exact ⟨k, c, ⟨hk, z⟩, subset_span (Set.mem_insert ..)⟩
    obtain ⟨π, hπ⟩ := (Fintype.linearCombination C x).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 i.fintypeLinearCombination_injective)
    obtain ⟨d, hd, ne⟩ := exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := π.prod φ ∘ₗ Fintype.linearCombination C b) (by simpa using lt))
    obtain ⟨h1, h2⟩ : π (Fintype.linearCombination C b d) = 0 ∧ φ (Fintype.linearCombination C b d) = 0 := Prod.ext_iff.1 hd
    refine ⟨Fintype.linearCombination C b d, fun h => ?_, ⟨show ∑ l, d l • b l ∈ Z from sum_mem fun l _ => smul_mem _ _ (hb l), h2⟩, span_mono (Set.subset_insert ..) c⟩
    rw [← Fintype.range_linearCombination] at h
    obtain ⟨e, he⟩ := h
    obtain rfl : e = 0 := by rw [← h1, ← he]; exact (LinearMap.congr_fun hπ e).symm
    exact ne (li.fintypeLinearCombination_injective (by rw [← he, map_zero, map_zero]))

end ArtinSoluble.L.Crys.Desc
