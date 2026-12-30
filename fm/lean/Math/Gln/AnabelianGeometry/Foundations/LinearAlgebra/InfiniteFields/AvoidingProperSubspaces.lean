import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMemberStatements

namespace PadicSections
namespace G

theorem exists_mem_avoiding_insert_subspace {k M : Type} [Field k] [Infinite k] [AddCommGroup M] [Module k M]
    {W : Submodule k M} {ι : Type} (s : Finset ι) (U : ι → Submodule k M) (a : ι)
    (w : M) (hw : w ∈ W) (hws : ∀ j ∈ s, w ∉ U j) (ha : ¬ W ≤ U a) :
    ∃ w' ∈ W, (∀ j ∈ s, w' ∉ U j) ∧ w' ∉ U a := by
  classical
  by_cases hwa : w ∉ U a
  · exact ⟨w, hw, hws, hwa⟩
  push Not at hwa
  obtain ⟨u, huW, hua⟩ := SetLike.not_le_iff_exists.1 ha
  have hsub : ∀ j ∈ s, {c : k | w + c • u ∈ U j}.Subsingleton := by
    intro j hj c hc c' hc'
    by_contra hne
    have h1 : (c - c') • u ∈ U j := by
      have := (U j).sub_mem hc hc'
      simpa [sub_smul] using this
    have h2 : u ∈ U j := by
      have := (U j).smul_mem (c - c')⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
    have h3 : w ∈ U j := by
      have := (U j).sub_mem hc ((U j).smul_mem c h2)
      simpa using this
    exact hws j hj h3
  have hfin : (⋃ j ∈ s, {c : k | w + c • u ∈ U j}).Finite :=
    Set.Finite.biUnion s.finite_toSet fun j hj => (hsub j hj).finite
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 hfin.toFinset)
  rw [Finset.mem_insert, not_or, Set.Finite.mem_toFinset, Set.mem_iUnion₂, not_exists] at hc
  refine ⟨w + c • u, W.add_mem hw (W.smul_mem c huW), fun j hj h => hc.2 j ⟨hj, h⟩, ?_⟩
  intro h
  have h1 : c • u ∈ U a := by simpa using (U a).sub_mem h hwa
  have h2 := (U a).smul_mem c⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc.1, one_smul] at h2
  exact hua h2

theorem subspace_not_finite_union_holds : SubspaceNotFiniteUnion := by
  classical
  intro k M _ _ _ _ W ι s U hs
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | insert a s has ih =>
    obtain ⟨w, hw, hws⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨w', hw', hs', ha⟩ := exists_mem_avoiding_insert_subspace s U a w hw hws (hs a (Finset.mem_insert_self a s))
    refine ⟨w', hw', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ha
    · exact hs' j hj

theorem eval_aeval_line_eq_eval {k : Type} [Field k] {N : ℕ} (Φ : MvPolynomial (Fin N) k) (x₀ x₁ : Fin N → k)
    (c : k) : Polynomial.eval c (MvPolynomial.aeval
      (fun i => Polynomial.C (x₀ i) + Polynomial.C (x₁ i) * Polynomial.X) Φ) =
      MvPolynomial.eval (x₀ + c • x₁) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem finite_zeros_on_line_holds : FiniteZerosOnLine := by
  intro k _ N Φ x₀ x₁ h0
  set P := MvPolynomial.aeval
    (fun i => Polynomial.C (x₀ i) + Polynomial.C (x₁ i) * Polynomial.X) Φ
  have hP : P ≠ 0 := by
    intro h
    apply h0
    have : Polynomial.eval 0 P = _ := eval_aeval_line_eq_eval Φ x₀ x₁ 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact this.symm
  have hf := Polynomial.finite_setOfPred_isRoot hP
  refine hf.subset fun c hc => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def] at hc ⊢
  rw [eval_aeval_line_eq_eval]; exact hc

end G
end PadicSections
