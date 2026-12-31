import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module Module.End Polynomial LinearMap Function

theorem isNilpotent_of_trace_pow_eq_zero_of_isAlgClosed {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V)
    (h : ∀ j : ℕ, trace K V (T ^ (j + 1)) = 0) : IsNilpotent T := by
  have hy0 : ∀ y ∈ Algebra.adjoin K {T}, trace K V (T * y) = 0 := by
    intro y hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, rfl⟩ := hy
    change trace K V (T * aeval T q) = 0
    rw [aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_smul_comm, map_smul, ← pow_succ', h, smul_zero]
  obtain ⟨n, hn_adj, s, hns, hn_nil, hs_ss, hX_ns⟩ := T.exists_isNilpotent_isSemisimple
  have hns' : Commute n s :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hns (Algebra.commute_of_mem_adjoin_self hn_adj).symm
  suffices s = 0 by rw [hX_ns, this, add_zero]; exact hn_nil
  classical
  let eigenDecomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hs_ss.iSup_eigenspace_eq_top
  let I := (ν : K) × Fin (finrank K (s.eigenspace ν))
  let v : Basis I K V := eigenDecomp.collectedBasis fun μ ↦ finBasis K (s.eigenspace μ)
  have : Fintype I := FiniteDimensional.fintypeBasisIndex v
  let μ : I → K := Sigma.fst
  have hsv (i : I) : s (v i) = μ i • v i :=
    mem_eigenspace_iff.mp (eigenDecomp.collectedBasis_mem _ i)
  let E : Submodule ℚ K := Submodule.span ℚ (Set.range μ)
  have hμ (i : I) : μ i ∈ E := Submodule.subset_span (Set.mem_range_self i)
  suffices ∀ f : Dual ℚ E, f = 0 by
    suffices ∀ ν, s.HasEigenvalue ν → ν = 0 from hs_ss.eq_zero_iff_forall_eigenvalue.mpr this
    intro ν hν
    have : Nontrivial (s.eigenspace ν) :=
      Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_iff.mp hν)
    replace hν : ν ∈ E := Submodule.subset_span ⟨⟨ν, ⟨0, finrank_pos⟩⟩, rfl⟩
    have : Subsingleton E := (subsingleton_dual_iff ℚ).mp ⟨by aesop⟩
    simpa using! Subsingleton.elim (⟨ν, hν⟩ : E) 0
  intro f
  suffices ∀ i, f ⟨μ i, hμ i⟩ = 0 by
    rw [Submodule.linearMap_eq_zero_iff_of_eq_span f rfl]
    rintro ⟨-, ⟨i, rfl⟩⟩
    exact this i
  suffices ∑ i, f ⟨μ i, hμ i⟩ ^ 2 = 0 from fun i ↦ eq_zero_of_pow_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp this i (Finset.mem_univ _)
  suffices ∑ i, (f ⟨μ i, hμ i⟩) • (⟨μ i, hμ i⟩ : E) = 0 by
    simpa only [map_sum, map_zero, map_smul, sq] using! f.congr_arg this
  let fμ (i : I) : K := f ⟨μ i, hμ i⟩
  suffices ∑ i, fμ i * μ i = 0 by simp [Subtype.ext_iff, fμ, ← this, Algebra.smul_def]
  suffices ∃ y : Module.End K V, trace K V (T * y) = 0 ∧ trace K V (T * y) = ∑ i, fμ i * μ i by
    grind
  let y : Module.End K V := (Matrix.diagonal fμ).toLin v v
  have hyv (i : I) : y (v i) = fμ i • v i :=
    mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal fμ i v).1
  have hyS : y ∈ Algebra.adjoin K {s} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    obtain ⟨q, hq⟩ : ∃ q : K[X], ∀ i, q.eval (μ i) = fμ i :=
      (Polynomial.exists_eval_eq_iff μ fμ).mpr <| by aesop
    refine ⟨q, v.ext fun i ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hsv i), hq,
      hyv]
  have hyT : y ∈ Algebra.adjoin K {T} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hns) hyS
  have hny_comm : Commute n y := Algebra.commute_of_mem_adjoin_singleton_of_commute hyS hns'
  refine ⟨y, hy0 y hyT, ?_⟩
  have htr_n : trace K V (n * y) = 0 :=
    (isNilpotent_trace_of_isNilpotent (hny_comm.isNilpotent_mul_right hn_nil)).eq_zero
  have htr_s : trace K V (s * y) = ∑ i, fμ i * μ i := by
    rw [trace_eq_matrix_trace _ v, Matrix.trace]
    exact Finset.sum_congr rfl <| by simp [toMatrix_apply, hyv, hsv]
  rw [hX_ns, add_mul, map_add, htr_n, htr_s, zero_add]

theorem isNilpotent_of_trace_pow_eq_zero₂ {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V)
    (h : ∀ j : ℕ, trace K V (T ^ (j + 1)) = 0) : IsNilpotent T := by
  have hA : IsNilpotent (T.baseChange (AlgebraicClosure K)) := by
    apply isNilpotent_of_trace_pow_eq_zero_of_isAlgClosed
    intro j
    rw [← LinearMap.baseChange_pow, LinearMap.trace_baseChange, h, map_zero]
  have hinj : Injective (End.baseChangeHom K (AlgebraicClosure K) V) :=
    LinearMap.baseChangeHom_injective K V (AlgebraicClosure K)
  exact (IsNilpotent.map_iff hinj).mp hA

end Hzk
end G
end PadicSections
