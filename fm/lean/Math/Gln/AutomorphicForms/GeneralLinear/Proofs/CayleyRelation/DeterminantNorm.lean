import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyDeterminantNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_det_eq_one_of_mem_maximalCompact₅ {v : Pl k} {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ KO v n) : ‖x.val.det‖ = 1 := by
  obtain ⟨x', rfl⟩ := hx
  have e0 : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype x').val.det = (v.adicCompletionIntegers k).subtype (GeneralLinearGroup.det x').val :=
    ((v.adicCompletionIntegers k).subtype.map_det x'.val).symm
  rw [e0]
  have h1 : ∀ u : (v.adicCompletionIntegers k)ˣ, ‖(v.adicCompletionIntegers k).subtype u.val‖ ≤ 1 := fun u => by
    have := u.val.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    exact (Valued.toNormedField.norm_le_one_iff).2 this
  set u := GeneralLinearGroup.det x'
  have h2 : ‖(v.adicCompletionIntegers k).subtype u.val‖ * ‖(v.adicCompletionIntegers k).subtype (u⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  nlinarith [h1 u, h1 u⁻¹, norm_nonneg ((v.adicCompletionIntegers k).subtype u.val), norm_nonneg ((v.adicCompletionIntegers k).subtype (u⁻¹).val)]

theorem norm_placeProjection (σ : k →+* ℂ) (x : EE k) : ‖sS σ x‖ = mixedEmbedding.normAtPlace (InfinitePlace.mk σ) x := by
  unfold sS
  split_ifs with h h2
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal h, Complex.norm_real]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.1 h)]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.1 h), RCLike.norm_conj]

theorem nprod (x : EE k) : ‖∏ σ : k →+* ℂ, sS σ x‖ = mixedEmbedding.norm x := by
  rw [_root_.norm_prod, mixedEmbedding.norm_apply]
  simp_rw [norm_placeProjection]
  rw [← Finset.prod_fiberwise' Finset.univ (InfinitePlace.mk (K := k)) (fun w => mixedEmbedding.normAtPlace w x)]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem conj_prod (hS : EmbeddingRingMapSection) (x : EE k) : conj (∏ σ : k →+* ℂ, sS σ x) = ∏ σ : k →+* ℂ, sS σ x := by
  rw [map_prod]
  have hi : Function.Involutive (ComplexEmbedding.conjugate (K := k)) := fun σ => by
    ext z; simp
  rw [← Equiv.prod_comp hi.toPerm (fun σ => sS σ x)]
  refine Finset.prod_congr rfl fun σ _ => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, hc, -⟩ := hS k σ
  exact (hc x).symm

theorem sq_prod (hS : EmbeddingRingMapSection) (x : EE k) : sP (fun _ => 2) x = ((mixedEmbedding.norm x : ℝ) : ℂ) ^ 2 := by
  unfold sP
  rw [Finset.prod_pow]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (conj_prod hS x)
  have h := nprod x
  rw [hr, Complex.norm_real, Real.norm_eq_abs] at h
  rw [hr, ← h]
  norm_cast
  exact (sq_abs r).symm

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → DeterminantOperators.EmbeddingRingMapSection → St_nrm := by
  intro _ _ hS k _ _ n M y hy
  have e1 : (glInfiniteComponent y).val.det = pinf (GeneralLinearGroup.det y).val := (pinf.map_det y.val).symm
  have e2 : ∀ u : Pl k, ‖pv u (GeneralLinearGroup.det y).val‖ = 1 := fun u => by
    have : pv u (GeneralLinearGroup.det y).val = (gv u y).val.det := (pv u).map_det y.val
    rw [this]; exact norm_det_eq_one_of_mem_maximalCompact₅ (hy u).1
  rw [sq_prod hS, e1]
  unfold lnd ln
  simp only [e2, finprod_one, mul_one]
  set N := mixedEmbedding.norm (pinf (GeneralLinearGroup.det y).val)
  have hN : 0 < N := by
    refine lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm ?_)
    have hu : IsUnit (pinf (GeneralLinearGroup.det y).val) := (GeneralLinearGroup.det y).isUnit.map pinf
    exact (hu.map (mixedEmbedding.norm (K := k))).ne_zero
  have : Real.exp (2 * Real.log N) = N ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hN, sq]
  rw [← Complex.ofReal_pow, ← this]; push_cast; rfl

end GeneralLinearForms.Proofs₂.CayleyDeterminantNorm
