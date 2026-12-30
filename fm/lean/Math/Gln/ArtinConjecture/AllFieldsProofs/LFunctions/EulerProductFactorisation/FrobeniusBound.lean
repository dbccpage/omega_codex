import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.FrobeniusBoundStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.UniformiserValueBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical

open ArtinAllFieldsLemmas.KatzNormEulerProduct in
theorem ArtinAllFieldsProofs.Z.B.headFrobBound_holds : ArtinAllFieldsProofs.Z.B.HeadFrobBound := by
  unfold ArtinAllFieldsProofs.Z.B.HeadFrobBound
  intro p _ ι E _ _ ιE _ K _ _ _ S hS χ k hc hk
  obtain ⟨D, C, hC, hb⟩ := exists_value_bound ι hS.finite (prime_mem ι E ιE hS) hc hk.1
  obtain ⟨D', hD'⟩ := pow_unbounded_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  refine ⟨((D' + D : ℕ) : ℝ), fun w hw => ?_⟩
  obtain ⟨y, hy⟩ := exists_unif (K := K) w
  obtain ⟨h1, h2⟩ := hb w hw y hy
  rw [frob_eq χ hw hy, Real.rpow_natCast, pow_add]
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  refine hD'.le.trans (pow_le_pow_left₀ zero_le_two ?_ D')
  have n0 : nrm K w ≠ 0 := by simp [nrm, Ideal.absNorm_eq_zero_iff, w.ne_bot]
  have n1 : nrm K w ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  exact_mod_cast (show 2 ≤ nrm K w by omega)
