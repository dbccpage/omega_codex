import Mathlib
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArtinGaloisProofs.JointCharacterSeparation

theorem fin_chars {L V T : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [CommRing T] (Φ : T →+* Module.End L V) :
    {g : T →+* L | (⨅ t, Module.End.maxGenEigenspace (Φ t) (g t)) ≠ ⊥}.Finite := by
  have hi := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun t => Φ t)
    (fun i j φ v hv => Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.all j i).map Φ) φ hv)
  letI := hi.fintypeNeBotOfFiniteDimensional
  have hf : {χ : T → L | (⨅ t, Module.End.maxGenEigenspace (Φ t) (χ t)) ≠ ⊥}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_fintype {χ : T → L // (⨅ t, Module.End.maxGenEigenspace (Φ t) (χ t)) ≠ ⊥})
  exact hf.preimage DFunLike.coe_injective.injOn

theorem exists_nat_sep {L ι : Type} [Field L] [CharZero L] (s : Set ι) (hs : s.Finite) (m : ℕ)
    (d : ι → ℕ → L) (hd : ∀ i ∈ s, ∃ k < m, d i k ≠ 0) :
    ∃ N : ℕ, ∀ i ∈ s, ∑ k ∈ Finset.range m, d i k * (N : L) ^ k ≠ 0 := by
  let P : ι → L[X] := fun i => ∑ k ∈ Finset.range m, C (d i k) * X ^ k
  have hP : ∀ i ∈ s, P i ≠ 0 := fun i hi h0 => by
    obtain ⟨k, hk, h⟩ := hd i hi
    apply h
    have := congrArg (fun p => p.coeff k) h0
    simpa [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.mem_range.2 hk] using this
  have hfin : (⋃ i ∈ s, {x : L | (P i).IsRoot x}).Finite :=
    hs.biUnion fun i hi => Polynomial.finite_setOf_isRoot (hP i hi)
  obtain ⟨N, hN⟩ := (hfin.preimage (Nat.cast_injective (R := L)).injOn).infinite_compl.nonempty
  refine ⟨N, fun i hi h => hN ?_⟩
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
  refine ⟨i, hi, ?_⟩
  simpa [P, Polynomial.IsRoot, Polynomial.eval_finset_sum] using h

end ArtinGaloisProofs.JointCharacterSeparation
