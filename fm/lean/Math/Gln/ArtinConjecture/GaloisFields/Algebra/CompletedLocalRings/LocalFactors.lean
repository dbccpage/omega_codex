import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.CompleteNakayama
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing

section integral
variable {R A : Type} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A]

theorem le_of_max (M : Ideal A) [M.IsMaximal] : (maximalIdeal R).map (algebraMap R A) ≤ M := by
  rw [Ideal.map_le_iff_le_comap]
  exact (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)).ge

theorem isMaximal_of_le (P : Ideal A) [P.IsPrime] (h : (maximalIdeal R).map (algebraMap R A) ≤ P) :
    P.IsMaximal := by
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R) P ?_
  have := (maximalIdeal.isMaximal R).eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.map_le_iff_le_comap.1 h)
  rw [← this]; infer_instance

theorem radical_eq [IsLocalRing A] : ((maximalIdeal R).map (algebraMap R A)).radical = maximalIdeal A := by
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (le_of_max (R := R) _)) ?_
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P ⟨h, hP⟩ => by haveI := hP; exact (eq_maximalIdeal (isMaximal_of_le P h)).ge

variable [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Module.Finite R A]

include R in
theorem complete_of_finite [IsLocalRing A] : IsAdicComplete (maximalIdeal A) A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have : IsAdicComplete ((maximalIdeal R).map (algebraMap R A)) A :=
    (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete_of_finite _)
  have h := radical_eq (R := R) (A := A)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.ge (IsNoetherian.noetherian _)
  exact isAdicComplete_of_pow_le (M := A) ((pow_one _).trans_le (Ideal.le_radical.trans h.le)) hn

include R in
theorem exists_idem (M : Ideal A) [hM : M.IsMaximal] :
    ∃ e : A, IsIdempotentElem e ∧ e ∉ M ∧ ∀ M' : Ideal A, M'.IsMaximal → M' ≠ M → e ∈ M' := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  set I := (maximalIdeal R).map (algebraMap R A) with hIdef
  have hIM : ∀ M' : Ideal A, M'.IsMaximal → I ≤ M' := fun M' _ => le_of_max (R := R) M'
  have : IsArtinianRing (A ⧸ I) := by
    rw [isArtinianRing_iff_krullDimLE_zero, Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro P hP
    have := hP.1.1
    exact isMaximal_of_le (R := R) P hP.1.2
  have hfin : {M' : Ideal A | M'.IsMaximal}.Finite := by
    refine ((IsArtinianRing.setOf_isMaximal_finite (A ⧸ I)).image (Ideal.comap (Ideal.Quotient.mk I))).subset ?_
    intro M' hM'
    have hM'' : M'.IsMaximal := hM'
    refine ⟨M'.map (Ideal.Quotient.mk I), ?_, ?_⟩
    · refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hM'').resolve_left ?_
      intro htop
      have h1 : Ideal.Quotient.mk I 1 ∈ M'.map (Ideal.Quotient.mk I) := htop ▸ Submodule.mem_top
      exact hM''.ne_top ((Ideal.eq_top_iff_one _).2 ((Ideal.mem_quotient_iff_mem (hIM M' hM'')).1 h1))
    · ext y
      exact Ideal.mem_quotient_iff_mem (hIM M' hM'')
  set s := hfin.toFinset.erase M
  have hJ : ¬ s.inf id ≤ M := by
    rw [Ideal.IsPrime.inf_le' hM.isPrime]
    rintro ⟨M', hM's, hle⟩
    have h1 := Finset.ne_of_mem_erase hM's
    have h2 : M'.IsMaximal := hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hM's)
    exact h1 (h2.eq_of_le hM.ne_top hle)
  obtain ⟨x, hxJ, hxM⟩ := SetLike.not_le_iff_exists.1 hJ
  have hxM' : ∀ M' : Ideal A, M'.IsMaximal → M' ≠ M → x ∈ M' := fun M' h1 h2 =>
    Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨h2, hfin.mem_toFinset.2 h1⟩) hxJ
  set a := Ideal.Quotient.mk I x
  obtain ⟨n, b, hb⟩ := IsArtinian.exists_pow_succ_smul_dvd a (1 : A ⧸ I)
  simp only [smul_eq_mul, Nat.succ_eq_add_one, mul_one] at hb
  have hk : ∀ k : ℕ, a ^ n * (a * b) ^ k = a ^ n := fun k => by
    induction k with
    | zero => simp
    | succ k ih => linear_combination a * b * ih + hb
  obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective b
  set e0 := (x * b0) ^ (n + 1)
  have he0 : Ideal.Quotient.mk I e0 = (a * b) ^ (n + 1) := by simp [e0, a, hb0]
  have hidem : (a * b) ^ (n + 1) * (a * b) ^ (n + 1) = (a * b) ^ (n + 1) := by
    linear_combination (a * b ^ (n + 1)) * hk (n + 1)
  have : IsAdicComplete I A := (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete_of_finite _)
  have hi : Ideal.Quotient.mk I e0 * (Ideal.Quotient.mk I e0 - 1) = 0 := by
    rw [he0]; linear_combination hidem
  have hu : IsUnit (Ideal.Quotient.mk I e0 - 1 + Ideal.Quotient.mk I e0) :=
    isUnit_iff_exists_inv.2 ⟨2 * Ideal.Quotient.mk I e0 - 1, by linear_combination 4 * hi⟩
  have hmon := (Polynomial.monic_X (R := A)).mul (Polynomial.monic_X_sub_C 1)
  obtain ⟨e, h1, h2⟩ := HenselianRing.is_henselian (I := I) _ hmon e0
    (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using hi)) (by simpa using hu)
  have he : e * (e - 1) = 0 := by simpa using h1
  refine ⟨e, by unfold IsIdempotentElem; linear_combination he, ?_, ?_⟩
  · intro heM
    have h0 : e0 ∈ M := by
      have := sub_mem heM (hIM M hM h2)
      simpa using this
    have h3 : Ideal.Quotient.mk I e0 ∈ M.map (Ideal.Quotient.mk I) := Ideal.mem_map_of_mem _ h0
    rw [he0] at h3
    have h4 : a ^ n ∈ M.map (Ideal.Quotient.mk I) := hk (n + 1) ▸ Ideal.mul_mem_left _ _ h3
    rw [show a ^ n = Ideal.Quotient.mk I (x ^ n) by simp [a], Ideal.mem_quotient_iff_mem (hIM M hM)] at h4
    exact hxM (hM.isPrime.mem_of_pow_mem n h4)
  · intro M' hM' hne
    have h0 : e0 ∈ M' := Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _ (hxM' M' hM' hne)) _ n.succ_pos
    have := add_mem h0 (hIM M' hM' h2)
    simpa using this

end integral

section quot
variable {A : Type} [CommRing A] (M : Ideal A) [hM : M.IsMaximal] {e : A} (he : IsIdempotentElem e) (heM : e ∉ M)
  (jumpPattern_of_ne : ∀ M' : Ideal A, M'.IsMaximal → M' ≠ M → e ∈ M')
include he heM jumpPattern_of_ne

theorem one_sub_mem : 1 - e ∈ M := by
  have : e * (1 - e) ∈ M := by rw [mul_sub, mul_one, he.eq, sub_self]; exact zero_mem _
  exact (hM.isPrime.mem_or_mem this).resolve_left heM

theorem comap_eq_of_max (N : Ideal (A ⧸ Ideal.span {1 - e})) [N.IsMaximal] :
    N.comap (Ideal.Quotient.mk _) = M := by
  have hN : (N.comap (Ideal.Quotient.mk (Ideal.span {1 - e}))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  by_contra hne
  have h1 := jumpPattern_of_ne _ hN hne
  have h2 : 1 - e ∈ N.comap (Ideal.Quotient.mk (Ideal.span {1 - e})) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact zero_mem _
  exact hN.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h1 h2))

theorem isLocalRing_quot : IsLocalRing (A ⧸ Ideal.span {1 - e}) := by
  have hle : Ideal.span {1 - e} ≤ M := (Ideal.span_singleton_le_iff_mem _).2 (one_sub_mem M he heM jumpPattern_of_ne)
  have : Nontrivial (A ⧸ Ideal.span {1 - e}) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top hM.ne_top hle)
  obtain ⟨N, hN⟩ := Ideal.exists_maximal (A ⧸ Ideal.span {1 - e})
  have key : ∀ N' : Ideal (A ⧸ Ideal.span {1 - e}), N'.IsMaximal → N' = M.map (Ideal.Quotient.mk _) := by
    intro N' hN'
    rw [← comap_eq_of_max M he heM jumpPattern_of_ne N', Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  exact IsLocalRing.of_unique_max_ideal ⟨N, hN, fun N' hN' => (key N' hN').trans (key N hN).symm⟩

end quot
end ArtinGaloisProofs.AdicCompletionFacts
