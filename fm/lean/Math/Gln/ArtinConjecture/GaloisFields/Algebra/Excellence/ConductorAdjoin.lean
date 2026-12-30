import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.ConductorAdjoinRoot
open Polynomial

section FieldCase₂
variable {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem field_cond (P : R[X]) (hP : P.Monic) (hirr : Irreducible (P.map (algebraMap R K)))
    (y : AdjoinRoot (P.map (algebraMap R K))) (hy : IsIntegral R y) :
    ∃ v : R[X], aeval (AdjoinRoot.root (P.map (algebraMap R K))) (derivative P) * y =
      aeval (AdjoinRoot.root (P.map (algebraMap R K))) v := by
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  haveI : Fact (Irreducible (P.map (algebraMap R K))) := ⟨hirr⟩
  have hf0 : P.map (algebraMap R K) ≠ 0 := (hP.map _).ne_zero
  haveI : FiniteDimensional K (AdjoinRoot (P.map (algebraMap R K))) := (AdjoinRoot.powerBasis hf0).finite
  haveI : Algebra.IsSeparable K (AdjoinRoot (P.map (algebraMap R K))) := inferInstance
  have hmin : minpoly K (AdjoinRoot.root (P.map (algebraMap R K))) = P.map (algebraMap R K) := by
    rw [AdjoinRoot.minpoly_root hf0, (hP.map _).leadingCoeff, inv_one, map_one, mul_one]
  have hadj : Algebra.adjoin K {AdjoinRoot.root (P.map (algebraMap R K))} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have hAx : IsIntegral R (AdjoinRoot.root (P.map (algebraMap R K))) := by
    refine ⟨P, hP, ?_⟩
    have h1 := AdjoinRoot.aeval_eq (f := P.map (algebraMap R K)) (P.map (algebraMap R K))
    rw [AdjoinRoot.mk_self, aeval_map_algebraMap] at h1
    exact h1
  have key := traceForm_dualSubmodule_adjoin R K hadj hAx
  have hmem : y ∈ (Algebra.traceForm K _).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin R {AdjoinRoot.root (P.map (algebraMap R K))})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Submodule.mem_one]
    have hai : IsIntegral R a :=
      Algebra.adjoin_le (S := integralClosure R _) (Set.singleton_subset_iff.2 hAx) ha
    have := Algebra.isIntegral_trace (L := K) (hy.mul hai)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact ⟨r, by rw [hr]; rfl⟩
  rw [key, hmin] at hmem
  obtain ⟨z, hz, hzy⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 hmem
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨v, hv⟩ := hz
  refine ⟨v, ?_⟩
  have hne : aeval (AdjoinRoot.root (P.map (algebraMap R K))) (derivative (P.map (algebraMap R K))) ≠ 0 := by
    have := (Algebra.IsSeparable.isSeparable K
      (AdjoinRoot.root (P.map (algebraMap R K)))).aeval_derivative_ne_zero
      (minpoly.aeval K (AdjoinRoot.root (P.map (algebraMap R K))))
    rwa [hmin] at this
  rw [derivative_map, aeval_map_algebraMap] at hne
  rw [← hzy, smul_eq_mul, ← mul_assoc, derivative_map, aeval_map_algebraMap, mul_inv_cancel₀ hne, one_mul]
  exact hv.symm

theorem prod_cond (Q : R[X]) (hQ : Q.Monic) (hsq : Squarefree (Q.map (algebraMap R K)))
    (y : AdjoinRoot (Q.map (algebraMap R K))) (hy : IsIntegral R y) :
    ∃ v : R[X], aeval (AdjoinRoot.root (Q.map (algebraMap R K))) (derivative Q) * y =
      aeval (AdjoinRoot.root (Q.map (algebraMap R K))) v := by
  classical
  have hQ0 : Q.map (algebraMap R K) ≠ 0 := (hQ.map _).ne_zero
  obtain ⟨s, hs⟩ : ∃ s, s = (UniqueFactorizationMonoid.normalizedFactors (Q.map (algebraMap R K))).toFinset := ⟨_, rfl⟩
  have hmem : ∀ P ∈ s, P ∈ UniqueFactorizationMonoid.normalizedFactors (Q.map (algebraMap R K)) :=
    fun P h => Multiset.mem_toFinset.1 (hs ▸ h)
  have hirr : ∀ P ∈ s, Irreducible P := fun P h =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P (hmem P h)
  have hmon : ∀ P ∈ s, P.Monic := fun P h => by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor P (hmem P h)]
    exact Polynomial.monic_normalize (hirr P h).ne_zero
  have hprod : ∏ P ∈ s, P = Q.map (algebraMap R K) := by
    have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hQ0).1 hsq
    have h1 : ∏ P ∈ s, P = (UniqueFactorizationMonoid.normalizedFactors (Q.map (algebraMap R K))).prod := by
      rw [hs, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd, Multiset.map_id']
    rw [h1]
    refine Polynomial.eq_of_monic_of_associated ?_ (hQ.map _) (UniqueFactorizationMonoid.prod_normalizedFactors hQ0)
    rw [← h1]
    exact Polynomial.monic_prod_of_monic _ _ hmon
  have hdvd : ∀ P ∈ s, P ∣ Q.map (algebraMap R K) := fun P h =>
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (hmem P h)
  have hlift : ∀ P ∈ s, ∃ p : R[X], p.Monic ∧ p.map (algebraMap R K) = P := by
    intro P hP
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hQ (hdvd P hP)
    rw [(hmon P hP).leadingCoeff, map_one, mul_one] at hg
    refine ⟨g, ?_, hg⟩
    have := (hg ▸ hmon P hP : (g.map (algebraMap R K)).Monic)
    rw [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective R K)] at this
    exact IsFractionRing.injective R K (this.trans (map_one _).symm)
  choose! l hlm hlmap using hlift
  have hdvdl : ∀ P ∈ s, (l P).map (algebraMap R K) ∣ Q.map (algebraMap R K) := fun P h =>
    (hlmap P h).symm ▸ hdvd P h
  have hirrl : ∀ P ∈ s, Irreducible ((l P).map (algebraMap R K)) := fun P h => (hlmap P h).symm ▸ hirr P h
  have hroot0 : ∀ P ∈ s, aeval (AdjoinRoot.root ((l P).map (algebraMap R K))) (l P) = 0 := by
    intro P _
    have h1 := AdjoinRoot.aeval_eq (f := (l P).map (algebraMap R K)) ((l P).map (algebraMap R K))
    rw [AdjoinRoot.mk_self, aeval_map_algebraMap] at h1
    exact h1
  have hφaeval : ∀ P (h : P ∈ s) (g : R[X]),
      AdjoinRoot.algHomOfDvd K _ _ (hdvdl P h) (aeval (AdjoinRoot.root (Q.map (algebraMap R K))) g) =
        aeval (AdjoinRoot.root ((l P).map (algebraMap R K))) g := fun P h g => by
    show ((AdjoinRoot.algHomOfDvd K _ _ (hdvdl P h)).restrictScalars R) (aeval _ g) = _
    rw [← Polynomial.aeval_algHom_apply]
    exact congrArg (fun z => aeval z g) (AdjoinRoot.algHomOfDvd_root (R := K) _ _ (hdvdl P h))
  have hfld : ∀ P (h : P ∈ s), ∃ v : R[X], aeval (AdjoinRoot.root ((l P).map (algebraMap R K))) (derivative (l P)) *
      AdjoinRoot.algHomOfDvd K _ _ (hdvdl P h) y = aeval (AdjoinRoot.root ((l P).map (algebraMap R K))) v := by
    intro P h
    exact field_cond (l P) (hlm P h) (hirrl P h) _
      (hy.map ((AdjoinRoot.algHomOfDvd K _ _ (hdvdl P h)).restrictScalars R))
  choose! v hv using hfld
  have hQl : Q = ∏ P ∈ s, l P := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R K)
    rw [Polynomial.map_prod, ← hprod]
    exact (Finset.prod_congr rfl fun P h => hlmap P h).symm
  refine ⟨∑ P ∈ s, (∏ P' ∈ s.erase P, l P') * v P, ?_⟩
  suffices hD : ∀ D : AdjoinRoot (Q.map (algebraMap R K)),
      (∀ P (h : P ∈ s), AdjoinRoot.algHomOfDvd K _ _ (hdvdl P h) D = 0) → D = 0 by
    rw [← sub_eq_zero]
    apply hD
    intro P h
    have hQP : Q = l P * ∏ P' ∈ s.erase P, l P' := hQl.trans (Finset.mul_prod_erase s l h).symm
    have hder : derivative Q = derivative (l P) * ∏ P' ∈ s.erase P, l P' +
        l P * derivative (∏ P' ∈ s.erase P, l P') := by
      conv_lhs => rw [hQP]
      exact derivative_mul
    rw [map_sub, map_mul, hφaeval P h, hφaeval P h, hder, map_add, map_mul, map_mul, hroot0 P h, zero_mul, add_zero,
      map_sum, Finset.sum_eq_single P, map_mul, mul_comm (aeval _ (derivative (l P))), mul_assoc, hv P h, sub_self]
    · intro P' hP' hne
      rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hne, h⟩) (hroot0 P h), zero_mul]
    · intro hn; exact absurd h hn
  intro D hD
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective D
  rw [AdjoinRoot.mk_eq_zero, ← hprod]
  apply Finset.prod_dvd_of_coprime
  · intro P hP P' hP' hne
    show IsCoprime P P'
    refine ((hirr P hP).coprime_iff_not_dvd).2 fun hd => hne ?_
    exact Polynomial.eq_of_monic_of_associated (hmon P hP) (hmon P' hP') ((hirr P hP).associated_of_dvd (hirr P' hP') hd)
  · intro P h
    have e : AdjoinRoot.algHomOfDvd K _ _ (hdvdl P h) (AdjoinRoot.mk _ g) = AdjoinRoot.mk _ g := by
      rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, AdjoinRoot.algHomOfDvd_root, AdjoinRoot.aeval_eq]
    have := hD P h
    rw [e, AdjoinRoot.mk_eq_zero, hlmap P h] at this
    exact this

theorem adj_cond {B : Type} [CommRing B] [Algebra K B] [Algebra R B] [IsScalarTower R K B] (t : B) (Q : R[X])
    (hQ : Q.Monic) (hQt : aeval t Q = 0) (hmin : ∀ g : K[X], aeval t g = 0 → Q.map (algebraMap R K) ∣ g)
    (hsq : Squarefree (Q.map (algebraMap R K))) (hadj : ∀ z : B, ∃ g : K[X], aeval t g = z)
    (x : B) (hx : IsIntegral R x) : ∃ v : R[X], aeval t (derivative Q) * x = aeval t v := by
  have hQt' : aeval t (Q.map (algebraMap R K)) = 0 := by rw [aeval_map_algebraMap]; exact hQt
  let φ := AdjoinRoot.liftAlgHom (Q.map (algebraMap R K)) (Algebra.ofId K B) t hQt'
  have hφmk : ∀ g : K[X], φ (AdjoinRoot.mk _ g) = aeval t g := fun g => by
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply]
    exact congrArg (fun z => aeval z g) (AdjoinRoot.liftAlgHom_root _ _ _ _)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [hφmk] at hz
    exact AdjoinRoot.mk_eq_zero.2 (hmin g hz)
  have hsurj : Function.Surjective φ := fun z => by
    obtain ⟨g, hg⟩ := hadj z
    exact ⟨AdjoinRoot.mk _ g, (hφmk g).trans hg⟩
  let e := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have he : ∀ p : R[X], e (aeval (AdjoinRoot.root (Q.map (algebraMap R K))) p) = aeval t p := fun p => by
    show (e.toAlgHom.restrictScalars R) _ = _
    rw [← Polynomial.aeval_algHom_apply]
    exact congrArg (fun z => aeval z p) (AdjoinRoot.liftAlgHom_root (Q.map (algebraMap R K)) (Algebra.ofId K B) t hQt')
  obtain ⟨v, hv⟩ := prod_cond Q hQ hsq (e.symm x) (hx.map (e.symm.toAlgHom.restrictScalars R))
  refine ⟨v, ?_⟩
  have := congrArg e hv
  rwa [map_mul, he, he, AlgEquiv.apply_symm_apply] at this
end FieldCase₂
end ArtinGaloisProofs.ConductorAdjoinRoot
