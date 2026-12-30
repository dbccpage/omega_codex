import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField

theorem natDegree_minpoly_eq_of_lt_finrank {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
    (hl : (Module.finrank k K).Prime) (z : F) (hz : IsIntegral k z) (hd : (minpoly k z).natDegree < Module.finrank k K) :
    (minpoly K z).natDegree = (minpoly k z).natDegree := by
  have hK : IsIntegral K z := hz.tower_top
  have h1 : (minpoly K z).natDegree ≤ (minpoly k z).natDegree := by
    have := natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower k K z) (Polynomial.map_ne_zero (minpoly.ne_zero hz))
    rwa [natDegree_map] at this
  have hi : Function.Injective (K⟮z⟯.val.restrictScalars k) := Subtype.val_injective
  have hm : minpoly k (AdjoinSimple.gen K z) = minpoly k z := (minpoly.algHom_eq _ hi (AdjoinSimple.gen K z)).symm
  have hg : IsIntegral k (AdjoinSimple.gen K z) := (isIntegral_algHom_iff _ hi).1 hz
  have h2 := minpoly.degree_dvd hg
  rw [hm, ← Module.finrank_mul_finrank k K K⟮z⟯, adjoin.finrank hK] at h2
  have hc : Nat.Coprime (minpoly k z).natDegree (Module.finrank k K) :=
    (Nat.coprime_of_lt_prime (minpoly.natDegree_pos hz).ne' hd hl).symm
  exact le_antisymm h1 (Nat.le_of_dvd (minpoly.natDegree_pos hK) (hc.dvd_of_dvd_mul_left h2))

theorem dj_of_prime_finrank_gt {p : ℕ} (hp : p.Prime) {k K : Type} [Field k] [Field K] [Algebra k K]
    (hl : (Module.finrank k K).Prime) (h : p < Module.finrank k K) : IsCyclotomicDisjointPrimeToP p K k := by
  refine ⟨fun hd => h.ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd), fun z hz => ?_⟩
  have hm : (X ^ p - C 1 : k[X]).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have h0 : aeval z (X ^ p - C 1 : k[X]) = 0 := by simp [hz]
  refine natDegree_minpoly_eq_of_lt_finrank hl z ⟨_, hm, h0⟩ (lt_of_le_of_lt ?_ h)
  have := natDegree_le_of_dvd (minpoly.dvd k z h0) hm.ne_zero
  rwa [natDegree_X_pow_sub_C] at this

theorem exists_intermediateField_padic_finrank_eq (h3 : L3) (p : ℕ) [Fact p.Prime] (l : ℕ) (hl : l ≠ 0) :
    ∃ K : IntermediateField ℚ_[p] (Qb p), Module.finrank ℚ_[p] K = l := by
  obtain ⟨φ, -, h⟩ := h3 p ⊤ (by simp)
  obtain ⟨θ, hc, h1, -⟩ := h l hl
  let η : G0 p →* Multiplicative (ZMod l) := θ.comp Subgroup.topEquiv.symm.toMonoidHom
  have hη : IsLocallyConstant η := hc.comp_continuous (continuous_id.subtype_mk _)
  have hs : Function.Surjective η := by
    intro c
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective c.toAdd
    refine ⟨φ.1 ^ n, ?_⟩
    have : η φ.1 = Multiplicative.ofAdd 1 := h1
    rw [map_zpow, this, ← ofAdd_zsmul, zsmul_one, hn, ofAdd_toAdd]
  have hcl : IsClosed (η.ker : Set (G0 p)) := (hη.isClopen_fiber 1).isClosed
  refine ⟨fixedField η.ker, ?_⟩
  rw [finrank_eq_fixingSubgroup_index, InfiniteGalois.fixingSubgroup_fixedField ⟨η.ker, hcl⟩]
  change η.ker.index = l
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem memberDegree_of_fullPointExists : L3 → M1 → FullPointExists → MM := by
  intro h3 h1 hx
  refine ⟨fun p _ K _ _ _ hp f a b hf hab ha hb => ?_, fun q hq hq2 h => ?_⟩
  · have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    obtain ⟨hP, hH⟩ := h1 p K f a b hp ⟨(IsAlgClosed.lift : K →ₐ[ℚ_[p]] Qb p).toRingHom⟩ hf hab ha hb
    exact ⟨hP.toT2Space, hH⟩
  · classical
    have := Fact.mk hq
    obtain ⟨l, hql, hl⟩ := Nat.exists_infinite_primes (q + 1)
    obtain ⟨K, hK⟩ := exists_intermediateField_padic_finrank_eq h3 q l hl.ne_zero
    let _ : NormedAlgebra ℚ_[q] K := { (inferInstance : Algebra ℚ_[q] K) with
      norm_smul_le := fun c x => norm_smul_le c x.1 }
    have : FiniteDimensional ℚ_[q] K := Module.finite_of_finrank_pos (hK ▸ hl.pos)
    have hd : IsCyclotomicDisjointPrimeToP q K ℚ_[q] := dj_of_prime_finrank_gt hq (hK ▸ hl) (hK ▸ hql)
    have h3' : 3 ≤ Module.finrank ℚ_[q] K := by have := hq.two_le; omega
    obtain ⟨x, hx'⟩ := hx q K hq2 hd.1 h3'
    exact h q K hq2 rfl hd h3' _ x (by rw [Finset.card_pair zero_ne_one]) hx'

end ProPGrothendieck.ForallProSigmaSurfaceQuotients
