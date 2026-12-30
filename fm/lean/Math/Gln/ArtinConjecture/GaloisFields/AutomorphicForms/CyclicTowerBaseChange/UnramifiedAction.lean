import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.RestrictionOfSums
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.AlgebraicClosurePlaces
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open LocalCorrespondence (lf WD LF)
open ArtinGaloisProofs.AlgebraicClosurePlaces (FieldAlgebraicClosure AbsoluteGaloisGroupOfField Lies ix mem_embeddingPrime_iff_spectralNorm_lt_one isPrime_idealOfEmbedding under_ix_eq_asIdeal coe_smul exists_res exists_emb)

variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F}

theorem q_one (v : RamanujanSelberg.Pl F) : 1 < (lf v).q := by
  rw [LF.q]
  refine lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)) fun h => ?_
  exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h.symm)

theorem fixed_mem {k κ : Type} [Field k] [Fintype k] [CommRing κ] [IsDomain κ] (f : k →+* κ) {c : κ}
    (hc : c ^ Fintype.card k = c) : ∃ b, f b = c := by
  by_contra hn
  have h1 : (insert c (Finset.univ.image f)).card = Fintype.card k + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa using hn), Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have h0 : (X ^ Fintype.card k - X : κ[X]) ≠ 0 := by
    intro e
    have := congrArg (fun p => p.coeff 1) e
    simp [coeff_X_pow, hq.ne] at this
  have hd : (X ^ Fintype.card k - X : κ[X]).natDegree ≤ Fintype.card k :=
    (natDegree_sub_le _ _).trans (by simp [hq.le])
  have h2 : (insert c (Finset.univ.image f)).val ⊆ (X ^ Fintype.card k - X : κ[X]).roots := by
    intro d hd'
    rw [mem_roots h0]
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hd' with rfl | h'
    · exact hc
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h'
      rw [← map_pow, FiniteField.pow_card]
  have h3 := (Polynomial.card_le_degree_of_subset_roots h2).trans hd
  omega

theorem red_pow (P : Ideal (𝓞 (FieldAlgebraicClosure F))) [P.IsPrime] (hu : P.under (𝓞 F) = v.asIdeal) (g : AbsoluteGaloisGroupOfField F)
    (hg : ∀ z ∈ P, g • z ∈ P) (z : 𝓞 (FieldAlgebraicClosure F)) {m : ℕ} (hm : 0 < m) (hz : z ^ (lf v).q ^ m = z) :
    ∃ k : ℕ, g • z - z ^ (lf v).q ^ k ∈ P := by
  haveI : P.LiesOver v.asIdeal := ⟨hu.symm⟩
  haveI := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  set q := (lf v).q with hq
  have hcard : Fintype.card (𝓞 F ⧸ v.asIdeal) = q := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 F ⧸ v.asIdeal)
  obtain ⟨r, hpp, hpr⟩ := FiniteField.card (𝓞 F ⧸ v.asIdeal) p
  haveI : CharP (𝓞 (FieldAlgebraicClosure F) ⧸ P) p :=
    charP_of_injective_algebraMap (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 (FieldAlgebraicClosure F) ⧸ P)).injective p
  haveI := Fact.mk hpp
  let π := Ideal.Quotient.mk P
  let Fr := iterateFrobenius (𝓞 (FieldAlgebraicClosure F) ⧸ P) p r
  have hFr : ∀ c, Fr c = c ^ q := fun c => by
    simp only [Fr, iterateFrobenius_def, ← hcard, hpr]
  let a : ℕ → 𝓞 (FieldAlgebraicClosure F) := fun j => z ^ q ^ j
  let Q : (𝓞 (FieldAlgebraicClosure F))[X] := ∏ j ∈ Finset.range m, (X - C (a j))
  have hfix : (Q.map π).map Fr = Q.map π := by
    have e : (Q.map π).map Fr = ∏ j ∈ Finset.range m, (X - C (π (a (j + 1)))) := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hFr, ← map_pow]
      simp only [a, ← pow_mul, pow_succ]
    have e' : Q.map π = ∏ j ∈ Finset.range m, (X - C (π (a j))) := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [e, e']
    refine mul_right_cancel₀ (X_sub_C_ne_zero (π (a 0))) ?_
    rw [← Finset.prod_range_succ' (fun j => X - C (π (a j))) m, Finset.prod_range_succ]
    simp [a, hz]
  have hco : ∀ i, g • Q.coeff i - Q.coeff i ∈ P := by
    intro i
    have hc : (π (Q.coeff i)) ^ q = π (Q.coeff i) := by
      have := congrArg (fun p => p.coeff i) hfix
      simpa [hFr] using this
    obtain ⟨b, hb⟩ := fixed_mem (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 (FieldAlgebraicClosure F) ⧸ P)) (hcard.symm ▸ hc)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at hb
    have h0 := Ideal.Quotient.eq.1 hb
    have h1 := hg _ h0
    rw [smul_sub, show g • algebraMap (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) b = algebraMap (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) b from
      RingOfIntegers.ext (g.commutes (b : F))] at h1
    simpa using P.sub_mem h0 h1
  let τ : 𝓞 (FieldAlgebraicClosure F) →+* 𝓞 (FieldAlgebraicClosure F) := MulSemiringAction.toRingHom (AbsoluteGaloisGroupOfField F) _ g
  have hQ : (Q.map τ).map π = Q.map π := by
    ext i
    rw [coeff_map, coeff_map, coeff_map]
    exact Ideal.Quotient.eq.2 (hco i)
  have h0 : Q.eval z = 0 := by
    rw [eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨0, Finset.mem_range.2 hm, by simp [a]⟩
  have h1 : (Q.map π).eval (π (g • z)) = 0 := by
    rw [← hQ, eval_map_apply, show g • z = τ z from rfl, eval_map_apply, h0, map_zero, map_zero]
  simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_prod, eval_sub,
    eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at h1
  obtain ⟨k, -, hk⟩ := h1
  exact ⟨k, Ideal.Quotient.eq.1 hk⟩

theorem root_eq (P : Ideal (𝓞 (FieldAlgebraicClosure F))) [P.IsPrime] (hu : P.under (𝓞 F) = v.asIdeal) {y z : 𝓞 (FieldAlgebraicClosure F)} {m : ℕ}
    (hm : 0 < m) (hy : y ^ (lf v).q ^ m = y) (hz : z ^ (lf v).q ^ m = z) (h : y - z ∈ P) : y = z := by
  by_contra hne
  set Q := (lf v).q ^ m
  have h1 := geom_sum₂_mul y z Q
  rw [hy, hz] at h1
  have h2 : ∑ i ∈ Finset.range Q, y ^ i * z ^ (Q - 1 - i) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.2 hne) (h1.trans (one_mul _).symm)
  have hq : ((lf v).q : 𝓞 (FieldAlgebraicClosure F)) ∈ P := by
    have : ((lf v).q : 𝓞 F) ∈ P.under (𝓞 F) := hu ▸ Ideal.absNorm_mem v.asIdeal
    simpa [Ideal.under_def] using this
  have e : Ideal.Quotient.mk P y = Ideal.Quotient.mk P z := Ideal.Quotient.eq.2 h
  have h3 := congrArg (Ideal.Quotient.mk P) h2
  simp only [map_sum, map_mul, map_pow, e, ← pow_add, map_one] at h3
  rw [Finset.sum_congr rfl fun i hi => by rw [show i + (Q - 1 - i) = Q - 1 by
    have := Finset.mem_range.1 hi; omega]] at h3
  have hq' : ((Q : ℕ) : 𝓞 (FieldAlgebraicClosure F) ⧸ P) = 0 := by
    rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_pow hm.ne']
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq', zero_mul] at h3
  exact zero_ne_one h3

theorem unr_act (v : RamanujanSelberg.Pl F) (g : (lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, ∀ ζ : (lf v).Kb, ζ ^ (lf v).q ^ m = ζ → g ζ = ζ ^ (lf v).q ^ k := by
  set q := (lf v).q with hq
  have hN : 0 < q ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm.ne' (q_one v))
  haveI : NeZero (q ^ m - 1) := ⟨hN.ne'⟩
  haveI : NeZero ((q ^ m - 1 : ℕ) : FieldAlgebraicClosure F) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (FieldAlgebraicClosure F) (q ^ m - 1)
  have h1 : η ^ q ^ m = η := by
    conv_lhs => rw [show q ^ m = q ^ m - 1 + 1 by omega, pow_succ, hη.pow_eq_one, one_mul]
  let η0 : 𝓞 (FieldAlgebraicClosure F) := ⟨η, hη.isIntegral hN⟩
  obtain ⟨ι0, hι0, -⟩ : ∃ ι, Lies (v := v) ι ∧ True := by
    obtain ⟨P, hP, hu⟩ : ∃ P : Ideal (𝓞 (FieldAlgebraicClosure F)), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal := by
      let j : FieldAlgebraicClosure F →ₐ[F] (lf v).Kb := IsAlgClosed.lift
      have hj : Lies (v := v) j.toRingHom := fun a => by
        show j (algebraMap F _ a) = _
        rw [j.commutes, IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb]
      exact ⟨ix j.toRingHom, isPrime_idealOfEmbedding _, under_ix_eq_asIdeal hj⟩
    obtain ⟨ι, h, -⟩ := exists_emb v P hP hu
    exact ⟨ι, h, trivial⟩
  haveI := isPrime_idealOfEmbedding ι0
  obtain ⟨g0, hg0⟩ := exists_res hι0 g
  have hst : ∀ z ∈ ix ι0, g0 • z ∈ ix ι0 := fun z hz => by
    rw [mem_embeddingPrime_iff_spectralNorm_lt_one, ArtinGaloisProofs.AlgebraicClosurePlaces.coe_smul, hg0, ← spectralNorm_eq_of_equiv]
    exact hz
  obtain ⟨k, hk⟩ := red_pow (ix ι0) (under_ix_eq_asIdeal hι0) g0 hst η0 hm (RingOfIntegers.ext h1)
  have e := root_eq (ix ι0) (under_ix_eq_asIdeal hι0) hm (by rw [← smul_pow']; exact congrArg (g0 • ·) (RingOfIntegers.ext h1))
    (by rw [← pow_mul, mul_comm, pow_mul]; exact congrArg (· ^ q ^ k) (RingOfIntegers.ext h1)) hk
  have e' : g0 η = η ^ q ^ k := congrArg (fun x : 𝓞 (FieldAlgebraicClosure F) => (x : FieldAlgebraicClosure F)) e
  refine ⟨k, fun ζ hz => ?_⟩
  rcases eq_or_ne ζ 0 with rfl | h0
  · rw [map_zero, zero_pow (pow_ne_zero k (Nat.ne_zero_of_lt (q_one v)))]
  have hz1 : ζ ^ (q ^ m - 1) = 1 := by
    refine mul_right_cancel₀ h0 ?_
    rw [← pow_succ, one_mul, show q ^ m - 1 + 1 = q ^ m by omega, hz]
  obtain ⟨i, -, rfl⟩ := (hη.map_of_injective ι0.injective).eq_pow_of_pow_eq_one hz1
  rw [map_pow, ← hg0, e', map_pow, ← pow_mul, ← pow_mul, mul_comm]

end ArtinGaloisProofs.F8T_tower
end
