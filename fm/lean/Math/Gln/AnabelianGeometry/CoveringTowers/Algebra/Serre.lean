import Gln.AnabelianGeometry.CoveringTowers.Algebra.ProjectiveDimension
import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularLocal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.RegularLocal

open IsLocalRing

universe u

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private theorem ringKrullDim_quotient_lt {x : R} (hx : x ∈ maximalIdeal R) (hR : IsSMulRegular R x) :
    ringKrullDim (R ⧸ Ideal.span {x}) < ringKrullDim R := by
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hR hx
  have hb := ringKrullDim_ne_bot (R := R)
  have ht := ringKrullDim_ne_top (R := R)
  rw [← h] at hb ht ⊢
  generalize ringKrullDim (R ⧸ Ideal.span {x}) = d at hb ht
  match d with
  | ⊥ => exact (hb rfl).elim
  | ⊤ => exact (ht rfl).elim
  | (d : ℕ) => exact_mod_cast d.lt_succ_self

theorem maximalIdeal_not_le_sq (h : ¬IsField R) : ¬maximalIdeal R ≤ maximalIdeal R ^ 2 := fun hle =>
  h <| isField_iff_maximalIdeal_eq.2 <| Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (IsNoetherian.noetherian _) (by rwa [sq] at hle) (maximalIdeal_le_jacobson _)

private theorem exists_isSMulRegular_notMem_sq {n : ℕ} (h : ProjectiveDimensionLE R (maximalIdeal R) n)
    (hF : ¬IsField R) : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular R x := by
  by_contra! H
  obtain ⟨q, rfl | hq, hle⟩ := (Ideal.subset_union_prime_finite (I := maximalIdeal R) (f := id)
      ((associatedPrimes.finite R R).insert (maximalIdeal R ^ 2)) (maximalIdeal R ^ 2) ⊥
      fun q hq h _ => (hq.resolve_left h).isPrime).1 fun x hx => by
    simp only [Set.biUnion_insert, id, biUnion_associatedPrimes_eq_compl_regular]
    exact or_iff_not_imp_left.2 (H x hx)
  · exact maximalIdeal_not_le_sq hF hle
  obtain rfl := (maximalIdeal.isMaximal R).eq_of_le hq.isPrime.ne_top hle
  obtain ⟨-, j, hj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).1 hq
  have := h.free_of_injective hj
  have : Nontrivial (maximalIdeal R) :=
    Submodule.nontrivial_iff_ne_bot.2 (mt isField_iff_maximalIdeal_eq.2 hF)
  refine one_ne_zero (hj (FaithfulSMul.eq_of_smul_eq_smul fun a : maximalIdeal R => Subtype.ext ?_))
  have ha : a.1 • (1 : R ⧸ maximalIdeal R) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 a.2
  simpa [mul_comm] using congrArg j ha

theorem of_projectiveDimensionLE {n : ℕ} (h : ProjectiveDimensionLE R (maximalIdeal R) n) :
    IsRegularLocalRing R := by
  induction hd : ringKrullDim R using WellFoundedLT.induction generalizing R with | _ d ih
  by_cases hF : IsField R
  · let := hF.toField
    infer_instance
  obtain ⟨x, hx, hx', hR⟩ := exists_isSMulRegular_notMem_sq h hF
  have := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top hx)
  have : IsLocalRing (R ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  refine of_quotient_span_singleton hR (ih _ (hd ▸ ringKrullDim_quotient_lt hx hR) ?_ rfl)
  rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  exact h.map_maximalIdeal hx hx' hR

end

theorem exists_projectiveDimensionLE (R M : Type u) [CommRing R] [IsRegularLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] : ∃ n, ProjectiveDimensionLE R M n := by
  induction hd : ringKrullDim R using WellFoundedLT.induction generalizing R M with | _ d ih
  by_cases hF : IsField R
  · let := hF.toField
    exact ⟨0, ProjectiveDimensionLE.zero_iff.2 inferInstance⟩
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 (maximalIdeal_not_le_sq hF)
  have := isDomain R
  have := quotient_span_singleton hx hx'
  have h0 := (prime_of_notMem_sq hx hx').ne_zero
  obtain ⟨e, g, hg⟩ := Module.Finite.exists_fin' R M
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x})
    (QuotSMulTop x (LinearMap.ker g))
  obtain ⟨n, hn⟩ := ih _ (hd ▸ ringKrullDim_quotient_lt hx (.of_ne_zero h0)) (R ⧸ Ideal.span {x})
    (QuotSMulTop x (LinearMap.ker g)) rfl
  exact ⟨n + 1, (ProjectiveDimensionLE.succ_iff_ker hg).2
    ((ProjectiveDimensionLE.quotSMulTop_iff hx (.of_ne_zero h0) (.of_ne_zero h0)).1 hn)⟩

theorem of_isLocalization {R : Type*} [CommRing R] [IsRegularLocalRing R] (q : Ideal R) [q.IsPrime]
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S q] : IsRegularLocalRing S := by
  obtain ⟨n, h⟩ := exists_projectiveDimensionLE R q
  have h' := (h.baseChange (Localization.AtPrime q)).of_linearEquiv
    (IsLocalizedModule.isBaseChange q.primeCompl _ (Algebra.idealMap (Localization.AtPrime q) q)).equiv
  rw [Localization.AtPrime.map_eq_maximalIdeal] at h'
  have := of_projectiveDimensionLE h'
  exact .of_ringEquiv (Localization.algEquiv q.primeCompl S).toRingEquiv

theorem isRegularRing (R : Type*) [CommRing R] [IsRegularLocalRing R] : IsRegularRing R :=
  isRegularRing_iff.2 fun q _ => of_isLocalization q _

end MainClauses.AnabelianReciprocity.Tower.RegularLocal
