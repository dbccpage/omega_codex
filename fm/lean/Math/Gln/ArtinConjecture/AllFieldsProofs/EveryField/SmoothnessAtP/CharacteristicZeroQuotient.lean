import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.Unobstructed
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.JacobianCriterion
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}

theorem isCompleteNoetherianLocal_quotient_prime (𝔭 : Ideal (𝒰 O D.K n)) [𝔭.IsPrime] (m : sols O n S ≤ 𝔭) : IsCNL (𝒰 O D.K n ⧸ 𝔭) := by
  have : IsNoetherianRing (𝒰 O D.K n ⧸ 𝔭) := isNoetherianRing_of_surjective _ _ (Ideal.Quotient.factor m) fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩
  exact Ser.isCompleteNoetherianLocal_series_quotient (Ideal.IsPrime.ne_top ‹_›)

theorem charZero_fractionRing_quotient (𝔭 : Ideal (𝒰 O D.K n)) [𝔭.IsPrime] (hp : (p : 𝒰 O D.K n) ∉ 𝔭) : CharZero (FractionRing (𝒰 O D.K n ⧸ 𝔭)) := by
  refine charZero_of_inj_zero fun N hN => ?_
  have h1 : ((N : 𝒰 O D.K n ⧸ 𝔭)) = 0 :=
    IsFractionRing.injective (𝒰 O D.K n ⧸ 𝔭) (FractionRing (𝒰 O D.K n ⧸ 𝔭)) (by rw [map_natCast, map_zero]; exact hN)
  rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem] at h1
  by_contra hN0
  have pp : p.Prime := Fact.out
  obtain ⟨k, M, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p pp.ne_one
  push_cast at h1
  rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h | h
  · exact hp (Ideal.IsPrime.mem_of_pow_mem ‹_› k h)
  · have hu : IsUnit (M : O) := by
      by_contra hM'
      have hm : (M : O) ∈ maximalIdeal O := hM'
      obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd pp).2 hM)
      have e' := congrArg (Int.cast : ℤ → O) e
      push_cast at e'
      exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2
        (e' ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ IsScal.p_mem) (Ideal.mul_mem_left _ _ hm)))
    have hu' : IsUnit (M : 𝒰 O D.K n) := by simpa using hu.map (algebraMap O (𝒰 O D.K n))
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h hu')

theorem prime_mem_maximalIdeal_quotient (𝔭 : Ideal (𝒰 O D.K n)) [𝔭.IsPrime] [IsLocalRing (𝒰 O D.K n ⧸ 𝔭)] :
    (p : 𝒰 O D.K n ⧸ 𝔭) ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔭) := by
  have h : (p : 𝒰 O D.K n) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by simpa using IsScal.p_mem (p := p) (O := O))
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  simpa using map_nonunit (Ideal.Quotient.mk 𝔭) _ h

end ArtinAllFieldsProofs.LiftingAtP
