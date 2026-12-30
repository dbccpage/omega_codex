import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.DecompositionGroupOrder

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [IsGalois F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] isDedekindDomain_integralClosure_place isFractionRing_integralClosure_place finite_integralClosure_place isTorsionFree_integralClosure

theorem places_above_galois_exists_finite_ramification :
    (∃ Q : HPlace K F, LNormA_res (F' := F') Q = P) ∧
      {Q : HPlace K F | LNormA_res (F' := F') Q = P}.Finite ∧
      ∃ e f : ℕ, 1 ≤ e ∧
        (∀ (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P),
          (heightOnePrimeOfPlaceAbove P Q hQ).asIdeal.ramificationIdx P.1 = e) ∧
        (∀ (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P),
          (heightOnePrimeOfPlaceAbove P Q hQ).asIdeal.inertiaDeg P.1 = f) ∧
        {Q : HPlace K F | LNormA_res (F' := F') Q = P}.ncard * (e * f) = Module.finrank F' F := by
  classical
  let B := integralClosure P.1 F
  letI := IsIntegralClosure.MulSemiringAction P.1 F' F B
  haveI : Module.Free P.1 B := Module.free_of_finite_type_torsion_free'
  haveI : IsGaloisGroup (F ≃ₐ[F'] F) P.1 B := IsGaloisGroup.of_isFractionRing _ P.1 B F' F
  haveI : FaithfulSMul P.1 B := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y h
    have h2 := congrArg (algebraMap B F) h
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply P.1 F' F, IsScalarTower.algebraMap_apply P.1 F' F] at h2
    exact Subtype.ext ((algebraMap F' F).injective h2)
  set p := IsLocalRing.maximalIdeal P.1
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  let S := {Q : HPlace K F | LNormA_res (F' := F') Q = P}
  let φ : HPlace K F → Ideal B := fun Q =>
    if h : LNormA_res (F' := F') Q = P then (heightOnePrimeOfPlaceAbove P Q h).asIdeal else ⊥
  have hφ : ∀ Q (h : LNormA_res (F' := F') Q = P), φ Q = (heightOnePrimeOfPlaceAbove P Q h).asIdeal :=
    fun Q h => dif_pos h
  have himg : φ '' S = Ideal.primesOver p B := by
    ext q
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [hφ Q hQ]
      exact ⟨(heightOnePrimeOfPlaceAbove P Q hQ).isPrime, LNormC_liesOver (O := P.1) _⟩
    · rintro ⟨hq, hlo⟩
      have hne : q ≠ ⊥ := by
        rintro rfl
        apply hp0
        rw [hlo.over]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective P.1 B)
      let v : HeightOneSpectrum B := ⟨q, hq, hne⟩
      refine ⟨placeAboveOfHeightOnePrime P v, placeAboveOfHeightOnePrime_restrict P v, ?_⟩
      rw [hφ _ (placeAboveOfHeightOnePrime_restrict P v), heightOnePrimeOfPlaceAbove_Q]
  have hinj : Set.InjOn φ S := by
    intro Q hQ Q' hQ' h
    rw [hφ Q hQ, hφ Q' hQ'] at h
    rw [← placeAboveOfHeightOnePrime_v P Q hQ, ← placeAboveOfHeightOnePrime_v P Q' hQ']
    congr 1
    exact HeightOneSpectrum.ext h
  have hfin : S.Finite :=
    Set.Finite.of_finite_image (by rw [himg]; exact IsDedekindDomain.primesOver_finite p B) hinj
  have hcard : S.ncard = (Ideal.primesOver p B).ncard := by
    rw [← himg, hinj.ncard_image]
  refine ⟨?_, hfin, Ideal.ramificationIdxIn p B, Ideal.inertiaDegIn p B,
    Nat.one_le_iff_ne_zero.2 (Ideal.ramificationIdxIn_ne_zero (F ≃ₐ[F'] F) (p := p)), ?_, ?_, ?_⟩
  · obtain ⟨q, hqm, hqlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p
    have hq : q ∈ φ '' S := by rw [himg]; exact ⟨hqm.isPrime, hqlo⟩
    obtain ⟨Q, hQ, -⟩ := hq
    exact ⟨Q, hQ⟩
  · intro Q hQ
    haveI := (heightOnePrimeOfPlaceAbove P Q hQ).isPrime
    haveI : (heightOnePrimeOfPlaceAbove P Q hQ).asIdeal.LiesOver p := LNormC_liesOver (O := P.1) _
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx p _ (F ≃ₐ[F'] F)).symm
  · intro Q hQ
    haveI := (heightOnePrimeOfPlaceAbove P Q hQ).isPrime
    haveI : (heightOnePrimeOfPlaceAbove P Q hQ).asIdeal.LiesOver p := LNormC_liesOver (O := P.1) _
    exact (Ideal.inertiaDegIn_eq_inertiaDeg p _ (F ≃ₐ[F'] F)).symm
  · change S.ncard * _ = _
    rw [hcard, Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B (F ≃ₐ[F'] F),
      IsGalois.card_aut_eq_finrank]

end

end G
end PadicSections
