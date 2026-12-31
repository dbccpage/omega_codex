import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem exists_eq_div_of_integral_fraction {R E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field E]
    (φ : R →+* E) (hφ : Function.Injective φ) (r s : R) (P : R[X]) (hP : P.Monic)
    (h0 : P.eval₂ φ (φ r / φ s) = 0) : ∃ q, φ q = φ r / φ s := by
  let ψ : FractionRing R →+* E := IsFractionRing.lift hφ
  have hc : ∀ a, ψ (algebraMap R _ a) = φ a := fun a => IsFractionRing.lift_algebraMap hφ a
  have hcomp : ψ.comp (algebraMap R _) = φ := RingHom.ext hc
  have hx : ψ (algebraMap R _ r / algebraMap R _ s) = φ r / φ s := by rw [map_div₀, hc, hc]
  have hi : IsIntegral R (algebraMap R (FractionRing R) r / algebraMap R _ s) := by
    refine ⟨P, hP, ψ.injective ?_⟩
    rw [hom_eval₂, hcomp, hx, h0, map_zero]
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact ⟨q, by rw [← hc q, hq, hx]⟩

private theorem exists_aeval_eq_of_isIntegral_mem_adjoin {K E A : Type*} [Field K] [Field E] [Algebra K E] [CommRing A]
    [Algebra A E] (w v : E) (hA : ∀ a : A, ∃ q : K[X], aeval w q = algebraMap A E a)
    (hv : v ∈ IntermediateField.adjoin K {w}) (hi : IsIntegral A v) :
    ∃ q : K[X], aeval w q = v := by
  by_cases hw : IsAlgebraic K w
  · have h1 : v ∈ (IntermediateField.adjoin K {w}).toSubalgebra := hv
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hw,
      Algebra.adjoin_singleton_eq_range_aeval] at h1
    exact h1
  · have hinj : Function.Injective (aeval w : K[X] →ₐ[K] E) := transcendental_iff_injective.1 hw
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K v).1 hv
    obtain ⟨p, hp, h0⟩ := hi
    let φ : K[X] →+* E := (aeval w : K[X] →ₐ[K] E).toRingHom
    have hl : p.map (algebraMap A E) ∈ lifts φ := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map]
      exact hA _
    obtain ⟨P, hP, -, hm⟩ := lifts_and_degree_eq_and_monic hl (hp.map _)
    refine exists_eq_div_of_integral_fraction φ hinj r s P hm ?_
    rw [eval₂_eq_eval_map, hP, ← eval₂_eq_eval_map]
    exact h0

theorem fixedElementQuotientFact2_holds : FixedElementQuotientFact2 := by
  intro h w v ht hv hi
  refine exists_aeval_eq_of_isIntegral_mem_adjoin (A := Algebra.adjoin ℚ {tt}) w v ?_ hv hi
  rintro ⟨a, ha⟩
  change ∃ q : Qb[X], aeval w q = a
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨h, ht.trans (Set.mem_singleton_iff.1 hx).symm⟩
  | algebraMap r => exact ⟨C (r : Qb), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, map_mul _ _ _⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
