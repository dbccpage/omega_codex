import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.DifferentialSum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeDifferential
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem orbit_shift (U : Subgroup (FiniteAdelicGL₁₁ D)) (c : FiniteAdelicGL₁₁ D ⧸ U) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U) :
    (Quotient.out ((⟨u, hu⟩ : U) • c))⁻¹ * u * Quotient.out c ∈ U := by
  have e : ((Quotient.out ((⟨u, hu⟩ : U) • c) : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = ((u * Quotient.out c : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) := by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [mul_assoc]
  exact QuotientGroup.eq.1 e

theorem hk_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D)
    (hfin : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite) (k : ℕ) (ω : Alt D V k) (hω : ω ∈ Om D j ρi U k) :
    ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin k ω ∈ Om D j ρi U k := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
  · funext y
    rw [heckeOperator_cochain_apply]
    simp [hω.1 X hX]
  · have e : (fun Y : RealLieAlgebraCoordinates D j => ℓ (ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin k ω X (x * ex D j Y))) =
        fun Y => ∑ c ∈ hfin.toFinset, ℓ (ω X (x * adelicOfFinitePart D (Quotient.out c) * ex D j Y)) := by
      funext Y; rw [heckeOperator_cochain_apply, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ex_comm D j x _ (adelicInfinitePart_finiteAdelicLift D _)]
    show ContDiff ℝ _ _
    rw [e]
    exact ContDiff.sum (fun c _ => hω.2.1 X ℓ (x * adelicOfFinitePart D (Quotient.out c)))
  · obtain ⟨hi, hf⟩ := (isFinPartA_iff_infinitePart_finitePart D u h).1 hh
    rw [heckeOperator_cochain_apply, heckeOperator_cochain_apply]
    have key : ∀ c : FiniteAdelicGL₁₁ D ⧸ U, ω X (x * h * adelicOfFinitePart D (Quotient.out c)) =
        ω X (x * adelicOfFinitePart D (Quotient.out ((⟨u, hu⟩ : U) • c))) := by
      intro c
      set y := Quotient.out c
      set y' := Quotient.out ((⟨u, hu⟩ : U) • c)
      have hz : IsFinPartA D (y'⁻¹ * u * y) ((adelicOfFinitePart D y')⁻¹ * h * adelicOfFinitePart D y) :=
        (isFinPartA_iff_infinitePart_finitePart D _ _).2 ⟨by simp only [map_mul, map_inv, adelicInfinitePart_finiteAdelicLift, hi, inv_one, one_mul],
          by simp only [map_mul, map_inv, finitePart_finiteAdelicLift, hf]⟩
      have e : x * h * adelicOfFinitePart D y = x * adelicOfFinitePart D y' * ((adelicOfFinitePart D y')⁻¹ * h * adelicOfFinitePart D y) := by group
      rw [e]
      exact hω.2.2.1 X _ (orbit_shift D U c u hu) _ _ hz
    simp_rw [key]
    refine Finset.sum_nbij' (fun c => (⟨u, hu⟩ : U) • c) (fun c => (⟨u, hu⟩ : U)⁻¹ • c) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [Set.Finite.mem_toFinset] at hc ⊢
      exact MulAction.mapsTo_smul_orbit _ _ hc
    · intro c hc
      rw [Set.Finite.mem_toFinset] at hc ⊢
      exact MulAction.mapsTo_smul_orbit _ _ hc
    · intro c _; exact inv_smul_smul _ _
    · intro c _; simp
    · intro c _; rfl
  · have h1 : adelicFinitePart D h = 1 := (finOne_iff D h).1 hh.1
    rw [heckeOperator_cochain_apply, heckeOperator_cochain_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hω.2.2.2 κ hk h hh X, mul_assoc, mul_assoc, comm_parts D h1 (adelicInfinitePart_finiteAdelicLift D _)]

theorem dual_ext {V : Type} [AddCommGroup V] [Module ℂ V] {v w : V} (h : ∀ ℓ : Module.Dual ℂ V, ℓ v = ℓ w) :
    v = w := by
  rw [← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff ℂ (v - w)).1 (fun ℓ => by rw [map_sub, h ℓ, sub_self])

end ArtinGaloisProofs.CochainHeckeDifferential
