import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceStatements

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Polynomial

theorem isIntegral_of_forall_mem_valuationSubring_over {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F) (f : L)
    (hf : ∀ V : ValuationSubring L, V.comap (algebraMap F L) = A → f ∈ V) :
    letI : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
    IsIntegral A f := by
  let _ : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  by_contra hni
  have hf0 : f ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  letI : Invertible f⁻¹ := invertibleOfNonzero (inv_ne_zero hf0)
  let B := Algebra.adjoin A ({f⁻¹} : Set L)
  have hJ : (IsLocalRing.maximalIdeal A).map (algebraMap A B) ⊔
      Ideal.span {(⟨f⁻¹, Algebra.subset_adjoin rfl⟩ : B)} ≠ ⊤ := by
    intro eq
    obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top (f⁻¹)
      (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal.isMaximal A).ne_top eq
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    apply hni
    have hinv : ⅟(f⁻¹) = f := by rw [invOf_eq_inv, inv_inv]
    rw [hinv] at hpx
    refine ⟨Polynomial.C H.unit⁻¹.1 * p, ?_, ?_⟩
    · simp [Polynomial.Monic]
    · rw [← Polynomial.aeval_def, map_mul, hpx, mul_zero]
  obtain ⟨V, hV1, hV2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) _ hJ
  have hfV : f ∉ V := by
    have h := hV2 ⟨_, le_add_self (α := Ideal B) (Ideal.subset_span rfl), rfl⟩
    exact (V.inv_mem_nonunits_iff.mp h).resolve_left hf0
  apply hfV
  apply hf
  have hAV : ∀ r : A, algebraMap F L (r : F) ∈ V := fun r =>
    hV1 (B.algebraMap_mem r)
  have hmV : ∀ r : A, r ∈ IsLocalRing.maximalIdeal A → algebraMap F L (r : F) ∈ V.nonunits := by
    intro r hr
    exact hV2 ⟨algebraMap A B r, le_self_add (α := Ideal B) (Ideal.mem_map_of_mem _ hr), rfl⟩
  ext z
  constructor
  · intro hz
    by_contra hzA
    have hz0 : z ≠ 0 := by rintro rfl; exact hzA A.zero_mem
    have hzn : z⁻¹ ∈ A.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact Or.inr hzA
    obtain ⟨hzi, hzm⟩ := A.mem_nonunits_iff_exists_mem_maximalIdeal.mp hzn
    have h1 := hmV _ hzm
    simp only [map_inv₀] at h1
    rcases V.inv_mem_nonunits_iff.mp h1 with h | h
    · exact hz0 ((map_eq_zero_iff _ (algebraMap F L).injective).mp h)
    · exact h hz
  · intro hz
    exact hAV ⟨z, hz⟩

theorem traceIntegralAtPlace_holds : TraceIntegralAtPlace := by
  intro ka K _ _ _ _ _hK a _ha f x hf
  let F' := IntermediateField.adjoin ka ({a} : Set K)
  let A : ValuationSubring F' := x.1.comap (algebraMap F' K)
  let _ : Algebra A K := ((algebraMap F' K).comp (algebraMap A F')).toAlgebra
  have hint : IsIntegral A f := by
    refine isIntegral_of_forall_mem_valuationSubring_over A f (fun V hV => ?_)
    by_cases hVt : V = ⊤
    · rw [hVt]; exact ValuationSubring.mem_top f
    have hka : ∀ c : ka, algebraMap ka K c ∈ V := by
      intro c
      have h1 : algebraMap ka F' c ∈ A := by
        show algebraMap F' K (algebraMap ka F' c) ∈ x.1
        rw [← IsScalarTower.algebraMap_apply]; exact x.2.1 c
      rw [← hV] at h1
      have h2 : algebraMap F' K (algebraMap ka F' c) ∈ V := h1
      rwa [← IsScalarTower.algebraMap_apply] at h2
    let x' : B.HPlace ka K := ⟨V, hka, hVt⟩
    refine hf x' (fun z hz => ?_)
    have h3 : (⟨z, hz⟩ : F') ∈ A ↔ (⟨z, hz⟩ : F') ∈ V.comap (algebraMap F' K) := by rw [hV]
    exact h3
  by_cases hfin : FiniteDimensional F' K
  · have _ : IsScalarTower A F' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h1 : IsIntegral A (Algebra.trace F' K f) := Algebra.isIntegral_trace hint
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    have h2 : (Algebra.trace F' K f) ∈ A := by rw [← hy]; exact y.2
    exact h2
  · have h0 : Algebra.trace F' K f = 0 := by
      rw [Algebra.trace_eq_zero_of_not_exists_basis]
      · rfl
      · rintro ⟨s, ⟨b⟩⟩
        exact hfin (Module.Finite.of_basis b)
    show ((Algebra.trace F' K f : F') : K) ∈ x.1
    rw [h0]; exact x.1.zero_mem
