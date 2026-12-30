import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.SeparableFixedField

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A] [Algebra.IsAlgebraic L A]

theorem finiteDimensional_separableFixedField (N : Subgroup (A ≃ₐ[L] A)) (hN : IsOpen (N : Set (A ≃ₐ[L] A))) :
    FiniteDimensional L (separableFixedField N) := by
  obtain ⟨E0, hE0f, hE0⟩ := (krullTopology_mem_nhds_one_iff L A _).1 (hN.mem_nhds N.one_mem)
  have hle : separableFixedField N ≤ E0 := separableFixedField_le E0 (fun g hg => hE0 hg)
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

theorem isGalois_separableFixedField (N : Subgroup (A ≃ₐ[L] A)) (hNn : N.Normal) :
    IsGalois L (separableFixedField N) := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  have : Normal L A := IsAlgClosure.normal L A
  have : IsGalois L (separableClosure L A) := separableClosure.isGalois L A
  have hsep : Algebra.IsSeparable L (separableFixedField N) :=
    (le_separableClosure_iff L A _).1 inf_le_right
  have hnorm : Normal L (separableFixedField N) := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro f
    rintro _ ⟨x, hx, rfl⟩
    let τ : A ≃ₐ[L] A := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
    have hτ : ∀ y, τ y = f y := fun _ => rfl
    replace hx : x ∈ separableFixedField N := hx
    show f x ∈ separableFixedField N
    rw [mem_sepFix] at hx ⊢
    refine ⟨fun u hu => ?_, ?_⟩
    · have hc : τ⁻¹ * u * τ ∈ N := by
        simpa using hNn.conj_mem u hu τ⁻¹
      have := hx.1 _ hc
      rw [← hτ]
      have h2 := congrArg τ this
      simpa [AlgEquiv.mul_apply] using h2
    · have hLs : (separableClosure L A).map f = separableClosure L A :=
        (IntermediateField.normal_iff_forall_map_eq.1 inferInstance) f
      have hm : f x ∈ (separableClosure L A).map f := ⟨x, (mem_separableClosure_iff).2 hx.2, rfl⟩
      rw [hLs] at hm
      exact (mem_separableClosure_iff).1 hm
  exact ⟨⟩

theorem finrank_separableFixedField_eq_pow (l : ℕ) (hl : l.Prime) (N : Subgroup (A ≃ₐ[L] A))
    (hN : IsOpen (N : Set (A ≃ₐ[L] A))) (hNn : N.Normal)
    (hpow : ∀ si : A ≃ₐ[L] A, ∃ a : ℕ, si ^ (l ^ a) ∈ N) :
    ∃ a : ℕ, Module.finrank L (separableFixedField N) = l ^ a := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  have : Normal L A := IsAlgClosure.normal L A
  haveI := finiteDimensional_separableFixedField N hN
  haveI := isGalois_separableFixedField N hNn
  haveI : Fact l.Prime := ⟨hl⟩
  set M := separableFixedField N
  have hp : IsPGroup l (M ≃ₐ[L] M) := by
    intro g
    obtain ⟨si, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := M) A g
    obtain ⟨a, ha⟩ := hpow si
    refine ⟨a, ?_⟩
    rw [← map_pow]
    ext y
    rw [AlgEquiv.restrictNormalHom_apply]
    exact ((mem_sepFix.1 y.2).1 _ ha)
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  exact ⟨n, (IsGalois.card_aut_eq_finrank L M).symm.trans hn⟩

end G
end PadicSections
