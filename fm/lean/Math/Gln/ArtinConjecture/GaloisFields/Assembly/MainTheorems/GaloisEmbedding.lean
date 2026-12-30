import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.top_emb
open DworkFamily.St

def rangeEquiv {F : Type} [Field F] [Algebra ℚ F] (ψ : F →ₐ[ℚ] Qb) : F ≃ₐ[ℚ] ψ.fieldRange :=
  AlgEquiv.ofInjectiveField ψ

lemma galoisOverRat_of_isGalois (k : Fld) [IsGalois ℚ k] : ArtinGalois.Top.GalQ k := by
  refine ⟨bot_le, fun g _ h hh => ?_⟩
  show g * h * g⁻¹ ∈ k.fixingSubgroup
  have hh' := (IntermediateField.mem_fixingSubgroup_iff k h).1 hh
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hmem : g.symm x ∈ k :=
    IntermediateField.normal_iff_forall_map_le'.1 (inferInstance : Normal ℚ k) g.symm ⟨x, hx, rfl⟩
  show g (h (g.symm x)) = x
  rw [hh' _ hmem, AlgEquiv.apply_symm_apply]

lemma galoisOverRat_fieldRange {F : Type} [Field F] [Algebra ℚ F] (ψ : F →ₐ[ℚ] Qb) (h : IsGalois ℚ F) :
    ArtinGalois.Top.GalQ ψ.fieldRange := by
  have := h
  have : IsGalois ℚ ψ.fieldRange := IsGalois.of_algEquiv (rangeEquiv ψ)
  exact galoisOverRat_of_isGalois _

end ArtinGaloisProofs.top_emb

namespace ArtinGalois.TopJ
open DworkFamily.St

theorem nEmb_holds : EmbeddingInAlgebraicClosure := by
  intro F K _ _ _ _ _
  let φ : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let ψ : F →ₐ[ℚ] Qb := (φ.toRingHom.comp (algebraMap F K)).toRatAlgHom
  let e := ArtinGaloisProofs.top_emb.rangeEquiv ψ
  let e' := ArtinGaloisProofs.top_emb.rangeEquiv φ
  refine ⟨ψ.fieldRange, φ.fieldRange, NumberField.of_ringEquiv (e := e.toRingEquiv),
    NumberField.of_ringEquiv (e := e'.toRingEquiv), ?_, e.toRingEquiv, e'.toRingEquiv,
    fun _ => rfl, ArtinGaloisProofs.top_emb.galoisOverRat_fieldRange ψ, ArtinGaloisProofs.top_emb.galoisOverRat_fieldRange φ⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨algebraMap F K x, rfl⟩

end ArtinGalois.TopJ
