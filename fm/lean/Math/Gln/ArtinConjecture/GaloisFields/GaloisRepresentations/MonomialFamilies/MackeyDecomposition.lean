import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.Unramified
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialTensorDual₂
open DworkFamily.St (Fld Qb)
open ArtinGalois.BaseChangeIntermediate

theorem exists_fld {E : Fld} (M : Fld) [NumberField E] [NumberField M] (a : Algebra E M) :
    ∃ (M' : Fld) (h : E ≤ M') (e : M ≃+* M'), ∀ x : E, e (letI := a; algebraMap E M x) = IntermediateField.inclusion h x := by
  letI := a
  haveI : IsScalarTower ℚ E M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Module.Finite E M := Module.Finite.of_restrictScalars_finite ℚ E M
  haveI : Algebra.IsAlgebraic E M := Algebra.IsAlgebraic.of_finite E M
  let σ : M →ₐ[E] Qb := IsAlgClosed.lift
  let τ : M →ₐ[ℚ] Qb := σ.toRingHom.toRatAlgHom
  have hx : ∀ x : E, τ (algebraMap E M x) = (x : Qb) := fun x => σ.commutes x
  refine ⟨τ.fieldRange, fun z hz => ⟨algebraMap E M ⟨z, hz⟩, hx ⟨z, hz⟩⟩,
    (AlgEquiv.ofInjectiveField τ).toRingEquiv, fun x => Subtype.ext ?_⟩
  exact hx x

theorem dec_embed {F E' E : Fld} [NumberField F] [NumberField E'] [NumberField E] (h' : F ≤ E') (h : F ≤ E) :
    letI := ArtinGalois.Top.alg h'; letI := ArtinGalois.Top.alg h
    ∃ d : Dec F E' E, ∀ i, ∃ hi : E ≤ d.M i, d.a₂ i = ArtinGalois.Top.alg hi := by
  letI := ArtinGalois.Top.alg h'
  letI := ArtinGalois.Top.alg h
  obtain ⟨d⟩ := (ArtinGalois.EN.nMackey_holds F E' E).1
  choose M' hM e he using fun i => letI := d.nf i; exists_fld (d.M i) (d.a₂ i)
  refine ⟨
    { r := d.r
      M := M'
      nf := fun i => letI := d.nf i; NumberField.of_ringEquiv (d.M i) (M' i) (e i)
      a₁ := fun i => ((e i).toRingHom.comp (letI := d.a₁ i; algebraMap E' (d.M i))).toAlgebra
      a₂ := fun i => ArtinGalois.Top.alg (hM i)
      comm := fun i x => ?_
      univ := ?_ }, fun i => ⟨hM i, rfl⟩⟩
  · show e i _ = IntermediateField.inclusion (hM i) _
    rw [← he]
    exact congrArg (e i) (d.comm i x)
  · intro N _ σ₁ σ₂ hσ
    obtain ⟨⟨i, g⟩, ⟨g1, g2⟩, huniq⟩ := d.univ N σ₁ σ₂ hσ
    refine ⟨⟨i, g.comp (e i).symm.toRingHom⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← g1]
      ext x
      exact congrArg g ((e i).symm_apply_apply _)
    · rw [← g2]
      ext x
      show g ((e i).symm (IntermediateField.inclusion (hM i) x)) = _
      rw [← he, RingEquiv.symm_apply_apply]
      rfl
    · rintro ⟨j, k⟩ ⟨k1, k2⟩
      have := huniq ⟨j, k.comp (e j).toRingHom⟩ ⟨k1, ?_⟩
      · cases this
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext x
        exact congrArg k ((e _).apply_symm_apply x).symm
      · rw [← k2]
        ext x
        exact congrArg k (he j x)

end ArtinGaloisProofs.MonomialTensorDual₂
