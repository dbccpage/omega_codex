import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical IntermediateField IntermediateField.algebraAdjoinAdjoin

namespace PadicSections.G.FieldIsomorphismExtension

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem iso_ext (hXs : PlaceDivisorTenthStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {N : ℕ} (rx ry : Fin N → Ω)
    (hker : ∀ P : MvPolynomial (Fin N) (k0 K k Ω), MvPolynomial.aeval rx P = 0 ↔
      MvPolynomial.aeval ry P = 0) :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ k0 K k Ω, σ a = a) ∧ ∀ i, σ (rx i) = ry i := by
  set F := k0 K k Ω
  have hAeq : (MvPolynomial.aeval (R := F) rx).range = Algebra.adjoin F (Set.range rx) := (Algebra.adjoin_range_eq_range_aeval F rx).symm
  let f : MvPolynomial (Fin N) F →ₐ[F] Algebra.adjoin F (Set.range rx) :=
    (Subalgebra.equivOfEq _ _ hAeq).toAlgHom.comp (MvPolynomial.aeval (R := F) rx).rangeRestrict
  have hfv : ∀ P, ((f P : Algebra.adjoin F (Set.range rx)) : Ω) = MvPolynomial.aeval rx P := fun P => rfl
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hAeq).surjective.comp (AlgHom.rangeRestrict_surjective _)
  have H : RingHom.ker f.toRingHom ≤ RingHom.ker (MvPolynomial.aeval (R := F) ry).toRingHom := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have h1 := congrArg Subtype.val ha
    exact (hker a).1 (by simpa [hfv] using h1)
  let τ := AlgHom.liftOfSurjective f hf (MvPolynomial.aeval (R := F) ry) H
  have hτ : ∀ P, τ (f P) = MvPolynomial.aeval ry P := fun P => AlgHom.liftOfSurjective_apply _ _ _ _ P
  have hτi : Function.Injective τ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := hf a
    rw [hτ] at ha
    apply Subtype.ext
    rw [hfv]
    exact (hker P).2 ha
  let φE : IntermediateField.adjoin F (Set.range rx) →ₐ[F] Ω :=
    IsFractionRing.liftAlgHom (K := IntermediateField.adjoin F (Set.range rx)) hτi
  have hφA : ∀ a : Algebra.adjoin F (Set.range rx),
      φE (algebraMap (Algebra.adjoin F (Set.range rx)) (IntermediateField.adjoin F (Set.range rx)) a) = τ a :=
    fun a => IsFractionRing.lift_algebraMap hτi a
  have hfg : (IntermediateField.adjoin F (Set.range rx)).FG := ⟨Finset.univ.image rx, by simp⟩
  have : Algebra.EssFiniteType F (IntermediateField.adjoin F (Set.range rx)) := IntermediateField.essFiniteType_iff.mpr hfg
  have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have : Algebra.IsAlgebraic K F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).isAlgebraic
  have : FinTrdeg K (IntermediateField.adjoin F (Set.range rx)) :=
    FinTrdeg.trans K F (IntermediateField.adjoin F (Set.range rx))
  have htr : Algebra.trdeg K ((IntermediateField.adjoin F (Set.range rx)).restrictScalars K) < Cardinal.aleph0 :=
    trdeg_lt_aleph0 K (IntermediateField.adjoin F (Set.range rx))
  obtain ⟨σ, hσ⟩ := hXs p K k Ω hp hU ((IntermediateField.adjoin F (Set.range rx)).restrictScalars K) htr (φE.restrictScalars K)
  refine ⟨σ, fun a ha => ?_, fun i => ?_⟩
  · have haE : a ∈ IntermediateField.adjoin F (Set.range rx) :=
      IntermediateField.algebraMap_mem _ (⟨a, ha⟩ : F)
    have := hσ ⟨a, haE⟩
    rw [this]
    exact φE.commutes ⟨a, ha⟩
  · have hiA : rx i ∈ Algebra.adjoin F (Set.range rx) := Algebra.subset_adjoin ⟨i, rfl⟩
    have hiE : rx i ∈ IntermediateField.adjoin F (Set.range rx) := IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
    have e1 : (⟨rx i, hiE⟩ : IntermediateField.adjoin F (Set.range rx)) =
        algebraMap (Algebra.adjoin F (Set.range rx)) (IntermediateField.adjoin F (Set.range rx)) ⟨rx i, hiA⟩ := Subtype.ext rfl
    have e2 : (⟨rx i, hiA⟩ : Algebra.adjoin F (Set.range rx)) = f (MvPolynomial.X i) := Subtype.ext (by rw [hfv]; simp)
    have := hσ ⟨rx i, hiE⟩
    rw [this]
    change φE ⟨rx i, hiE⟩ = ry i
    rw [e1, hφA, e2, hτ]
    simp

end PadicSections.G.FieldIsomorphismExtension
