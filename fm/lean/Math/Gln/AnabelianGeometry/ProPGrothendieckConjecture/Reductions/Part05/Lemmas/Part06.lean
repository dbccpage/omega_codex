import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02

noncomputable section
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix IntegersInComplex AutomorphismCondition₂)
theorem kf_holds : KF := by
  intro p _ K _ κ
  let φ : Qb →+* PadicAlgCl p := κ.toRingHom.comp (algebraMap Qb ℂ)
  let F : IntermediateField ℚ Qb := (K.comap φ).toIntermediateField fun x => by simp
  have on : ∀ y ∈ K, ∃ x : Qb, κ x = y := fun y m => ⟨⟨κ.symm y, mem_algebraicClosure_iff.2
    ((Algebra.IsAlgebraic.isAlgebraic (⟨y, m⟩ : K)).algHom (κ.symm.toRingHom.comp K.subtype).toRatAlgHom)⟩, κ.apply_symm_apply y⟩
  let ψ : F →+* K := (φ.comp (algebraMap F Qb)).codRestrict K fun x => x.2
  let i := RingEquiv.ofBijective ψ ⟨ψ.injective, fun y => (on y y.2).elim fun x e => ⟨⟨x, show κ x ∈ K from e ▸ y.2⟩, Subtype.ext e⟩⟩
  have e : ∀ x : F, algebraMap K _ (i x) = κ (algebraMap F ℂ x) := fun _ => rfl
  refine ⟨F, NumberField.of_ringEquiv K F i.symm, i,
    { toFun := fun σ => AlgEquiv.ofRingEquiv (f := κ.symm.trans (σ.toRingEquiv.trans κ)) fun y => by
        obtain ⟨x, rfl⟩ := i.surjective y
        simp [e]
      invFun := fun σ => AlgEquiv.ofRingEquiv (f := κ.trans (σ.toRingEquiv.trans κ.symm)) fun x => by
        rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq, ← e]
        exact σ.commutes _
      left_inv := fun σ => AlgEquiv.ext fun x => by simp
      right_inv := fun σ => AlgEquiv.ext fun x => by simp
      map_mul' := fun σ τ => AlgEquiv.ext fun x => by simp }, fun _ => Iff.rfl, on, fun σ x => by simp⟩
end ProPGrothendieck.GrothendieckReductions.S
