import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Descent.AutomorphismLifting

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.De
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
set_option linter.style.haveILetI false

theorem finite_quotient_descends_to_galois_extension : Desc_Cut := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ Q _ _ φ S hlc hsurj hine
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  haveI : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  haveI : IsGalois M Ω := inferInstance
  have hopen : (φ.ker : Set (Ω ≃ₐ[M] Ω)) ∈ nhds 1 := by
    have h1 : IsOpen (φ ⁻¹' {1}) := hlc.isOpen_fiber 1
    exact h1.mem_nhds (by simp)
  obtain ⟨E, hEfd, hE⟩ := (krullTopology_mem_nhds_one_iff M Ω _).1 hopen
  letI : Algebra (RatFunc k) Ω := ((algebraMap M Ω).comp (algebraMap (RatFunc k) M)).toAlgebra
  haveI : IsScalarTower (RatFunc k) M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc k) E := Module.Finite.trans M E
  haveI : Algebra.IsAlgebraic (RatFunc k) Ω := Algebra.IsAlgebraic.trans (RatFunc k) M Ω
  haveI : IsAlgClosure (RatFunc k) Ω := ⟨IsAlgClosure.isAlgClosed M, inferInstance⟩
  haveI : Normal (RatFunc k) Ω := IsAlgClosure.normal (RatFunc k) Ω
  haveI : IsScalarTower (RatFunc k) E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let N := IntermediateField.normalClosure (RatFunc k) E Ω
  have hEN : ∀ x ∈ E, x ∈ N := fun x hx =>
    (IsScalarTower.toAlgHom (RatFunc k) E Ω).fieldRange_le_normalClosure ⟨⟨x, hx⟩, rfl⟩
  have hMN : ∀ m : M, algebraMap M Ω m ∈ N := fun m => hEN _ (E.algebraMap_mem m)
  letI iMN : Algebra M N := ((algebraMap M Ω).codRestrict N hMN).toAlgebra
  haveI : IsScalarTower M N Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (RatFunc k) M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI iKN : Algebra k N := ((algebraMap (RatFunc k) N).comp (algebraMap k (RatFunc k))).toAlgebra
  haveI : IsScalarTower k (RatFunc k) N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k M N := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    show algebraMap M Ω (algebraMap (RatFunc k) M (algebraMap k (RatFunc k) c)) = algebraMap M Ω (algebraMap k M c)
    congr 1
    exact (IsScalarTower.algebraMap_apply k (RatFunc k) M c).symm
  haveI : IsGalois (RatFunc k) N := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  haveI : Normal M N := Normal.tower_top_of_normal (RatFunc k) M N
  haveI : IsGalois N Ω := IsGalois.tower_top_of_isGalois M N Ω
  let r : (Ω ≃ₐ[M] Ω) →* (N ≃ₐ[M] N) := AlgEquiv.restrictNormalHom N
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hker : r.ker ≤ φ.ker := by
    intro δ hδ
    apply hE
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 : r δ = 1 := hδ
    have h2 := AlgEquiv.restrictNormal_commutes δ N ⟨x, hEN x hx⟩
    change algebraMap N Ω (r δ ⟨x, hEN x hx⟩) = _ at h2
    rw [h1] at h2
    exact h2.symm
  let ψ : (N ≃ₐ[M] N) →* Q := (MonoidHom.liftOfSurjective r hr) ⟨φ, hker⟩
  have hψ : ∀ γ : Ω ≃ₐ[M] Ω, ψ (r γ) = φ γ := fun γ =>
    MonoidHom.liftOfRightInverse_comp_apply r _ (Function.rightInverse_surjInv hr) ⟨φ, hker⟩ γ
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, iKN, inferInstance, iMN, inferInstance,
    inferInstance, ψ, fun q => ?_, fun V W δ hV hW hkeep => ?_⟩
  · obtain ⟨γ, rfl⟩ := hsurj q
    exact ⟨r γ, hψ γ⟩
  · obtain ⟨γ, hγ, O, hO, hOk⟩ := exists_lift_preserving_valuationSubring (M := M) (Ω := Ω) W.1 δ hkeep
    have hI : CurveSurfaceGroup.Ine V O γ := by
      refine ⟨?_, hOk⟩
      rw [IsScalarTower.algebraMap_eq M N Ω, ← ValuationSubring.comap_comap, hO, hW]
    rw [← hγ]
    change ψ (r γ) = 1
    rw [hψ]
    exact hine V O γ hV hI

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.De
