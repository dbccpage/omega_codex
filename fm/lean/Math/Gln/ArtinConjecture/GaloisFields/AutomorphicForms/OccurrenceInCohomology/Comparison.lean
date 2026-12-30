import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SmallerLevelEmbedding
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField CategoryTheory groupCohomology
open AutomorphicCohomology (TS principalLevel₂ matRep coefficientCohomology coefficientModule standardParabolic)
open ArithmeticGroupCohomology (rationalToAdelicGL₅)
open AutomorphicCohomology.CocycleAdditiveEquivalence (cohAdd cohAdd_pi pullbackCocycle_val cocycles_ext_iCocycles iCocycles_smul_apply pi_smul)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.occ
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
variable {B : Base} (D : Datum B)

theorem exists_equivariant_bijective_cohomology {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    {δ : Type} [Fintype δ] [DecidableEq δ] (W : GL (Fin D.N) D.K →* Matrix δ δ ℂ) (e : V ≃ₗ[ℂ] (δ → ℂ))
    (he : ∀ γ v, e (σ γ v) = matRep W γ (e v))
    (U : Subgroup (FiniteAdelicGL₁₁ D)) {T : Type} [CommRing T] [Algebra ℂ T] (L : ArithmeticGroupCohomology.Level ℂ (FiniteAdelicGL₁₁ D)) (a : L.Act T)
    (hχ : L.χ = 1) (hK : L.K = U) (i : ℕ) :
    ∃ E : HcV D U σ i →+
        coefficientCohomology a (matRep (W.comp (standardParabolic D.K D.N ∅).subtype)) ((iK D).comp (standardParabolic D.K D.N ∅).subtype) i,
      Function.Bijective E ∧
      (∀ (c : ℂ) x, E (c • x) = algebraMap ℂ T c • E x) ∧
      ∀ (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (t : T),
        (∀ f g, (φ.hom f).1 g = ArithmeticGroupCohomology.transl V (a.op t) f.1 g) → ∀ x, E (CohomologyEndomorphism₂ D U σ φ i x) = t • E x := by
  let Ar : Rep ℂ (GL (Fin D.N) D.K) := Rep.of (DiagonalInvariantFunctionsRep D U σ)
  let Br := coefficientModule a (matRep (W.comp (standardParabolic D.K D.N ∅).subtype)) ((iK D).comp (standardParabolic D.K D.N ∅).subtype)
  have hle : L.K ≤ U := hK.le
  let P : Ar.V →+ Br.V := AddMonoidHom.mk' (fun f : LevelInvariantFunctions₂ D U => (⟨fun g => e (f.1 g), fun k g => by
      rw [hχ]
      simpa using congrArg e (f.2 k.1 (hle k.2) g)⟩ : ArithmeticGroupCohomology.Fn a (δ → ℂ)))
    fun (f f' : LevelInvariantFunctions₂ D U) => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => map_add e _ _
  have hP : ∀ γ x, P (Ar.ρ ((standardParabolic D.K D.N ∅).subtype γ) x) = Br.ρ γ (P x) := fun γ x =>
    ArithmeticGroupCohomology.Fn.ext (a := a) fun g => he _ _
  have inv : ∀ (f : ArithmeticGroupCohomology.Fn a (δ → ℂ)) (k : FiniteAdelicGL₁₁ D), k ∈ L.K → ∀ g, f.val (g * k) = f.val g := fun f k hk g => by
    have := f.2 ⟨k, hk⟩ g
    rw [hχ] at this
    change Subtype.val f (g * k) = Subtype.val f g
    simpa using this
  let R : Br.V →+ Ar.V := AddMonoidHom.mk' (fun f : ArithmeticGroupCohomology.Fn a (δ → ℂ) => (⟨fun g => e.symm (f.val g), fun u hu g => by
      show e.symm (f.val (g * u)) = e.symm (f.val g)
      rw [inv f u (hK ▸ hu) g]⟩ : LevelInvariantFunctions₂ D U))
    fun (f f' : ArithmeticGroupCohomology.Fn a (δ → ℂ)) => Subtype.ext (funext fun g => map_add e.symm _ _)
  let q : GL (Fin D.N) D.K →* standardParabolic D.K D.N ∅ :=
    (MonoidHom.id _).codRestrict _ fun γ => by rw [ArtinGaloisProofs.l1a.parabolic_empty_eq_top]; trivial
  have hR : ∀ γ x, R (Br.ρ (q γ) x) = Ar.ρ γ (R x) := fun γ x => Subtype.ext (funext fun g => by
    show e.symm (matRep W γ (ArithmeticGroupCohomology.Fn.val (a := a) x ((iK D γ)⁻¹ * g))) = σ γ (e.symm (ArithmeticGroupCohomology.Fn.val (a := a) x ((iK D γ)⁻¹ * g)))
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply])
  have hRP : ∀ x, R (P x) = x := fun x => Subtype.ext (funext fun g => by
    show e.symm (e (x.1 g)) = x.1 g
    simp)
  have hPR : ∀ x, P (R x) = x := fun x => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
    show e (e.symm (ArithmeticGroupCohomology.Fn.val (a := a) x g)) = ArithmeticGroupCohomology.Fn.val (a := a) x g
    simp
  refine ⟨cohAdd Ar Br (standardParabolic D.K D.N ∅).subtype P hP i, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Function.LeftInverse.injective (g := cohAdd Br Ar q R hR i) fun x => ?_
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    rw [cohAdd_pi, cohAdd_pi]
    congr 1
    refine cocycles_ext_iCocycles Ar i fun y => ?_
    rw [pullbackCocycle_val, pullbackCocycle_val]
    exact hRP _
  · refine Function.RightInverse.surjective (g := cohAdd Br Ar q R hR i) fun x => ?_
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Br i x
    rw [cohAdd_pi, cohAdd_pi]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, pullbackCocycle_val]
    exact hPR _
  · intro c x
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    rw [← pi_smul, cohAdd_pi, cohAdd_pi, ← pi_smul]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, iCocycles_smul_apply, iCocycles_smul_apply, pullbackCocycle_val]
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    set v := P ((iCocycles Ar i z : (Fin i → GL (Fin D.N) D.K) → Ar.V) fun k => (standardParabolic D.K D.N ∅).subtype (y k)) with hv
    show e (c • _) = ArithmeticGroupCohomology.transl _ (a.op (algebraMap ℂ T c)) (ArithmeticGroupCohomology.Fn.val (a := a) v) g
    rw [ArithmeticGroupCohomology.Level.Act.congr _ (a.alg c) (show ArithmeticGroupCohomology.Fn.val (a := a) v ∈ L.sub _ from Subtype.property _), AlgHom.commutes, hv]
    exact map_smul e c _
  · intro φ t h x
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    show cohAdd Ar Br (standardParabolic D.K D.N ∅).subtype P hP i ((AutomorphicCohomology.ProductCohomologyBijection.toR φ).coh i (π Ar i z)) = _
    rw [AutomorphicCohomology.ProductCohomologyBijection.coh_pi', cohAdd_pi, cohAdd_pi, ← pi_smul]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, iCocycles_smul_apply, pullbackCocycle_val, AutomorphicCohomology.ProductCohomologyBijection.i_map]
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    set v : LevelInvariantFunctions₂ D U := (iCocycles Ar i z : (Fin i → GL (Fin D.N) D.K) → Ar.V) fun k => (standardParabolic D.K D.N ∅).subtype (y k)
    show e ((φ.hom v).1 g) = ArithmeticGroupCohomology.transl _ (a.op t) (fun g => e (v.1 g)) g
    rw [h]
    exact (ArtinGaloisProofs.l1a.transl_lin e.toLinearMap _ _ _).symm

end ArtinGaloisProofs.occ
