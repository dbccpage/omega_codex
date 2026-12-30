import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianKernelClosedSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceAtIdentityTrivialCommRing
section
namespace FermatProofs.S_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x y : Spec (CommRingCat.of K) ⟶ X),
      x ≫ f = y ≫ f → x = y) :
    UniversallyInjective f := by
  rw [UniversallyInjective.iff_diagonal]
  refine ⟨fun t => ?_⟩

  let K : Type u := AlgebraicClosure ((pullback f f).residueField t)
  let ι : Spec (CommRingCat.of K) ⟶ pullback f f :=
    Spec.map (CommRingCat.ofHom (algebraMap ((pullback f f).residueField t) K)) ≫
      (pullback f f).fromSpecResidueField t
  have hfs : (ι ≫ pullback.fst f f) ≫ f = (ι ≫ pullback.snd f f) ≫ f := by
    simp only [Category.assoc, pullback.condition]

  have heq : ι ≫ pullback.fst f f = ι ≫ pullback.snd f f :=
    h K (ι ≫ pullback.fst f f) (ι ≫ pullback.snd f f) hfs

  have hι : (ι ≫ pullback.fst f f) ≫ pullback.diagonal f = ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, heq]
  refine ⟨(ι ≫ pullback.fst f f).base (IsLocalRing.closedPoint K), ?_⟩
  rw [← Scheme.Hom.comp_apply, hι, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply t _
end S_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.UniversallyInjective.of_forall_isAlgClosed_points_eq
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x y : Spec (CommRingCat.of K) ⟶ X),
      x ≫ f = y ≫ f → x = y) :
    UniversallyInjective f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_eq_one_of_locIsoOnBase_sliceAt_mumfordBundle_of_kernelTrivial_pullback_of_isPullback

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TensorProduct"

universe u

noncomputable section

namespace KernelTrivialPullback

theorem locIsoOnBase_unit_pullback {S' : Type u} [CommRing S'] {X X' : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of S')) (θ : X' ⟶ X) (M : X.Modules)
    (h : LocIsoOnBase g M (𝟙_ X.Modules)) :
    LocIsoOnBase (θ ≫ g) ((Scheme.Modules.pullback θ).obj M) (𝟙_ X'.Modules) := by
  intro s
  obtain ⟨U, hs, ⟨e⟩⟩ := h s
  refine ⟨U, hs, ⟨?_⟩⟩
  have hle : (θ ≫ g) ⁻¹ᵁ U ≤ θ ⁻¹ᵁ (g ⁻¹ᵁ U) := le_of_eq (Scheme.Hom.comp_preimage θ g U)
  have hρ := Scheme.Hom.resLE_comp_ι θ hle
  exact (Scheme.Modules.pullbackComp ((θ ≫ g) ⁻¹ᵁ U).ι θ).app M ≪≫
    (Scheme.Modules.pullbackCongr hρ.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (θ.resLE (g ⁻¹ᵁ U) ((θ ≫ g) ⁻¹ᵁ U) hle) (g ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback (θ.resLE (g ⁻¹ᵁ U) ((θ ≫ g) ⁻¹ᵁ U) hle)).mapIso e ≪≫
    (Scheme.Modules.pullback (θ.resLE (g ⁻¹ᵁ U) ((θ ≫ g) ⁻¹ᵁ U) hle)).mapIso
      (Scheme.Modules.pullbackTensorUnitObjIso (g ⁻¹ᵁ U).ι) ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso (θ.resLE (g ⁻¹ᵁ U) ((θ ≫ g) ⁻¹ᵁ U) hle) ≪≫
    (Scheme.Modules.pullbackTensorUnitObjIso ((θ ≫ g) ⁻¹ᵁ U).ι).symm

theorem locIsoOnBase_unit_of_iso {S' : Type u} [CommRing S'] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of S')) {M N : X.Modules} (e : M ≅ N)
    (h : LocIsoOnBase g M (𝟙_ X.Modules)) : LocIsoOnBase g N (𝟙_ X.Modules) := by
  intro s
  obtain ⟨U, hs, ⟨e'⟩⟩ := h s
  exact ⟨U, hs, ⟨(Scheme.Modules.pullback _).mapIso e.symm ≪≫ e'⟩⟩

theorem mul_coe_congr {S : Type u} [CommRing S] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂)
    {P₁ Q₁ : SchemeHomOver t₁ f} {P₂ Q₂ : SchemeHomOver t₂ f} (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst ht
  rw [Subtype.ext hP, Subtype.ext hQ]

noncomputable def pullbackTensor₃ {X Y : Scheme.{u}} (φ : X ⟶ Y) (A B C : Y.Modules) :
    (Scheme.Modules.pullback φ).obj (A ⊗ (B ⊗ C)) ≅
      (Scheme.Modules.pullback φ).obj A ⊗ ((Scheme.Modules.pullback φ).obj B ⊗ (Scheme.Modules.pullback φ).obj C) :=
  Scheme.Modules.pullbackTensorObjIso φ A (B ⊗ C) ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso φ B C)

noncomputable def pbComp {X Y Z : Scheme.{u}} (ψ : X ⟶ Y) (φ : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback ψ).obj ((Scheme.Modules.pullback φ).obj M) ≅ (Scheme.Modules.pullback (ψ ≫ φ)).obj M :=
  (Scheme.Modules.pullbackComp ψ φ).app M

theorem locIsoOnBase_unit_baseChange {R R' : Type u} [CommRing R] [CommRing R'] {X X' : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of R)) (g' : X' ⟶ Spec (CommRingCat.of R')) (q : X' ⟶ X)
    (p : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) (w : q ≫ g = g' ≫ p) (M : X.Modules)
    (h : LocIsoOnBase g M (𝟙_ X.Modules)) :
    LocIsoOnBase g' ((Scheme.Modules.pullback q).obj M) (𝟙_ X'.Modules) := by
  intro s
  obtain ⟨U, hs, ⟨e⟩⟩ := h (p.base s)
  refine ⟨p ⁻¹ᵁ U, hs, ⟨?_⟩⟩
  have hle : g' ⁻¹ᵁ (p ⁻¹ᵁ U) ≤ q ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← w, Scheme.Hom.comp_preimage]
  have hρ := Scheme.Hom.resLE_comp_ι q hle
  exact (Scheme.Modules.pullbackComp (g' ⁻¹ᵁ (p ⁻¹ᵁ U)).ι q).app M ≪≫
    (Scheme.Modules.pullbackCongr hρ.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (q.resLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ (p ⁻¹ᵁ U)) hle) (g ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback (q.resLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ (p ⁻¹ᵁ U)) hle)).mapIso e ≪≫
    (Scheme.Modules.pullback (q.resLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ (p ⁻¹ᵁ U)) hle)).mapIso
      (Scheme.Modules.pullbackTensorUnitObjIso (g ⁻¹ᵁ U).ι) ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso (q.resLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ (p ⁻¹ᵁ U)) hle) ≪≫
    (Scheme.Modules.pullbackTensorUnitObjIso (g' ⁻¹ᵁ (p ⁻¹ᵁ U)).ι).symm

end KernelTrivialPullback

open KernelTrivialPullback

theorem solution
    {S : Type u} [CommRing S] {S' : Type u} [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {g : A' ⟶ A}
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (hmul : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (h : KernelTrivial f' L' ((Scheme.Modules.pullback g).obj 𝓛))
    (T : Type u) [CommRing T] (t' : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S'))
    (x : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f)
    (hx : LocIsoOnBase (pullback.snd f (t' ≫ Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ _)) :
    x = L.one (t' ≫ Spec.map (CommRingCat.ofHom φ)) := by

  let x' : SchemeHomOver t' f' := ⟨hg.lift x.1 t' x.2, hg.lift_snd _ _ _⟩
  let xu : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f :=
    ⟨x'.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, x'.2]⟩
  have hxu : xu.1 = x.1 := hg.lift_fst _ _ _
  have hxux : xu = x := Subtype.ext hxu
  have h1 : LocIsoOnBase (pullback.snd f (t' ≫ Spec.map (CommRingCat.ofHom φ)))
      ((Scheme.Modules.pullback (sliceAt f xu)).obj (mumfordBundle f L 𝓛)) (𝟙_ _) := by
    rw [hxux]; exact hx

  let θ : pullback f' t' ⟶ pullback f (t' ≫ Spec.map (CommRingCat.ofHom φ)) :=
    pullback.lift (pullback.fst f' t' ≫ g) (pullback.snd f' t')
      (by rw [Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc])
  have hθ : θ ≫ pullback.snd f _ = pullback.snd f' t' := pullback.lift_snd _ _ _
  obtain ⟨edual⟩ := h𝓛.pullback_dual_monoidalV2 g
  have E2 : (sliceAt f' x' ≫ pullback.fst f' f') ≫ g = (θ ≫ sliceAt f xu) ≫ pullback.fst f f := by
    simp only [sliceAt, θ, Category.assoc, pullback.lift_fst]
  have E3 : (sliceAt f' x' ≫ pullback.snd f' f') ≫ g = (θ ≫ sliceAt f xu) ≫ pullback.snd f f := by
    simp only [sliceAt, θ, xu, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have E1 : (sliceAt f' x' ≫ addMor f' L') ≫ g = (θ ≫ sliceAt f xu) ≫ addMor f L := by
    have lhs : (sliceAt f' x' ≫ addMor f' L') ≫ g =
        (L.mul (sliceAt f' x' ≫ ((pullback.fst f' f' ≫ f') ≫ Spec.map (CommRingCat.ofHom φ)))
          (GoodReductionJacobian.schemeHomOverComp (sliceAt f' x') rfl
            ⟨pullback.fst f' f' ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc]⟩)
          (GoodReductionJacobian.schemeHomOverComp (sliceAt f' x') rfl
            ⟨pullback.snd f' f' ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, pullback.condition]⟩)).1 := by
      rw [← L.mul_natural]
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, addMor, Category.assoc, hmul]
    have rhs : (θ ≫ sliceAt f xu) ≫ addMor f L =
        (L.mul ((θ ≫ sliceAt f xu) ≫ (pullback.fst f f ≫ f))
          (GoodReductionJacobian.schemeHomOverComp (θ ≫ sliceAt f xu) rfl ⟨pullback.fst f f, rfl⟩)
          (GoodReductionJacobian.schemeHomOverComp (θ ≫ sliceAt f xu) rfl ⟨pullback.snd f f, pullback.condition.symm⟩)).1 := by
      rw [← L.mul_natural]
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, addMor]
    rw [lhs, rhs]
    apply mul_coe_congr L
    · simp only [sliceAt, θ, Category.assoc, pullback.lift_fst_assoc]
      rw [hg.w, ← Category.assoc, pullback.condition, Category.assoc]
    · simpa only [GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc] using E2
    · simpa only [GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc] using E3
  have Φ : (Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback g).obj 𝓛)) ≅
      (Scheme.Modules.pullback θ).obj ((Scheme.Modules.pullback (sliceAt f xu)).obj (mumfordBundle f L 𝓛)) := by
    refine pullbackTensor₃ _ _ _ _ ≪≫ ?_ ≪≫
      ((Scheme.Modules.pullback θ).mapIso (pullbackTensor₃ _ _ _ _) ≪≫ pullbackTensor₃ _ _ _ _).symm
    refine tensorIso ?_ (tensorIso ?_ ?_)
    · exact pbComp _ _ _ ≪≫ pbComp _ _ _ ≪≫ (Scheme.Modules.pullbackCongr E1).app 𝓛 ≪≫ (pbComp _ _ _).symm ≪≫
        (pbComp _ _ _).symm
    · exact (Scheme.Modules.pullback _).mapIso ((Scheme.Modules.pullback _).mapIso edual.symm) ≪≫
        pbComp _ _ _ ≪≫ pbComp _ _ _ ≪≫ (Scheme.Modules.pullbackCongr E2).app _ ≪≫ (pbComp _ _ _).symm ≪≫
        (pbComp _ _ _).symm
    · exact (Scheme.Modules.pullback _).mapIso ((Scheme.Modules.pullback _).mapIso edual.symm) ≪≫
        pbComp _ _ _ ≪≫ pbComp _ _ _ ≪≫ (Scheme.Modules.pullbackCongr E3).app _ ≪≫ (pbComp _ _ _).symm ≪≫
        (pbComp _ _ _).symm

  have h2 := locIsoOnBase_unit_pullback (pullback.snd f _) θ _ h1
  rw [hθ] at h2
  have h3 : LocIsoOnBase (pullback.snd f' t')
      ((Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback g).obj 𝓛)))
      (𝟙_ _) :=
    locIsoOnBase_unit_of_iso _ Φ.symm h2
  have hx' : x' = L'.one t' := h T t' x' h3

  have hone : (L'.one t').1 ≫ g = (L.one (t' ≫ Spec.map (CommRingCat.ofHom φ))).1 := by
    letI := L'.pointGroup t'
    letI := L.pointGroup (t' ≫ Spec.map (CommRingCat.ofHom φ))
    let F : SchemeHomOver t' f' →* SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f :=
      MonoidHom.mk' (fun P => ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩)
        (fun a b => Subtype.ext (hmul t' a b))
    exact congrArg Subtype.val (map_one F)
  apply Subtype.ext
  rw [← hxu, ← hone]
  change x'.1 ≫ g = _
  rw [hx']
end
end S_AlgebraicGeometry_Polarisation_eq_one_of_locIsoOnBase_sliceAt_mumfordBundle_of_kernelTrivial_pullback_of_isPullback
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

universe u

theorem AlgebraicGeometry.Polarisation.eq_one_of_locIsoOnBase_sliceAt_mumfordBundle_of_kernelTrivial_pullback_of_isPullback
    {S : Type u} [CommRing S] {S' : Type u} [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {g : A' ⟶ A}
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (hmul : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (h : KernelTrivial f' L' ((Scheme.Modules.pullback g).obj 𝓛))
    (T : Type u) [CommRing T] (t' : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S'))
    (x : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f)
    (hx : LocIsoOnBase (pullback.snd f (t' ≫ Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ _)) :
    x = L.one (t' ≫ Spec.map (CommRingCat.ofHom φ)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_eq_one_of_locIsoOnBase_sliceAt_mumfordBundle_of_kernelTrivial_pullback_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_of_isFinite_of_section_of_forall_isAlgClosed_hom_eq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

theorem IsoCrit.bijective_algebraMap_of_finite_of_retraction_of_forall_algHom_eq_of_isAlgClosed
    {R : Type u} [CommRing R] (C : Type u) [CommRing C] [Algebra R C] [Module.Finite R C]
    (σ : C →ₐ[R] R)
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (T : Type u) [CommRing T] [Algebra R T]
      [Algebra k T] [IsScalarTower R k T] (g₁ g₂ : C →ₐ[R] T), g₁ = g₂) :
    Function.Bijective (algebraMap R C) := by
  classical
  refine ⟨fun a b hab => by simpa using congrArg σ hab, ?_⟩
  set N : Submodule R C := LinearMap.range (Algebra.linearMap R C) with hN

  suffices hQ : Subsingleton (C ⧸ N) by
    have hNtop : N = ⊤ := Submodule.Quotient.subsingleton_iff.mp hQ
    intro c
    have hc : c ∈ N := hNtop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := hc
    exact ⟨r, hr⟩

  have key : ∀ (𝔪 : Ideal R), 𝔪.IsMaximal → (⊤ : Submodule R (C ⧸ N)) ≤ 𝔪 • ⊤ := by
    intro 𝔪 h𝔪
    letI : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let kb : Type u := AlgebraicClosure (R ⧸ 𝔪)
    have hg := h kb (kb ⊗[R] C) Algebra.TensorProduct.includeRight ((Algebra.ofId R (kb ⊗[R] C)).comp σ)
    have h0 : (N.mkQ (1 : C)) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨1, by simp⟩
    have h1 : ∀ c : C, (1 : kb) ⊗ₜ[R] (N.mkQ c) = 0 := by
      intro c
      have hc := congrArg (fun g : C →ₐ[R] kb ⊗[R] C => LinearMap.lTensor kb N.mkQ (g c)) hg
      simp only [Algebra.TensorProduct.includeRight_apply, AlgHom.comp_apply, Algebra.ofId_apply,
        LinearMap.lTensor_tmul] at hc
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, h0,
        tmul_zero, smul_zero] at hc
      exact hc
    have h2 : ∀ q : C ⧸ N, (1 : kb) ⊗ₜ[R] q = 0 := fun q => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective N q
      exact h1 c

    obtain ⟨g, hg1⟩ : ∃ g : kb →ₗ[R ⧸ 𝔪] (R ⧸ 𝔪), g 1 = 1 := by
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (R ⧸ 𝔪) kb)
        (LinearMap.ker_eq_bot.mpr (algebraMap (R ⧸ 𝔪) kb).injective)
      refine ⟨g, ?_⟩
      have := LinearMap.congr_fun hg 1
      simpa using this
    have h3 : ∀ q : C ⧸ N, (1 : R ⧸ 𝔪) ⊗ₜ[R] q = 0 := fun q => by
      let F : kb ⊗[R] (C ⧸ N) →ₗ[R] (R ⧸ 𝔪) ⊗[R] (C ⧸ N) :=
        _root_.TensorProduct.map (g.restrictScalars R) LinearMap.id
      have hq := congrArg F (h2 q)
      have hF : F ((1 : kb) ⊗ₜ[R] q) = g 1 ⊗ₜ[R] q := _root_.TensorProduct.map_tmul _ _ _ _
      rw [map_zero, hF, hg1] at hq
      exact hq
    have h4 : Subsingleton ((R ⧸ 𝔪) ⊗[R] (C ⧸ N)) := by
      refine ⟨fun x y => ?_⟩
      suffices hz : ∀ z : (R ⧸ 𝔪) ⊗[R] (C ⧸ N), z = 0 by rw [hz x, hz y]
      intro z
      induction z using _root_.TensorProduct.induction_on with
      | zero => rfl
      | tmul a q =>
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          have hr : (Ideal.Quotient.mk 𝔪 r : R ⧸ 𝔪) = r • (1 : R ⧸ 𝔪) := by
            rw [Algebra.smul_def, mul_one]; rfl
          rw [hr, ← _root_.TensorProduct.smul_tmul', h3, smul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    haveI := h4
    have h5 : Subsingleton ((C ⧸ N) ⧸ (𝔪 • (⊤ : Submodule R (C ⧸ N)))) :=
      (_root_.TensorProduct.quotTensorEquivQuotSMul (C ⧸ N) 𝔪).symm.toEquiv.subsingleton
    exact (Submodule.Quotient.subsingleton_iff.mp h5).ge

  by_contra hne
  have hJ : Module.annihilator R (C ⧸ N) ≠ ⊤ := by
    intro hJ
    apply hne
    have h1 : (1 : R) ∈ Module.annihilator R (C ⧸ N) := hJ ▸ Submodule.mem_top
    rw [Module.mem_annihilator] at h1
    exact ⟨fun x y => by rw [← one_smul R x, ← one_smul R y, h1, h1]⟩
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪
    (⊤ : Submodule R (C ⧸ N)) Module.Finite.fg_top (key 𝔪 h𝔪)
  have hrJ : r ∈ Module.annihilator R (C ⧸ N) := Module.mem_annihilator.mpr fun q => hr q Submodule.mem_top
  have h1𝔪 : (1 : R) ∈ 𝔪 := by
    have := 𝔪.sub_mem (hJ𝔪 hrJ) hr1
    rwa [sub_sub_cancel] at this
  exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr h1𝔪)

open IsoCrit in
theorem solution
    {R : Type u} [CommRing R] {K : Scheme.{u}} (p : K ⟶ Spec (CommRingCat.of R)) [IsFinite p]
    (σ : Spec (CommRingCat.of R) ⟶ K) (hσ : σ ≫ p = 𝟙 _)
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] (T : Type u) [CommRing T]
      (t' : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of k))
      (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (a b : Spec (CommRingCat.of T) ⟶ K), a ≫ p = t' ≫ φ → b ≫ p = t' ≫ φ → a = b) :
    IsIso p := by
  classical

  obtain ⟨hKaff, hfin⟩ := HasAffineProperty.iff_of_isAffine.mp ‹IsFinite p›
  haveI : IsAffine K := hKaff
  let R₀ : Type u := Γ(Spec (CommRingCat.of R), ⊤)
  let C : Type u := Γ(K, ⊤)
  letI : Algebra R₀ C := p.appTop.hom.toAlgebra
  haveI : Module.Finite R₀ C := hfin

  let σ₀ : C →ₐ[R₀] R₀ :=
    { toRingHom := σ.appTop.hom
      commutes' := fun r => by
        change (p.appTop ≫ σ.appTop).hom r = r
        rw [← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop]
        rfl }

  have huniq : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R₀ k] (T : Type u) [CommRing T] [Algebra R₀ T]
      [Algebra k T] [IsScalarTower R₀ k T] (g₁ g₂ : C →ₐ[R₀] T), g₁ = g₂ := by
    intro k _ _ _ T _ _ _ _ g₁ g₂
    let t' : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k T))
    let φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R₀ k)) ≫ (Spec (CommRingCat.of R)).isoSpec.inv
    let pt : (C →ₐ[R₀] T) → (Spec (CommRingCat.of T) ⟶ K) := fun g =>
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ K.isoSpec.inv
    have hpt : ∀ g : C →ₐ[R₀] T, pt g ≫ p = t' ≫ φ := by
      intro g
      simp only [pt, t', φ, Category.assoc]
      rw [← Scheme.isoSpec_inv_naturality p, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      congr 2
      apply CommRingCat.hom_ext
      ext r
      change g (algebraMap R₀ C r) = algebraMap k T (algebraMap R₀ k r)
      rw [g.commutes, IsScalarTower.algebraMap_apply R₀ k T]
    have hab := h k T t' φ (pt g₁) (pt g₂) (hpt g₁) (hpt g₂)
    have hab' : Spec.map (CommRingCat.ofHom g₁.toRingHom) = Spec.map (CommRingCat.ofHom g₂.toRingHom) := by
      simpa only [pt, cancel_mono] using hab
    have hab'' := Spec.map_injective hab'
    apply AlgHom.ext
    intro c
    exact congrArg (fun (q : CommRingCat.of C ⟶ CommRingCat.of T) => q.hom c) hab''

  have hbij : Function.Bijective (algebraMap R₀ C) :=
    bijective_algebraMap_of_finite_of_retraction_of_forall_algHom_eq_of_isAlgClosed C σ₀ huniq

  haveI : IsIso ((forget CommRingCat).map p.appTop) := (isIso_iff_bijective _).mpr hbij
  haveI : IsIso p.appTop := isIso_of_reflects_iso p.appTop (forget CommRingCat)
  have hp : p = K.isoSpec.hom ≫ Spec.map p.appTop ≫ (Spec (CommRingCat.of R)).isoSpec.inv := by
    rw [Scheme.isoSpec_inv_naturality p, Iso.hom_inv_id_assoc]
  rw [hp]
  infer_instance
end S_AlgebraicGeometry_isIso_of_isFinite_of_section_of_forall_isAlgClosed_hom_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.isIso_of_isFinite_of_section_of_forall_isAlgClosed_hom_eq
    {R : Type u} [CommRing R] {K : Scheme.{u}} (p : K ⟶ Spec (CommRingCat.of R)) [IsFinite p]
    (σ : Spec (CommRingCat.of R) ⟶ K) (hσ : σ ≫ p = 𝟙 _)
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] (T : Type u) [CommRing T]
      (t' : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of k))
      (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (a b : Spec (CommRingCat.of T) ⟶ K), a ≫ p = t' ≫ φ → b ≫ p = t' ≫ φ → a = b) :
    IsIso p := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_of_isFinite_of_section_of_forall_isAlgClosed_hom_eq.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_forall_kernelTrivial_geomFibre_of_isNoetherianRing
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k),
      KernelTrivial (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
        (L.baseChange (Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))).obj M)) :
    KernelTrivial f L M := by
  obtain ⟨K, ι, hι, hK⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing
      hA L M hM
  haveI := hι

  have hunit : ∀ (T : Type) [CommRing T] (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)),
      ∃ k : Spec (CommRingCat.of T) ⟶ K, k ≫ ι = (L.one t).1 :=
    fun T _ t => (hK T t (L.one t)).mpr
      (AlgebraicGeometry.Polarisation.locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit_of_commRing f L M hM T t)

  have uniq : ∀ (k : Type) [Field k] [IsAlgClosed k] (T : Type) [CommRing T]
      (t' : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of k)) (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (a b : Spec (CommRingCat.of T) ⟶ K), a ≫ ι ≫ f = t' ≫ φ → b ≫ ι ≫ f = t' ≫ φ → a = b := by
    intro k _ _ T _ t' φ a b ha hb
    obtain ⟨φ', rfl⟩ := Spec.map_surjective φ
    obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* k, CommRingCat.ofHom ψ = φ' := ⟨φ'.hom, rfl⟩
    have hg := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ψ))
    have key : ∀ c : Spec (CommRingCat.of T) ⟶ K, c ≫ ι ≫ f = t' ≫ Spec.map (CommRingCat.ofHom ψ) →
        c ≫ ι = (L.one (t' ≫ Spec.map (CommRingCat.ofHom ψ))).1 := by
      intro c hc
      let x : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom ψ)) f := ⟨c ≫ ι, by rw [Category.assoc]; exact hc⟩
      have hx := (hK T _ x).mp ⟨c, rfl⟩
      have hx1 := AlgebraicGeometry.Polarisation.eq_one_of_locIsoOnBase_sliceAt_mumfordBundle_of_kernelTrivial_pullback_of_isPullback
        ψ hg L (L.baseChange (Spec.map (CommRingCat.ofHom ψ)))
        (fun t'' P Q => congrArg Subtype.val (L.baseChangePointToBase_mul (Spec.map (CommRingCat.ofHom ψ)) t'' P Q))
        M hM (h k ψ) T t' x hx
      exact congrArg Subtype.val hx1
    apply (cancel_mono ι).mp
    rw [key a ha, key b hb]

  haveI : UniversallyInjective (ι ≫ f) :=
    AlgebraicGeometry.UniversallyInjective.of_forall_isAlgClosed_points_eq (ι ≫ f) fun k _ _ a b hab =>
      uniq k k (𝟙 _) (a ≫ ι ≫ f) a b (by rw [Category.id_comp])
        (by rw [Category.id_comp]; exact hab.symm)
  haveI : IsProper f := hA.proper
  haveI : IsProper (ι ≫ f) := inferInstance
  haveI : LocallyQuasiFinite (ι ≫ f) := LocallyQuasiFinite.of_injective (ι ≫ f).injective
  haveI : IsFinite (ι ≫ f) := IsFinite.of_isProper_of_locallyQuasiFinite _

  obtain ⟨σ, hσ⟩ := hunit R (𝟙 _)
  have hσp : σ ≫ ι ≫ f = 𝟙 _ := by
    rw [← Category.assoc, hσ]
    exact (L.one (𝟙 _)).2
  haveI : IsIso (ι ≫ f) :=
    AlgebraicGeometry.isIso_of_isFinite_of_section_of_forall_isAlgClosed_hom_eq (ι ≫ f) σ hσp
      fun k _ _ T _ t' φ a b ha hb => uniq k T t' φ a b ha hb

  intro T _ t x hx
  obtain ⟨kx, hkx⟩ := (hK T t x).mpr hx
  obtain ⟨ke, hke⟩ := hunit T t
  have hk : kx = ke := by
    apply (cancel_mono (ι ≫ f)).mp
    rw [← Category.assoc, hkx, x.2, ← Category.assoc, hke, (L.one t).2]
  apply Subtype.ext
  rw [← hkx, hk, hke]
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_forall_kernelTrivial_geomFibre_of_isNoetherianRing
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.kernelTrivial_of_forall_kernelTrivial_geomFibre_of_isNoetherianRing
    {R : Type} [CommRing R] [IsNoetherianRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k),
      KernelTrivial (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
        (L.baseChange (Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))).obj M)) :
    KernelTrivial f L M := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_forall_kernelTrivial_geomFibre_of_isNoetherianRing.solution
end
