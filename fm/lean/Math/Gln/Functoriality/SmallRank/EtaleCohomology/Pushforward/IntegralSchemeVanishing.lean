import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietoris
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExactAdjoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ClopenCover
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

section loc
variable {R : Type} [CommRing R]

theorem quasiCompactSeparated_of_isAffine (T : SmallScheme₂) [IsAffine T] : IsQuasiCompactSeparated T := ⟨inferInstance, inferInstance⟩

theorem lim_kill4h {S : SmallScheme₂} {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over S) (C : Cone F) (hC : IsLimit C)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left] (K : D Λ S) (hK : Bdd K) (n : ℤ)
    (c : PullbackHypercohomologyAlong K (𝟙 S) n) (i : I) (h : c.res C.pt.hom C.pt.hom (Category.comp_id _) = 0) :
    ∃ j, c.res (F.obj j).hom (F.obj j).hom (Category.comp_id _) = 0 := by
  have hy : PullbackHypercohomologyAlong.res (c.res (F.obj i).hom (F.obj i).hom (Category.comp_id _)) (C.π.app i).left C.pt.hom (Over.w (C.π.app i)) = 0 :=
    (PullbackHypercohomologyAlong.res_res c (F.obj i).hom (F.obj i).hom (C.π.app i).left C.pt.hom (Category.comp_id _) (Over.w (C.π.app i))).trans
      (res_eq_zero_of_factor c C.pt.hom ((C.π.app i).left ≫ (F.obj i).hom) (𝟙 _) ((Category.id_comp _).trans (Over.w (C.π.app i)).symm)
        (Category.comp_id _) _ h)
  obtain ⟨j, a, ha⟩ := lim_inj F C hC K hK n i _ hy
  refine ⟨j, ?_⟩
  have e := PullbackHypercohomologyAlong.res_res c (F.obj i).hom (F.obj i).hom (F.map a).left (F.obj j).hom (Category.comp_id _) (Over.w (F.map a))
  rw [ha] at e
  exact res_eq_zero_of_factor c ((F.map a).left ≫ (F.obj i).hom) (F.obj j).hom (𝟙 _) ((Category.id_comp _).trans (Over.w (F.map a))) _ _ e.symm

theorem loc_kill4h (M : Submonoid R) (K : D Λ (Sp R)) (hK : Bdd K) (n : ℤ) (c : PullbackHypercohomologyAlong K (𝟙 (Sp R)) n)
    (h : c.res (specMapOfRingHom₂ (algebraMap R (Localization M))) (specMapOfRingHom₂ (algebraMap R (Localization M))) (Category.comp_id _) = 0) :
    ∃ e ∈ M, c.res (specMapOfRingHom₂ (algebraMap R (Localization.Away e))) (specMapOfRingHom₂ (algebraMap R (Localization.Away e)))
      (Category.comp_id _) = 0 := by
  haveI : ∀ i, IsQuasiCompactSeparated ((Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M)).obj i).left := fun i => quasiCompactSeparated_of_isAffine (Sp (AwayLocalization i))
  haveI : ∀ {i j : SubmonoidDvdIndex M} (a : i ⟶ j), IsAffineHom ((Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M)).map a).left := fun a =>
    inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨j, hj⟩ := lim_kill4h (Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M))
    (Over.liftCone (AwaySpecDiagram M) (AwaySpecStructureMap M) (AwaySpecCone M) (specMapOfRingHom₂ (algebraMap R (Localization M))) (awaySpecCone_comp_structureMap M))
    (Over.isLimitLiftCone _ _ _ _ (awaySpecCone_comp_structureMap M) (AwaySpecConeIsLimit M)) K hK n c SubmonoidDvdIndex.one h
  exact ⟨j.v, j.mem, hj⟩

end loc

theorem sh_vanish4h (A : Type) [CommRing A] [SH A] (K : D Λ (Sp A)) (hK : Bdd K) [K.IsLE 0] (n : ℤ) (hn : 0 < n) :
    Subsingleton (EtaleHypercohomology K n) := by
  haveI : IsSepClosed (ResidueField A) := SH.sep
  let s := specMapOfRingHom₂ ((RingHom.id (ResidueField A)).comp (residue A))
  have hb := (acycMap_sh (Λ := Λ) A (RingHom.id (ResidueField A)) K hK n n (by omega)).1
  haveI : ((derivedEtalePullback Λ s).obj K).IsLE 0 := mapDerivedCategory_isLE₂ _ K 0
  haveI := (isLE_iff_hypercohomology ((derivedEtalePullback Λ s).obj K) 0).1 inferInstance n hn
  exact hb.subsingleton

theorem sh_field4h (K : Type) [Field K] [IsSepClosed K] : SH K where
  sep := by
    haveI : Algebra.IsAlgebraic K (ResidueField K) := ⟨fun x => by
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
      exact isAlgebraic_algebraMap y⟩
    exact Algebra.IsAlgebraic.isSepClosed (F := K)

theorem subsingleton_HH_of_pullback_isIso {T T' : SmallScheme₂} (g : T' ⟶ T) [IsIso g] (K : D Λ T) (n : ℤ)
    (h : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ g).obj K) n)) : Subsingleton (EtaleHypercohomology K n) :=
  (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree g K)).acyc n n (by omega)).1.subsingleton

theorem van_spec4h (Ω : Type) [Field Ω] [IsAlgClosed Ω] (B : Type) [CommRing B] [Algebra Ω B]
    [Algebra.IsIntegral Ω B] (K : D Λ (Sp B)) (hK : Bdd K) [K.IsLE 0] (n : ℤ) (hn : 0 < n) :
    Subsingleton (EtaleHypercohomology K n) := by
  refine subsingleton_HH_of_pullback_isIso (𝟙 _) K n ⟨fun a b => ?_⟩
  suffices H : ∀ c : PullbackHypercohomologyAlong K (𝟙 (Sp B)) n, c = 0 from (H a).trans (H b).symm
  intro c
  refine compact_zero4h _ K hK c fun x => ?_
  let 𝔭 : PrimeSpectrum B := x
  let B₁ := Localization (idemCompl 𝔭)
  haveI := sh_field4h Ω
  haveI : IsLocalRing B₁ := idemCompl_local4i 𝔭 (A := Ω)
  haveI : Algebra.IsIntegral Ω B₁ := idemCompl_integral4i 𝔭
  haveI : SH B₁ := sh_of_integral4i (A := Ω)
  let s := specMapOfRingHom₂ (algebraMap B B₁)
  haveI : ((derivedEtalePullback Λ s).obj K).IsLE 0 := mapDerivedCategory_isLE₂ _ K 0
  have hb : Bdd ((derivedEtalePullback Λ s).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree s K).bdd hK
  haveI := sh_vanish4h B₁ ((derivedEtalePullback Λ s).obj K) hb n hn
  obtain ⟨e, he, hz⟩ := loc_kill4h (idemCompl 𝔭) K hK n c (Subsingleton.elim _ _)
  let U : (Sp B).Opens := PrimeSpectrum.basicOpen e
  have hU : IsClopen (U : Set (Sp B)) := PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1 - e)
    (by rw [mul_sub, mul_one, he.1.eq, sub_self]) (by ring)
  refine ⟨U, hU, he.2, ?_⟩
  haveI : IsOpenImmersion (specMapOfRingHom₂ (algebraMap B (Localization.Away e))) := IsOpenImmersion.of_isLocalization e
  refine res_eq_zero_of_factor c _ _ (IsOpenImmersion.lift (specMapOfRingHom₂ (algebraMap B (Localization.Away e))) U.ι ?_)
    (IsOpenImmersion.lift_fac _ _ _) (Category.comp_id _) _ hz
  rw [Scheme.Opens.range_ι]
  intro z hz'
  have := PrimeSpectrum.localization_away_comap_range (Localization.Away e) e
  exact (this ▸ hz' : z ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away e))))

theorem exists_spec_model4h {A : Type} [CommRing A] {X' : SmallScheme₂} (p' : X' ⟶ Sp A) [IsAffine X'] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (e : X' ≅ Sp B), p' = e.hom ≫ specMapOfRingHom₂ (algebraMap A B) := by
  refine ⟨Γ(X', ⊤), inferInstance, ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p'.appTop).hom.toAlgebra,
    X'.isoSpec, ?_⟩
  have h := Scheme.isoSpec_hom_naturality p'
  rw [Scheme.isoSpec_Spec_hom] at h
  symm
  rw [specMapOfRingHom₂, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc]
  erw [h]
  rw [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

theorem subsingleton_HH_of_isIntegralHom {Ω : Type} [Field Ω] [IsAlgClosed Ω] {T : SmallScheme₂} (p : T ⟶ Sp Ω) [IsIntegralHom p] (K : D Λ T)
    (hK : Bdd K) [K.IsLE 0] (n : ℤ) (hn : 0 < n) : Subsingleton (EtaleHypercohomology K n) := by
  haveI : IsAffine T := isAffine_of_isAffineHom p
  obtain ⟨B, _, _, e, he⟩ := exists_spec_model4h p
  have hs : specMapOfRingHom₂ (algebraMap Ω B) = e.inv ≫ p := by rw [he, Iso.inv_hom_id_assoc]
  have hI : IsIntegralHom (specMapOfRingHom₂ (algebraMap Ω B)) := hs ▸ inferInstance
  haveI : Algebra.IsIntegral Ω B := ⟨fun x => (IsIntegralHom.SpecMap_iff.1 hI) x⟩
  refine subsingleton_HH_of_pullback_isIso e.inv K n ?_
  haveI : ((derivedEtalePullback Λ e.inv).obj K).IsLE 0 := mapDerivedCategory_isLE₂ _ K 0
  exact van_spec4h Ω B _ ((DerivedArrowOver.cart_isCartesianOfDegree _ K).bdd hK) n hn

end EtaleCohomologyTheory
