import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.QuasiProjective
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
open scoped MonObj TensorProduct
noncomputable section
namespace AbelianSurfaceModularity.RelativeGroupLawSpecialization
open SystemToSurfaceStatement (toQ)
abbrev ob (R : Type) [CommRing R] [Algebra ℚ R] : Over (Spec (.of ℚ)) := Over.mk (AV.sp ℚ R)
variable {R S T : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]
  {A V W : Over (Spec (.of ℚ))}
def mp (a : R →+* S) : ob S ⟶ ob R := Over.homMk (Spec.map (CommRingCat.ofHom a)) (Subsingleton.elim _ _)
theorem mp_mp (a : R →+* S) (b : S →+* T) : mp b ≫ mp a = mp (b.comp a) :=
  Over.OverMorphism.ext (Spec.map_comp _ _).symm
theorem mp_id : mp (RingHom.id R) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)
theorem cancel [IsSeparated A.hom] [IsDomain R] (a : R →+* S) (ha : Function.Injective a) {X Y : ob R ⟶ A}
    (h : mp a ≫ X = mp a ≫ Y) : X = Y := by
  have : IsDominant (Spec.map (CommRingCat.ofHom a)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot a).1 ha]; exact bot_le)⟩
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) A.hom (Subsingleton.elim _ _)
    (Spec.map (CommRingCat.ofHom a)) (congrArg Over.Hom.left h))
abbrev TT (A : Over (Spec (.of ℚ))) (R : Type) [CommRing R] [Algebra ℚ R] : Over (Spec (.of ℚ)) :=
  Over.mk (pullback.fst A.hom (AV.sp ℚ R) ≫ A.hom)
def pr : TT A R ⟶ A := Over.homMk (pullback.fst _ _) rfl
def qq : TT A R ⟶ ob R := Over.homMk (pullback.snd _ _) (Subsingleton.elim _ _)
def lf (X : V ⟶ A) (k : V ⟶ ob R) : V ⟶ TT A R :=
  Over.homMk (pullback.lift X.left k.left (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
@[reassoc] theorem familyLift_comp_proj (X : V ⟶ A) (k : V ⟶ ob R) : lf X k ≫ pr = X := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
@[reassoc] theorem lf_comp_qq (X : V ⟶ A) (k : V ⟶ ob R) : lf X k ≫ qq = k := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
theorem tt_ext {y z : V ⟶ TT A R} (h1 : y ≫ pr = z ≫ pr) (h2 : y ≫ qq = z ≫ qq) : y = z :=
  Over.OverMorphism.ext (pullback.hom_ext (congrArg Over.Hom.left h1) (congrArg Over.Hom.left h2))
@[reassoc] theorem comp_familyLift (h : W ⟶ V) (X : V ⟶ A) (k : V ⟶ ob R) : h ≫ lf X k = lf (h ≫ X) (h ≫ k) :=
  tt_ext (by rw [Category.assoc, familyLift_comp_proj, familyLift_comp_proj]) (by rw [Category.assoc, lf_comp_qq, lf_comp_qq])
def bc (a : R →+* S) : TT A S ⟶ TT A R := lf pr (qq ≫ mp a)
@[reassoc] theorem lf_comp_bc (a : R →+* S) (X : V ⟶ A) (k : V ⟶ ob S) : lf X k ≫ bc a = lf X (k ≫ mp a) := by
  rw [bc, comp_familyLift, familyLift_comp_proj, lf_comp_qq_assoc]
def mk (v : TT A R ⟶ A) : SchemeHomOver (pullback.snd A.hom (AV.sp ℚ R)) (pullback.snd A.hom (AV.sp ℚ R)) :=
  ⟨(lf v qq).left, pullback.lift_snd _ _ _⟩
theorem mk_fst (v : TT A R ⟶ A) : (mk v).1 ≫ pullback.fst _ _ = v.left := pullback.lift_fst _ _ _
theorem mk_sec (v : TT A R ⟶ A) (y : Spec (.of R) ⟶ pullback A.hom (AV.sp ℚ R)) (hy : y ≫ pullback.snd _ _ = 𝟙 _)
    (X : ob R ⟶ A) (hX : y ≫ pullback.fst _ _ = X.left) :
    y ≫ (mk v).1 ≫ pullback.fst _ _ = (lf X (𝟙 _) ≫ v).left := by
  rw [mk_fst, show y = (lf X (𝟙 _)).left from pullback.hom_ext (hX.trans (pullback.lift_fst _ _ _).symm)
    (hy.trans (pullback.lift_snd _ _ _).symm)]
  rfl

theorem epi_baseChange_ofReal : Epi (bc Complex.ofRealHom : TT A ℂ ⟶ TT A ℝ) := by
  have s : IsPullback (bc Complex.ofRealHom : TT A ℂ ⟶ TT A ℝ).left (pullback.snd _ _) (pullback.snd _ _)
      (AbelianVarietyProjective.sp ℝ ℂ) := IsPullback.of_right (by
    rw [show (bc Complex.ofRealHom : TT A ℂ ⟶ TT A ℝ).left ≫ pullback.fst _ _ = pullback.fst _ _ from
      pullback.lift_fst _ _ _, Subsingleton.elim (_ ≫ _) (AV.sp ℚ ℂ)]
    exact .of_hasPullback _ _) (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
  obtain ⟨⟨h1, h2⟩, -⟩ := AbelianVarietyProjective.fpqc' s
  have := @Flat.epi_of_flat_of_surjective _ _ _ h2 h1
  exact Over.epi_of_epi_left _

theorem desc [IsProper A.hom] [Smooth A.hom] (v : TT A R ⟶ A) :
    ∃ T : Subalgebra ℚ R, T.FG ∧ ∃ w : TT A T ⟶ A, bc T.val.toRingHom ≫ w = v := by
  obtain ⟨T, hT, -, g, -, hq⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation A.hom A.hom (mk v).1 (mk v).2 ∅
  have a : (bc T.val.toRingHom : TT A R ⟶ TT A T).left ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have k := hq _ _ a (pullback.lift_snd _ _ _) a (pullback.lift_snd _ _ _)
  refine ⟨T, hT, Over.homMk (g ≫ pullback.fst _ _) (Subsingleton.elim _ _), Over.OverMorphism.ext ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) k).trans (by rw [Category.assoc, a, mk_fst]))

theorem ex_pt (K B : Type) [Field K] [IsAlgClosed K] [CommRing B] [Nontrivial B] [Algebra K B]
    [Algebra.FiniteType K B] : Nonempty (B →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  exact ⟨(IsAlgClosed.lift : (B ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ _ m)⟩

theorem ex_ring {K : Type} [Field K] [IsAlgClosed K] [Algebra ℚ K] [Algebra.FiniteType ℚ T] (ρ : T →+* ℂ) (j : K →+* ℂ) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (i : B →+* ℂ) (e : K →+* B) (t : T →+* B) (s : B →+* K),
      Function.Injective i ∧ i.comp e = j ∧ i.comp t = ρ ∧ s.comp e = .id _ := by
  let _ := j.toAlgebra
  have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let θ : K ⊗[ℚ] T →ₐ[K] ℂ := Algebra.TensorProduct.lift (Algebra.ofId _ _)
    ⟨ρ, fun q => DFunLike.congr_fun (RingHom.ext_rat (ρ.comp (algebraMap ℚ T)) (algebraMap ℚ ℂ)) q⟩ fun _ _ => .all _ _
  have : Algebra.FiniteType K θ.range := .of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
  obtain ⟨s⟩ := ex_pt K θ.range
  exact ⟨θ.range, inferInstance, inferInstance, θ.range.val.toRingHom, algebraMap _ _,
    θ.rangeRestrict.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, s.toRingHom, Subtype.val_injective,
    rfl, by ext x; simp [θ], s.comp_algebraMap⟩

theorem spec [IsSeparated A.hom] [Algebra.FiniteType ℚ T] (ρ : T →+* ℂ) (j : Qb →+* ℂ) (w : TT A T ⟶ A) :
    ∃ κ : T →+* Qb, ∀ X Y : ob Qb ⟶ A, lf (mp j ≫ X) (mp ρ) ≫ w = mp j ≫ Y → lf X (mp κ) ≫ w = Y := by
  obtain ⟨B, _, _, i, e, t, s, hi, rfl, rfl, h3⟩ := ex_ring ρ j
  let _ := (e.comp (algebraMap ℚ Qb)).toAlgebra
  replace h3 : mp s ≫ mp e = 𝟙 _ := by rw [mp_mp, h3, mp_id]
  refine ⟨s.comp t, fun X Y h => ?_⟩
  rw [← mp_mp, ← mp_mp, Category.assoc, Category.assoc, ← comp_familyLift_assoc] at h
  have := congrArg (mp s ≫ ·) (cancel i hi h)
  simpa only [comp_familyLift_assoc, reassoc_of% h3, mp_mp] using this

end AbelianSurfaceModularity.RelativeGroupLawSpecialization
