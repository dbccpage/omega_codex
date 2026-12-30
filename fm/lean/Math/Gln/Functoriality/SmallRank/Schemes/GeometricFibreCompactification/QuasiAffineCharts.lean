import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.NoetherNormalisation
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.VanishingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GaloisCovers
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.PolynomialDivisibility
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.SpreadingOut
import Gln.Functoriality.SmallRank.Algebra.CommutativeAlgebra.RegularElementsGenericFibre
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.WeakLefschetz
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GenericProperties
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GenericBijectivity
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ProjectiveChartRings
theorem isOpenImmersion_restrict_of_bijective {X Y : SmallScheme₂} (f : X ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    [(f ⁻¹ᵁ V).toScheme.IsQuasiAffine] (hb : Function.Bijective (f.appLE V (f ⁻¹ᵁ V) le_rfl)) :
    IsOpenImmersion (f ∣_ V) := by
  have : IsAffine V.toScheme := hV
  have key : ∀ (φ ψ : (f ⁻¹ᵁ V : SmallScheme₂) ⟶ Y) (_ : φ = ψ) (e1 e2), φ.appLE V ⊤ e1 = ψ.appLE V ⊤ e2 := by
    rintro _ _ rfl _ _; rfl
  have H := key _ _ (morphismRestrict_ι f V) (by intro p _; exact ((f ∣_ V) p).2) (by intro p _; exact p.2)
  rw [← Scheme.Hom.appLE_comp_appLE _ _ V ⊤ ⊤ (by intro p _; exact p.2) le_top,
    ← Scheme.Hom.appLE_comp_appLE _ _ V (f ⁻¹ᵁ V) ⊤ le_rfl (by intro p _; exact p.2),
    ι_appLE_top, ι_appLE_top] at H
  have e0 : (f ∣_ V).appLE ⊤ ⊤ le_top = (f ∣_ V).appTop := Scheme.Hom.appLE_eq_app _
  rw [e0] at H
  have : IsIso (f.appLE V (f ⁻¹ᵁ V) le_rfl) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have e2 : (f ∣_ V).appTop = V.topIso.hom ≫ f.appLE V (f ⁻¹ᵁ V) le_rfl ≫ (f ⁻¹ᵁ V).topIso.inv := by
    rw [← H, Iso.hom_inv_id_assoc]
  have : IsIso (f ∣_ V).appTop := by rw [e2]; infer_instance
  have e3 : f ∣_ V = (f ⁻¹ᵁ V).toScheme.toSpecΓ ≫ Spec.map (f ∣_ V).appTop ≫ inv V.toScheme.toSpecΓ := by
    rw [← Scheme.toSpecΓ_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e3]; infer_instance
theorem isQuasiAffine_of_affineBasicOpenCover {Z : SmallScheme₂} (W U : Z.Opens) (hWU : W = U) (G : Finset Γ(Z, U)) (hG : IsAffineBasicOpenCover U G) :
    W.toScheme.IsQuasiAffine := by
  subst hWU
  have hc : IsCompact (W : Set Z) := by
    rw [← hG.2]
    simp only [TopologicalSpace.Opens.coe_iSup]
    exact G.isCompact_biUnion fun g hg => (hG.1 g hg).isCompact
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hc
  refine Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen _ fun x => ?_
  have hx : x.1 ∈ (⨆ g ∈ G, Z.basicOpen g) := by rw [hG.2]; exact x.2
  simp only [TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨g, hg, hxg⟩ := hx
  refine ⟨W.ι.appLE W ⊤ (Scheme.Opens.ι_preimage_self W).ge g, ?_, ?_⟩
  · rw [Scheme.basicOpen_appLE, top_inf_eq, ← W.ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (Z.basicOpen_le g)]
    exact hG.1 g hg
  · rw [Scheme.basicOpen_appLE, top_inf_eq]; exact hxg
theorem bij_norm {Z Y : SmallScheme₂} (F : Z ⟶ Y) [QuasiCompact F] [QuasiSeparated F] {V : Y.Opens}
    (hV : IsAffineOpen V) (hfin : (F.app V).hom.Finite) (e) :
    Function.Bijective (F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ V) (F ⁻¹ᵁ V) e) := by
  let := (F.app V).hom.toAlgebra
  have hv : Function.Bijective (integralClosure Γ(Y, V) Γ(Z, F ⁻¹ᵁ V)).val :=
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hfin.to_isIntegral y⟩, rfl⟩⟩
  have H : F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ V) (F ⁻¹ᵁ V) e = (F.normalizationObjIso hV).hom ≫
      CommRingCat.ofHom (integralClosure Γ(Y, V) Γ(Z, F ⁻¹ᵁ V)).val.toRingHom :=
    (F.normalizationObjIso_hom_val hV).symm
  rw [H]
  exact hv.comp (ConcreteCategory.bijective_of_isIso (F.normalizationObjIso hV).hom)
theorem fin_app_norm {Z Y : SmallScheme₂} (F : Z ⟶ Y) [QuasiCompact F] [QuasiSeparated F] {V : Y.Opens}
    (hV : IsAffineOpen V) (hfin : (F.app V).hom.Finite) : (F.fromNormalization.app V).hom.Finite := by
  letI := (F.app V).hom.toAlgebra
  have hv : Function.Bijective (integralClosure Γ(Y, V) Γ(Z, F ⁻¹ᵁ V)).val :=
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hfin.to_isIntegral y⟩, rfl⟩⟩
  let e := RingEquiv.ofBijective (integralClosure Γ(Y, V) Γ(Z, F ⁻¹ᵁ V)).val.toRingHom hv
  have h1 : algebraMap Γ(Y, V) (integralClosure Γ(Y, V) Γ(Z, F ⁻¹ᵁ V)) =
      e.symm.toRingHom.comp (F.app V).hom := by
    ext y
    change (algebraMap Γ(Y, V) Γ(Z, F ⁻¹ᵁ V) y) = e (e.symm ((F.app V).hom y))
    rw [RingEquiv.apply_symm_apply]
    rfl
  rw [F.fromNormalization_app hV, CommRingCat.hom_comp, CommRingCat.hom_ofHom, h1]
  exact (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2).comp
    ((RingHom.Finite.of_surjective _ e.symm.surjective).comp hfin)
theorem surj_eqToHom {X : SmallScheme₂} {U V : X.Opens} (h : U = V) :
    Function.Surjective (X.presheaf.map (eqToHom h).op).hom := by
  subst h; rw [eqToHom_refl, op_id, X.presheaf.map_id]; exact Function.surjective_id
set_option backward.isDefEq.respectTransparency.types false in
theorem fin_norm {R : Type} [CommRing R] {M : ℕ} {Z : SmallScheme₂} (F : Z ⟶ UnitaryShimuraModels.PP R M) [QuasiCompact F]
    [QuasiSeparated F] (hfin : ∀ i, (F.app (chartD R M i)).hom.Finite) : IsFinite F.fromNormalization := by
  have hcov : ⨆ i, chartD R M i = ⊤ := Proj.iSup_basicOpen_eq_top _
    (fun j : Fin (M + 1) => (X j : MvPolynomial (Fin (M + 1)) R)) (ProjSpace.irrelevant_le_span_X R M)
  have isAffineOpen_coverInter : ∀ i, IsAffineOpen (chartD R M i) := fun i =>
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R M i) one_pos
  rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsFinite) (fun i => ⟨chartD R M i, isAffineOpen_coverInter i⟩) hcov]
  intro i
  refine ⟨(isAffineOpen_coverInter i).preimage F.fromNormalization, ?_⟩
  rw [morphismRestrict_appTop]
  have key : ∀ W, W = chartD R M i → (F.fromNormalization.app W).hom.Finite := by
    intro W hW; subst hW
    exact fin_app_norm F (isAffineOpen_coverInter i) (hfin i)
  refine RingHom.Finite.comp ?_ (key _ (Scheme.Opens.ι_image_top _))
  exact RingHom.Finite.of_surjective _ (surj_eqToHom _)
theorem basicOpen_ratio {R : Type} [CommRing R] {M : ℕ} (i j : Fin (M + 1)) :
    (UnitaryShimuraModels.PP R M).basicOpen (chartSec R M i (ProjSpace.ratio R M i j)) = chartD R M i ⊓ chartD R M j := by
  have h1 : projChartInclusion R M i ⁻¹ᵁ (UnitaryShimuraModels.PP R M).basicOpen (chartSec R M i (ProjSpace.ratio R M i j)) =
      PrimeSpectrum.basicOpen (ProjSpace.ratio R M i j) := by
    have := Scheme.basicOpen_appLE (projChartInclusion R M i) ⊤ (chartD R M i) (top_le_projChartInclusion_preimage i) (chartSec R M i (ProjSpace.ratio R M i j))
    rw [projChartInclusion_appLE_chartSec, basicOpen_eq_of_affine, top_inf_eq] at this
    exact this.symm
  have h2 : projChartInclusion R M i ⁻¹ᵁ (chartD R M i ⊓ chartD R M j) = PrimeSpectrum.basicOpen (ProjSpace.ratio R M i j) := by
    rw [Scheme.Hom.preimage_inf, projChartInclusion_preimage_chartD, projChartInclusion_preimage_chartD, ProjSpace.ratio_self]; simp only [PrimeSpectrum.basicOpen_one]
    exact top_inf_eq _
  have h3 := congrArg (fun W => projChartInclusion R M i ''ᵁ W) (h1.trans h2.symm)
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Proj.opensRange_awayι] at h3
  rw [inf_eq_right.mpr ((UnitaryShimuraModels.PP R M).basicOpen_le _), ← inf_assoc, inf_idem] at h3
  exact h3
end ProjectiveChartRings
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ProjectiveChartRings
theorem cptOfMap {κ : Type} [Field κ] {Z : SmallScheme₂} [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp κ) {n : ℕ} (U : Fin (n + 1) → Z.Opens)
    (r : ∀ i, Fin (n + 1) → Γ(Z, U i)) (F : Z ⟶ UnitaryShimuraModels.PP κ n) (hF : F ≫ ProjSpace.π κ n = h)
    (hpre : ∀ i, F ⁻¹ᵁ chartD κ n i = U i)
    (hr : ∀ i j, F.appLE (chartD κ n i) (U i) (hpre i).ge (chartSec κ n i (ProjSpace.ratio κ n i j)) = r i j)
    (hfin : ∀ i, (F.app (chartD κ n i)).hom.Finite) (hqa : ∀ i, ∃ G, IsAffineBasicOpenCover (U i) G) :
    Nonempty (Cpt h U r) := by
  have : QuasiCompact (F ≫ ProjSpace.π κ n) := by rw [hF]; infer_instance
  have : QuasiCompact F := QuasiCompact.of_comp F (ProjSpace.π κ n)
  have isAffineOpen_coverInter : ∀ i, IsAffineOpen (chartD κ n i) := fun i =>
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one κ n i) one_pos
  have hcov : ⨆ i, chartD κ n i = ⊤ := Proj.iSup_basicOpen_eq_top _
    (fun j : Fin (n + 1) => (X j : MvPolynomial (Fin (n + 1)) κ)) (ProjSpace.irrelevant_le_span_X κ n)
  have : IsFinite F.fromNormalization := fin_norm F hfin
  have hjp : F.toNormalization ≫ F.fromNormalization = F := F.toNormalization_fromNormalization
  have pre : ∀ i, F.toNormalization ⁻¹ᵁ (F.fromNormalization ⁻¹ᵁ chartD κ n i) = U i := fun i => by
    rw [← Scheme.Hom.comp_preimage, hjp, hpre]
  have bij : ∀ i, Function.Bijective
      (F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ chartD κ n i) (U i) (pre i).ge) := by
    intro i
    have key : ∀ V (_ : F ⁻¹ᵁ chartD κ n i = V) e,
        Function.Bijective (F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ chartD κ n i) V e) := by
      intro V hV e; subst hV; exact bij_norm F (isAffineOpen_coverInter i) (hfin i) e
    exact key _ (hpre i) _
  have hcov' : ⨆ i, F.fromNormalization ⁻¹ᵁ chartD κ n i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
  have oi : IsOpenImmersion F.toNormalization := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsOpenImmersion) _ hcov']
    intro i
    obtain ⟨G, hG⟩ := hqa i
    have : (F.toNormalization ⁻¹ᵁ (F.fromNormalization ⁻¹ᵁ chartD κ n i)).toScheme.IsQuasiAffine :=
      isQuasiAffine_of_affineBasicOpenCover _ _ (pre i) G hG
    refine isOpenImmersion_restrict_of_bijective _ _ ((isAffineOpen_coverInter i).preimage _) ?_
    have key : ∀ V (_ : F.toNormalization ⁻¹ᵁ (F.fromNormalization ⁻¹ᵁ chartD κ n i) = V) e,
        Function.Bijective (F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ chartD κ n i) V e) →
        Function.Bijective (F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ chartD κ n i)
          (F.toNormalization ⁻¹ᵁ (F.fromNormalization ⁻¹ᵁ chartD κ n i)) le_rfl) := by
      intro V hV e hb; subst hV; exact hb
    exact key _ (pre i) _ (bij i)
  have gen : ∀ i (φ : Z ⟶ UnitaryShimuraModels.PP κ n) (_ : φ = F) e, φ.appLE (chartD κ n i) (U i) e = F.appLE (chartD κ n i) (U i) (hpre i).ge := by
    rintro _ _ rfl _; rfl
  exact ⟨{
    Zb := F.normalization
    hb := F.fromNormalization ≫ ProjSpace.π κ n
    j := F.toNormalization
    op := oi
    proj := ⟨n, F.fromNormalization, inferInstance, rfl⟩
    ov := by rw [← Category.assoc, hjp, hF]
    Ub := fun i => F.fromNormalization ⁻¹ᵁ chartD κ n i
    aff := fun i => (isAffineOpen_coverInter i).preimage _
    cov := hcov'
    pre := pre
    bij := bij
    inter := fun i i' t ht => by
      have H := Scheme.Hom.appLE_comp_appLE F.toNormalization F.fromNormalization (chartD κ n i)
        (F.fromNormalization ⁻¹ᵁ chartD κ n i) (U i) le_rfl (pre i).ge
      rw [gen i _ hjp] at H
      have H2 := ConcreteCategory.congr_hom H (chartSec κ n i (ProjSpace.ratio κ n i i'))
      rw [hr] at H2
      have e2 := (bij i).1 (ht.trans H2.symm)
      rw [e2]
      refine (Scheme.basicOpen_appLE _ _ _ _ _).trans ?_
      rw [basicOpen_ratio, Scheme.Hom.preimage_inf, ← inf_assoc, inf_idem] }⟩
end ProjectiveChartRings
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open UnitaryShimuraModels (Coc)
noncomputable section
namespace UniformisedCompactification
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ProjectiveChartRings
theorem restrictSection_restrictSection {Z : SmallScheme₂} {U V W : Z.Opens} (e1 : V ≤ U) (e2 : W ≤ V) (x : Γ(Z, U)) :
    restrictSection₂ e2 (restrictSection₂ e1 x) = restrictSection₂ (e2.trans e1) x := by
  simp only [restrictSection₂]; rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
theorem cocycle_of {X Z : SmallScheme₂} (ω : Coc X) (a : Z ⟶ X) {M : ℕ} (s : Fin M → LocalSectionFamily₂ ω a)
    (r : ∀ i, Fin M → Γ(Z, ω.nz a (s i))) (hr : ∀ i j, IsRat ω a (s i) (s j) 1 (r i j)) (i j l : Fin M) :
    restrictSection₂ (inf_le_left : ω.nz a (s i) ⊓ ω.nz a (s j) ≤ _) (r i l) =
      restrictSection₂ inf_le_left (r i j) * restrictSection₂ inf_le_right (r j l) := by
  let P : ω.I → Z.Opens := fun m => (ω.nz a (s i) ⊓ ω.nz a (s j)) ⊓ Z.basicOpen (s i m)
  have hPW : ∀ m, P m ≤ ω.nz a (s i) ⊓ ω.nz a (s j) := fun m => inf_le_left
  have hcov : ω.nz a (s i) ⊓ ω.nz a (s j) ≤ ⨆ m, P m := by
    rw [← inf_iSup_eq]; exact le_inf le_rfl inf_le_left
  refine TopCat.Sheaf.eq_of_locally_eq' Z.sheaf P _ (fun m => homOfLE (hPW m)) hcov _ _ fun m => ?_
  change restrictSection₂ (hPW m) _ = restrictSection₂ (hPW m) _
  have hPa : P m ≤ a ⁻¹ᵁ ω.U m := inf_le_right.trans (Z.basicOpen_le _)
  have hPi : P m ≤ ω.nz a (s i) := inf_le_left.trans inf_le_left
  have hPj : P m ≤ ω.nz a (s j) := inf_le_left.trans inf_le_right
  have A := congrArg (restrictSection₂ (le_inf hPa hPi)) (hr i j m)
  have B := congrArg (restrictSection₂ (le_inf hPa hPi)) (hr i l m)
  have C := congrArg (restrictSection₂ (le_inf hPa hPj)) (hr j l m)
  simp only [restrictSection_restrictSection, map_mul, pow_one] at A B C
  simp only [restrictSection_restrictSection, map_mul]
  have u := isUnit_restrictSection (s i m) hPa inf_le_right
  apply u.mul_right_cancel
  rw [← B, C, A]; ring
theorem cpt_succ (hR : SectionRatiosExistUnique) {κ : Type} [Field κ] {X Z : SmallScheme₂} [IsQuasiCompactSeparated Z] (ω : Coc X) (a : Z ⟶ X)
    (h : Z ⟶ Sp κ) (k n : ℕ) (s : Fin (n + 1) → LocalSectionFamily₂ ω a) (r : ∀ i, Fin (n + 1) → Γ(Z, ω.nz a (s i)))
    (G : ∀ i, Finset Γ(Z, ω.nz a (s i))) (hG : Good ω a h k (n + 1) s r G) :
    Nonempty (Cpt h (fun i => ω.nz a (s i)) r) := by
  have h1 : ∀ i, r i i = 1 := fun i => by
    have H := (hR X Z ω a k 1 (s i) (s i) (hG.sec i) (by rw [mul_one]; exact hG.sec i)).1
    refine H.unique (hG.rat i i) fun m => ?_
    simp only [map_one, one_mul, pow_one]
  have hb : ∀ i j, Z.basicOpen (r i j) = ω.nz a (s i) ⊓ ω.nz a (s j) := fun i j =>
    (hR X Z ω a k 1 (s i) (s j) (hG.sec i) (by rw [mul_one]; exact hG.sec j)).2 _ (hG.rat i j)
  obtain ⟨F, hF, hpre, hr⟩ := toProjSpace h (fun i => ω.nz a (s i)) hG.cov r h1 hb
    (cocycle_of ω a s r hG.rat)
  refine cptOfMap h _ r F hF hpre (fun i j => hr i j _) (fun i => ?_) (fun i => ⟨G i, hG.aff i, hG.sup i⟩)
  have key : ∀ V (_ : F ⁻¹ᵁ chartD κ n i = V) e, (F.appLE (chartD κ n i) V e).hom.Finite →
      (F.app (chartD κ n i)).hom.Finite := by
    intro V hV e hf; subst hV; rwa [Scheme.Hom.appLE_eq_app] at hf
  refine key _ (hpre i) (hpre i).ge ?_
  have hfin := hG.fin i
  subst hF
  have e1 : eval₂Hom (sectionsStructureHom (F ≫ ProjSpace.π κ n) (ω.nz a (s i))) (r i) =
      (F.appLE (chartD κ n i) _ (hpre i).ge).hom.comp (eval₂Hom (((ProjSpace.π κ n).appLE ⊤ (chartD κ n i)
        le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom)
        (fun j => chartSec κ n i (ProjSpace.ratio κ n i j))) := by
    rw [MvPolynomial.comp_eval₂Hom]
    congr 1
    · unfold sectionsStructureHom
      rw [← Scheme.Hom.appLE_comp_appLE F (ProjSpace.π κ n) ⊤ (chartD κ n i) _ _ (hpre i).ge]
      rfl
    · funext j; exact (hr i j _).symm
  rw [e1] at hfin
  exact RingHom.Finite.of_comp_finite hfin
end ProjectiveChartRings
theorem normalisation_projectiveSpace (hR : SectionRatiosExistUnique) : ProjectiveNormalisationExists := by
  intro κ _ _ X Z _ ω a _ h _ k M s r G hG
  cases M with
  | zero =>
    have hc := hG.cov
    rw [iSup_of_empty] at hc
    have : IsEmpty Z := ⟨fun x => by
      have hx : x ∈ (⊤ : Z.Opens) := trivial
      rw [← hc] at hx; simp at hx⟩
    exact ⟨{
      Zb := Z
      hb := h
      j := 𝟙 Z
      proj := ⟨0, isInitialOfIsEmpty.to _, inferInstance, isInitialOfIsEmpty.hom_ext _ _⟩
      ov := Category.id_comp h
      Ub := fun i => i.elim0
      aff := fun i => i.elim0
      cov := by rw [iSup_of_empty]; exact hc
      pre := fun i => i.elim0
      bij := fun i => i.elim0
      inter := fun i => i.elim0 }⟩
  | succ n => exact ProjectiveChartRings.cpt_succ hR ω a h k n s r G hG
end UniformisedCompactification
end
end
section
open Polynomial
noncomputable section
namespace UniformisedCompactification
namespace NormalisationOpenImmersion
section poly
variable {E I : Type} [CommRing E] [Fintype I] [DecidableEq I]

def nodalPolynomial (t : I → E) : E[X] := ∏ c, (X - C (t c))
def nodalErasePolynomial (t : I → E) (c : I) : E[X] := ∏ c' ∈ Finset.univ.erase c, (X - C (t c'))
def lagrangeNumerator₂ (t y : I → E) : E[X] := ∑ c, C (y c) * nodalErasePolynomial t c

omit [DecidableEq I] in
theorem nodalPolynomial_monic (t : I → E) : (nodalPolynomial t).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem derivative_nodalPolynomial (t : I → E) : derivative (nodalPolynomial t) = ∑ c, nodalErasePolynomial t c := by
  rw [nodalPolynomial, derivative_prod_finset]
  simp [nodalErasePolynomial]

theorem nodalErasePolynomial_mul (t : I → E) (c : I) : nodalErasePolynomial t c * (X - C (t c)) = nodalPolynomial t := by
  rw [nodalErasePolynomial, nodalPolynomial, mul_comm]
  exact Finset.mul_prod_erase _ (fun c' => X - C (t c')) (Finset.mem_univ c)

theorem eval_nodalErasePolynomial_of_ne (t : I → E) {c c0 : I} (h : c ≠ c0) : (nodalErasePolynomial t c).eval (t c0) = 0 := by
  rw [nodalErasePolynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩) (by simp)

theorem eval_nodalPolynomial (t : I → E) (c0 : I) : (nodalPolynomial t).eval (t c0) = 0 := by
  rw [← nodalErasePolynomial_mul t c0]; simp

theorem eval_lagrangeNumerator (t y : I → E) (c0 : I) : (lagrangeNumerator₂ t y).eval (t c0) = y c0 * (nodalErasePolynomial t c0).eval (t c0) := by
  rw [lagrangeNumerator₂, eval_finsetSum, Finset.sum_eq_single c0]
  · simp
  · intro c _ hc; simp [eval_nodalErasePolynomial_of_ne t hc]
  · simp

theorem eval_deriv (t : I → E) (c0 : I) :
    (derivative (nodalPolynomial t)).eval (t c0) = (nodalErasePolynomial t c0).eval (t c0) := by
  rw [derivative_nodalPolynomial, eval_finsetSum, Finset.sum_eq_single c0]
  · intro c _ hc; exact eval_nodalErasePolynomial_of_ne t hc
  · simp

theorem map_nodalErasePolynomial (g : E →+* E) (π : Equiv.Perm I) (t : I → E) (ht : ∀ c, g (t c) = t (π c)) (c : I) :
    (nodalErasePolynomial t c).map g = nodalErasePolynomial t (π c) := by
  rw [nodalErasePolynomial, nodalErasePolynomial, Polynomial.map_prod]
  refine Finset.prod_equiv π (by simp) fun i _ => by simp [ht]

omit [DecidableEq I] in
theorem map_nodalPolynomial (g : E →+* E) (π : Equiv.Perm I) (t : I → E) (ht : ∀ c, g (t c) = t (π c)) :
    (nodalPolynomial t).map g = nodalPolynomial t := by
  rw [nodalPolynomial, Polynomial.map_prod]
  refine Fintype.prod_equiv π _ _ fun i => by simp [ht]

theorem map_lagrangeNumerator (g : E →+* E) (π : Equiv.Perm I) (t y : I → E) (ht : ∀ c, g (t c) = t (π c))
    (hy : ∀ c, g (y c) = y (π c)) : (lagrangeNumerator₂ t y).map g = lagrangeNumerator₂ t y := by
  rw [lagrangeNumerator₂, Polynomial.map_sum]
  refine Fintype.sum_equiv π _ _ fun i => ?_
  rw [Polynomial.map_mul, map_nodalErasePolynomial g π t ht, map_C, hy]

theorem nodalPolynomial_dvd_derivative_mul {Q : E[X]} (t : I → E) (h : ∀ c, Q.eval (t c) = 0) :
    nodalPolynomial t ∣ derivative (nodalPolynomial t) * Q := by
  have h1 : ∀ c, ∃ R, Q = (X - C (t c)) * R := fun c => dvd_iff_isRoot.2 (h c)
  choose R hR using h1
  refine ⟨∑ c, R c, ?_⟩
  rw [derivative_nodalPolynomial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← nodalErasePolynomial_mul t c]
  conv_lhs => rw [hR c]
  ring
end poly

section orbit
variable {Δ E : Type} [Group Δ] [CommRing E] (H : Subgroup Δ) (a : Δ → E →+* E)

def hat (f : E) (c : Δ ⧸ H) : E := a (Quotient.out c)⁻¹ f

variable {H a} (hm : ∀ δ δ', a (δ * δ') = (a δ').comp (a δ))
include hm

theorem hat_mk {f : E} (hf : ∀ η ∈ H, a η f = f) (σ : Δ) : hat H a f (σ : Δ ⧸ H) = a σ⁻¹ f := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H σ
  rw [hat, hh, mul_inv_rev, hm]
  simp [hf _ (H.inv_mem h.2)]

theorem hat_smul {f : E} (hf : ∀ η ∈ H, a η f = f) (τ : Δ) (c : Δ ⧸ H) :
    a τ (hat H a f c) = hat H a f (MulAction.toPerm τ⁻¹ c) := by
  induction c using QuotientGroup.induction_on with
  | H σ =>
    have : MulAction.toPerm τ⁻¹ (σ : Δ ⧸ H) = ((τ⁻¹ * σ : Δ) : Δ ⧸ H) := rfl
    rw [this, hat_mk hm hf, hat_mk hm hf, mul_inv_rev, inv_inv, hm]
    rfl
end orbit

section theta
variable {Δ E κ : Type} [Group Δ] [Finite Δ] [CommRing E] [Field κ]

theorem sep_elem (i : κ →+* E) (χ₁ χ₂ : E →+* κ) (h₁ : χ₁.comp i = RingHom.id κ)
    (h₂ : χ₂.comp i = RingHom.id κ) (hne : χ₁ ≠ χ₂) : ∃ u, χ₁ u = 1 ∧ χ₂ u = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, χ₁ x ≠ χ₂ x := by
    by_contra h
    push Not at h
    exact hne (RingHom.ext h)
  have e₁ : ∀ r, χ₁ (i r) = r := fun r => RingHom.congr_fun h₁ r
  have e₂ : ∀ r, χ₂ (i r) = r := fun r => RingHom.congr_fun h₂ r
  refine ⟨(x - i (χ₂ x)) * i (χ₁ x - χ₂ x)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_sub, e₁, e₁]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  · simp [e₂]

theorem exists_theta (H : Subgroup Δ) (a : Δ → E →+* E) (d : E →+* κ) (i : κ →+* E)
    (h1 : a 1 = RingHom.id E) (hm : ∀ δ δ', a (δ * δ') = (a δ').comp (a δ))
    (hi : ∀ δ, (d.comp (a δ)).comp i = RingHom.id κ) (hs : ∀ δ, δ ∉ H → d.comp (a δ) ≠ d) :
    ∃ θ, (∀ η ∈ H, a η θ = θ) ∧ (∀ σ ∈ H, d (a σ⁻¹ θ) = 1) ∧ ∀ σ, σ ∉ H → d (a σ⁻¹ θ) = 0 := by
  classical
  have : Fintype Δ := Fintype.ofFinite _
  have hne : ∀ η ∈ H, ∀ δ, δ ∉ H → d.comp (a η) ≠ d.comp (a δ) := by
    intro η hη δ hδ he
    refine hs (η⁻¹ * δ) (fun h => hδ ?_) ?_
    · simpa using H.mul_mem hη h
    · ext x
      have h2 := RingHom.congr_fun he (a η⁻¹ x)
      simp only [RingHom.comp_apply] at h2
      have h3 : a η (a η⁻¹ x) = x := by
        have := RingHom.congr_fun (hm η⁻¹ η) x
        simpa [h1] using this.symm
      rw [h3] at h2
      have h4 := RingHom.congr_fun (hm η⁻¹ δ) x
      simp only [RingHom.comp_apply] at h4 ⊢
      rw [h4, h2]
  have ex : ∀ η : H, ∀ δ : {δ // δ ∉ H}, ∃ u, d (a η u) = 1 ∧ d (a δ u) = 0 := fun η δ =>
    sep_elem i (d.comp (a η)) (d.comp (a δ)) (hi _) (hi _) (hne η η.2 δ δ.2)
  choose u hu1 hu0 using ex
  let b : E := ∏ δ : {δ // δ ∉ H}, (1 - ∏ η : H, (1 - u η δ))
  have hb1 : ∀ η : H, d (a η b) = 1 := by
    intro η
    simp only [b, map_prod, map_sub, map_one]
    refine Finset.prod_eq_one fun δ _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ η) (by rw [hu1]; simp)]
    simp
  have hb0 : ∀ δ, δ ∉ H → d (a δ b) = 0 := by
    intro δ hδ
    simp only [b, map_prod, map_sub, map_one]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨δ, hδ⟩ : {δ // δ ∉ H})) ?_
    simp [hu0 _ ⟨δ, hδ⟩]
  have hc : ∀ (σ : Δ) (η : H), d (a σ (a η b)) = d (a (η * σ) b) := by
    intro σ η
    rw [hm]; rfl
  refine ⟨∏ η : H, a η b, ?_, ?_, ?_⟩
  · intro η hη
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulRight (⟨η, hη⟩ : H)) _ _ fun h => ?_
    simp [hm]
  · intro σ hσ
    rw [map_prod, map_prod]
    refine Finset.prod_eq_one fun η _ => ?_
    rw [hc]
    exact hb1 ⟨_, H.mul_mem η.2 (H.inv_mem hσ)⟩
  · intro σ hσ
    rw [map_prod, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : H)) ?_
    rw [hc]
    refine hb0 _ fun h => hσ ?_
    simpa using H.inv_mem h
end theta
end NormalisationOpenImmersion
end UniformisedCompactification
end
end
section
open Polynomial
noncomputable section
namespace UniformisedCompactification
namespace NormalisationOpenImmersion

theorem etale_std {A F : Type} [CommRing A] [CommRing F] (p : A →+* F) (P : A[X]) (hP : P.Monic) (θ : F)
    (h0 : P.eval₂ p θ = 0) (h2 : ∀ y, ∃ Q : A[X], Q.eval₂ p θ = y * P.derivative.eval₂ p θ)
    (h3 : ∀ Q : A[X], Q.eval₂ p θ = 0 → P ∣ P.derivative * Q) :
    ((algebraMap F (Localization.Away (P.derivative.eval₂ p θ))).comp p).Etale := by
  set e := P.derivative.eval₂ p θ with he
  let L := Localization.Away e
  letI alg : Algebra A L := ((algebraMap F L).comp p).toAlgebra
  have hal : algebraMap A L = (algebraMap F L).comp p := rfl
  let SP : StandardEtalePair A := ⟨P, hP, P.derivative, ⟨1, 0, 1, by simp⟩⟩
  let x : L := algebraMap F L θ
  have hx : ∀ Q : A[X], aeval x Q = algebraMap F L (Q.eval₂ p θ) := by
    intro Q
    rw [aeval_def, hal, Polynomial.hom_eval₂]
  have hm : SP.HasMap x := ⟨by
    show aeval x P = 0
    rw [hx, h0, map_zero], by
    show IsUnit (aeval x P.derivative)
    rw [hx]
    exact IsLocalization.Away.algebraMap_isUnit e⟩
  let φ : SP.Ring →ₐ[A] L := SP.lift x hm
  have hφ : ∀ Q : A[X], φ (aeval SP.X Q) = algebraMap F L (Q.eval₂ p θ) := by
    intro Q
    rw [← hx, ← aeval_algHom_apply, StandardEtalePair.lift_X]
  have hg : IsUnit (aeval SP.X P.derivative) := SP.hasMap_X.2
  have hf : aeval SP.X P = 0 := SP.hasMap_X.1
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let pres : StandardEtalePresentation A SP.Ring :=
      ⟨SP, SP.X, SP.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
    obtain ⟨Q, n, hQ⟩ := pres.exists_mul_aeval_x_g_pow_eq_aeval_x w
    change w * aeval SP.X P.derivative ^ n = aeval SP.X Q at hQ
    have h4 : algebraMap F L (Q.eval₂ p θ) = 0 := by
      rw [← hφ, ← hQ, map_mul, hw, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e) L _).1 h4
    have h5 : (P.derivative ^ m * Q).eval₂ p θ = 0 := by
      rw [eval₂_mul, eval₂_pow]
      exact hm'
    obtain ⟨R, hR⟩ := h3 _ h5
    have h6 : aeval SP.X P.derivative * (aeval SP.X P.derivative ^ m * aeval SP.X Q) = 0 := by
      have := congrArg (aeval SP.X) hR
      simpa [hf] using this
    have h7 : aeval SP.X Q = 0 := by
      have h8 := (hg.mul (hg.pow m)).mul_right_eq_zero.1 (by rw [mul_assoc]; exact h6)
      exact h8
    rw [h7] at hQ
    exact ((hg.pow n).mul_left_eq_zero).1 hQ
  have surj : Function.Surjective φ := by
    intro l
    obtain ⟨m, y, hl⟩ := IsLocalization.Away.surj e l
    obtain ⟨Q, hQ⟩ := h2 y
    obtain ⟨u, hu⟩ := hg.exists_right_inv
    have hu' : algebraMap F L e * φ u = 1 := by
      have := congrArg φ hu
      rwa [map_mul, hφ, map_one] at this
    refine ⟨aeval SP.X Q * u ^ (m + 1), ?_⟩
    rw [map_mul, hφ, hQ, map_pow, map_mul, ← hl]
    calc _ = l * (algebraMap F L e * φ u) ^ (m + 1) := by ring
      _ = l := by rw [hu']; simp
  have : Algebra.Etale A L := Algebra.Etale.of_equiv (AlgEquiv.ofBijective φ ⟨inj, surj⟩)
  exact this

end NormalisationOpenImmersion
end UniformisedCompactification
end
end
section
open TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace NormalisationOpenImmersion
section
variable {R E ι : Type} [CommRing R] [CommRing E] [Algebra R E]

def mu (g : E →ₐ[R] E) : E ⊗[R] E →ₐ[R] E := Algebra.TensorProduct.productMap (AlgHom.id R E) g

theorem mu_tmul (g : E →ₐ[R] E) (x y : E) : mu g (x ⊗ₜ[R] y) = x * g y := by simp [mu]

theorem exists_sep (g : E →ₐ[R] E) (h : Ideal.span (Set.range fun y => g y - y) = ⊤) :
    ∃ t : E ⊗[R] E, mu (AlgHom.id R E) t = 1 ∧ mu g t = 0 := by
  have h1 : (1 : E) ∈ Ideal.span (Set.range fun y => g y - y) := by rw [h]; trivial
  refine Submodule.span_induction (p := fun c _ => ∃ t : E ⊗[R] E, mu (AlgHom.id R E) t = c ∧ mu g t = 0)
    ?_ ?_ ?_ ?_ h1
  · rintro _ ⟨y, rfl⟩
    exact ⟨g y ⊗ₜ 1 - 1 ⊗ₜ y, by simp [mu_tmul], by simp [mu_tmul]⟩
  · exact ⟨0, by simp, by simp⟩
  · rintro x y _ _ ⟨t, h1, h2⟩ ⟨u, h3, h4⟩
    exact ⟨t + u, by simp [h1, h3], by simp [h2, h4]⟩
  · rintro c x _ ⟨t, h1, h2⟩
    exact ⟨(c ⊗ₜ 1) * t, by simp [mu_tmul, h1], by simp [mu_tmul, h2]⟩

variable [Fintype ι] [DecidableEq ι] (a : ι → E →ₐ[R] E) (i0 : ι) (h0 : a i0 = AlgHom.id R E)
  (tr : E →ₗ[R] R) (htr : ∀ b, algebraMap R E (tr b) = ∑ i, a i b) (S : Finset (E × E))
  (hd : ∀ i, mu (a i) (∑ s ∈ S, s.1 ⊗ₜ[R] s.2) = if i = i0 then 1 else 0)
include h0 htr hd

theorem dual_basis (b : E) : ∑ s ∈ S, tr (s.2 * b) • s.1 = b := by
  have h1 : ∀ i, ∑ s ∈ S, s.1 * a i s.2 = if i = i0 then 1 else 0 := by
    intro i; rw [← hd i, map_sum]; simp [mu_tmul]
  calc ∑ s ∈ S, tr (s.2 * b) • s.1 = ∑ s ∈ S, ∑ i, (s.1 * a i s.2) * a i b := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Algebra.smul_def, htr, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]; ring
    _ = ∑ i, (∑ s ∈ S, s.1 * a i s.2) * a i b := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = b := by simp [h1, h0]

theorem recon (w : E ⊗[R] E) : ∑ s ∈ S, ∑ i, (mu (a i) w * a i s.2) ⊗ₜ[R] s.1 = w := by
  induction w with
  | zero => simp
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    simp only [map_add, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  | tmul u v =>
    have h2 : ∀ s : E × E, ∑ i, (mu (a i) (u ⊗ₜ[R] v) * a i s.2) ⊗ₜ[R] s.1
        = u ⊗ₜ[R] (tr (s.2 * v) • s.1) := by
      intro s
      rw [← TensorProduct.sum_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, htr, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mu_tmul, map_mul]; ring
    simp only [h2]
    rw [← TensorProduct.tmul_sum, dual_basis a i0 h0 tr htr S hd]

theorem proj_fin : Module.Projective R E ∧ Module.Finite R E := by
  let f : E →ₗ[R] (S → R) := LinearMap.pi fun s => tr ∘ₗ LinearMap.mulLeft R s.1.2
  let g : (S → R) →ₗ[R] E := Fintype.linearCombination R (fun s : S => s.1.1)
  have hgf : g ∘ₗ f = LinearMap.id := by
    ext b
    have := dual_basis a i0 h0 tr htr S hd b
    simp only [g, f, LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.pi_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply]
    rw [← Finset.sum_coe_sort S] at this
    exact this
  refine ⟨Module.Projective.of_split f g hgf, Module.Finite.of_surjective g fun b => ⟨f b, ?_⟩⟩
  exact LinearMap.congr_fun hgf b

theorem etale_core : Algebra.Etale R E := by
  obtain ⟨h1, h2⟩ := proj_fin a i0 h0 tr htr S hd
  have : Module.FinitePresentation R E := Module.finitePresentation_of_projective R E
  have : Algebra.FormallyUnramified R E := by
    rw [Algebra.FormallyUnramified.iff_exists_tensorProduct]
    refine ⟨∑ s ∈ S, s.1 ⊗ₜ[R] s.2, fun x => ?_, ?_⟩
    · rw [← recon a i0 h0 tr htr S hd (((1 : E) ⊗ₜ[R] x - x ⊗ₜ[R] (1 : E)) * _)]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => ?_
      rw [map_mul, hd i]
      by_cases hi : i = i0
      · subst hi; simp [mu_tmul, h0]
      · simp [hi]
    · have := hd i0
      rw [h0, if_pos rfl, map_sum] at this
      rw [map_sum, ← this]
      simp [mu_tmul]
  exact Algebra.Etale.of_formallyUnramified_of_flat
end
end NormalisationOpenImmersion
end UniformisedCompactification
end
end
section
open TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace NormalisationOpenImmersion

theorem flat_of_faithfullyFlat_tower {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C] [Module.FaithfullyFlat B C] [Module.Flat A C] :
    Module.Flat A B := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N M _ _ _ _ f hf
  let g : B ⊗[A] N →ₗ[B] B ⊗[A] M := TensorProduct.AlgebraTensorModule.lTensor B B f
  have hg : Function.Injective g := by
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective B C g]
    have h1 : Function.Injective (f.lTensor C) :=
      Module.Flat.lTensor_preserves_injective_linearMap f hf
    let c1 := TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C N
    let c2 := TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M
    have key : ∀ w, c2 (g.lTensor C w) = f.lTensor C (c1 w) := by
      intro w
      induction w with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c w =>
        induction w with
        | zero => simp
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | tmul b n => simp [g, c1, c2]
    intro x y hxy
    apply c1.injective
    apply h1
    rw [← key, ← key, hxy]
  exact hg

theorem etale_desc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (p : A →+* B) (q : B →+* C)
    (hp : p.FinitePresentation) (hq : q.Etale) (hs : Function.Surjective (PrimeSpectrum.comap q))
    (hc : (q.comp p).Etale) : p.Etale := by
  algebraize [p, q, q.comp p]
  have hq' : Algebra.Etale B C := hq
  have hc' : Algebra.Etale A C := hc
  have : Module.Flat B C := RingHom.Smooth.flat (RingHom.etale_iff_formallyUnramified_and_smooth _ |>.1 hq).2
  have : Module.Flat A C := RingHom.Smooth.flat (RingHom.etale_iff_formallyUnramified_and_smooth _ |>.1 hc).2
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_comap_surjective hs
  have : Module.Flat A B := flat_of_faithfullyFlat_tower (C := C)
  have : Algebra.FinitePresentation A B := hp
  have : Algebra.FormallyUnramified A B := by
    constructor
    have : Subsingleton Ω[C⁄A] := inferInstance
    have : Subsingleton (C ⊗[B] Ω[B⁄A]) :=
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B C).subsingleton
    exact Module.FaithfullyFlat.lTensor_reflects_triviality B C _
  exact Algebra.Etale.of_formallyUnramified_of_flat

end NormalisationOpenImmersion
end UniformisedCompactification
end
end
section
open TensorProduct
noncomputable section
namespace UniformisedCompactification

theorem etaleDescentForRings_holds : EtaleDescentForRings := fun _ _ _ _ _ _ p q hp hq hs hc => NormalisationOpenImmersion.etale_desc p q hp hq hs hc

namespace NormalisationOpenImmersion
theorem mem_invariantSubring₃ {Δ E : Type} [Group Δ] [CommRing E] {H : Subgroup Δ} {a : Δ → E →+* E} {x : E} :
    x ∈ invariantSubring₂ H a ↔ ∀ δ ∈ H, a δ x = x := by
  simp [invariantSubring₂, Subring.mem_iInf, RingHom.mem_eqLocus]

theorem sum_mem_invariantSubring {Δ E : Type} [Group Δ] [CommRing E] {H : Subgroup Δ} {a : Δ → E →+* E}
    [Fintype H] (ha : IsAct H a) (b : E) : ∑ h : H, a h b ∈ invariantSubring₂ H a := by
  rw [mem_invariantSubring₃]
  intro δ hδ
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨δ, hδ⟩ : H)) _ _ fun h => ?_
  simp [ha.mul h h.2 δ hδ]
end NormalisationOpenImmersion

theorem rFree_holds : FreeActionEtaleOverInvariants := by
  intro Δ E _ _ _ H a ha hs
  classical
  have fix : ∀ (r : invariantSubring₂ H a) (δ : Δ), δ ∈ H → a δ (r : E) = r := fun r δ h => NormalisationOpenImmersion.mem_invariantSubring₃.1 r.2 δ h
  have : Fintype H := Fintype.ofFinite _
  let ag : H → E →ₐ[invariantSubring₂ H a] E := fun h => { a h with commutes' := fun r => fix r h h.2 }
  have hag : ∀ h x, ag h x = a h x := fun _ _ => rfl
  let tr : E →ₗ[invariantSubring₂ H a] invariantSubring₂ H a :=
    { toFun := fun b => ⟨∑ h : H, a h b, NormalisationOpenImmersion.sum_mem_invariantSubring ha b⟩
      map_add' := fun x y => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun r x => Subtype.ext (by
        simp only [Algebra.smul_def, map_mul, RingHom.id_apply, Subring.coe_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        congr 1
        exact fix r h h.2) }
  have h1 : ag 1 = AlgHom.id _ E := by
    ext x
    simp [hag, ha.one]
  have ex : ∀ h : H, h ≠ 1 → ∃ t : E ⊗[invariantSubring₂ H a] E, NormalisationOpenImmersion.mu (AlgHom.id _ E) t = 1 ∧ NormalisationOpenImmersion.mu (ag h) t = 0 :=
    fun h hh => NormalisationOpenImmersion.exists_sep (ag h) (hs h h.2 (fun e => hh (Subtype.ext e)))
  choose! t ht1 ht2 using ex
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (∏ h ∈ Finset.univ.erase (1 : H), t h)
  have : Algebra.Etale (invariantSubring₂ H a) E := by
    refine NormalisationOpenImmersion.etale_core ag 1 h1 tr (fun b => rfl) S fun i => ?_
    rw [← hS, map_prod]
    split_ifs with hi
    · subst hi
      rw [h1]
      exact Finset.prod_eq_one fun h hh => ht1 h (Finset.ne_of_mem_erase hh)
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) (ht2 i hi)
  exact RingHom.etale_algebraMap.2 this

end UniformisedCompactification
end
end
section
open Polynomial
noncomputable section
namespace UniformisedCompactification
open NormalisationOpenImmersion

theorem rEt_holds : REt := by
  intro Δ A E κ _ _ _ _ _ H a p p' d k hk ha hinj hr hc hs
  classical
  have : Fintype (Δ ⧸ H) := Fintype.ofFinite _
  have h1 := ha.one
  have hm : ∀ δ δ', a (δ * δ') = (a δ').comp (a δ) := fun δ δ' => ha.mul δ trivial δ' trivial
  have hfix : ∀ δ x, a δ (p x) = p x := by
    intro δ x
    have : p x ∈ invariantSubring₂ ⊤ a := hr ▸ ⟨x, rfl⟩
    exact mem_invariantSubring₃.1 this δ trivial
  have hrange : ∀ x, (∀ δ, a δ x = x) → x ∈ Set.range p := by
    intro x hx
    have : x ∈ p.range := hr ▸ mem_invariantSubring₃.2 fun δ _ => hx δ
    exact this
  have hi : ∀ δ, (d.comp (a δ)).comp (p.comp k) = RingHom.id κ := by
    intro δ
    ext r
    have := RingHom.congr_fun hk r
    simpa [hfix] using this
  obtain ⟨θ, hθH, hθ1, hθ0⟩ := exists_theta H a d (p.comp k) h1 hm hi hs
  let θF : invariantSubring₂ H a := ⟨θ, mem_invariantSubring₃.2 hθH⟩
  let t := hat H a θ
  let c0 : Δ ⧸ H := ((1 : Δ) : Δ ⧸ H)
  have hat1 : ∀ f, (∀ η ∈ H, a η f = f) → hat H a f c0 = f := by
    intro f hf
    have := hat_mk hm hf 1
    simpa [h1] using this
  have ht0 : t c0 = θ := hat1 θ hθH
  have hlift : ∀ R : E[X], (∀ δ, R.map (a δ) = R) → ∃ Q : A[X], Q.map p = R := by
    intro R hR
    have : R ∈ lifts p := by
      rw [lifts_iff_coeff_lifts]
      intro n
      refine hrange _ fun δ => ?_
      have := congrArg (fun S => coeff S n) (hR δ)
      simpa [coeff_map] using this
    exact (mem_lifts _).1 this
  obtain ⟨P, hP⟩ := hlift (nodalPolynomial t) fun δ => map_nodalPolynomial (a δ) (MulAction.toPerm δ⁻¹) t (hat_smul hm hθH δ)
  have hPm : P.Monic := monic_of_injective hinj (hP ▸ nodalPolynomial_monic t)
  have hev : ∀ Q : A[X], ((Q.eval₂ p' θF : invariantSubring₂ H a) : E) = (Q.map p).eval θ := by
    intro Q
    have := hom_eval₂ Q p' (invariantSubring₂ H a).subtype θF
    rw [hc] at this
    rw [eval_map]
    exact this
  have hder : P.derivative.map p = derivative (nodalPolynomial t) := by rw [← derivative_map, hP]
  have h0 : P.eval₂ p' θF = 0 := Subtype.ext (by
    rw [hev, hP, ← ht0]
    exact eval_nodalPolynomial t c0)
  have h2 : ∀ y, ∃ Q : A[X], Q.eval₂ p' θF = y * P.derivative.eval₂ p' θF := by
    intro y
    have hy := mem_invariantSubring₃.1 y.2
    obtain ⟨Q, hQ⟩ := hlift (lagrangeNumerator₂ t (hat H a y)) fun δ =>
      map_lagrangeNumerator (a δ) (MulAction.toPerm δ⁻¹) t _ (hat_smul hm hθH δ) (hat_smul hm hy δ)
    refine ⟨Q, Subtype.ext ?_⟩
    rw [Subring.coe_mul, hev, hev, hQ, hder, ← ht0, eval_lagrangeNumerator, eval_deriv, hat1 _ hy]
  have h3 : ∀ Q : A[X], Q.eval₂ p' θF = 0 → P ∣ P.derivative * Q := by
    intro Q hQ
    have hQ' : (Q.map p).eval θ = 0 := by
      rw [← hev, hQ]
      rfl
    have hall : ∀ c, (Q.map p).eval (t c) = 0 := by
      intro c
      induction c using QuotientGroup.induction_on with
      | H σ =>
        have e1 : t (σ : Δ ⧸ H) = a σ⁻¹ θ := hat_mk hm hθH σ
        have e2 : (a σ⁻¹).comp p = p := RingHom.ext (hfix _)
        have e3 := hom_eval₂ Q p (a σ⁻¹) θ
        rw [e2] at e3
        rw [e1, eval_map, ← e3, ← eval_map, hQ', map_zero]
    have h4 := nodalPolynomial_dvd_derivative_mul t hall
    rw [← hP, derivative_map, ← Polynomial.map_mul] at h4
    exact (map_dvd_map p hinj hPm).1 h4
  refine ⟨P.derivative.eval₂ p' θF, ?_, etale_std p' P hPm θF h0 h2 h3⟩
  rw [hev, hder, ← ht0, eval_deriv, nodalErasePolynomial, eval_prod, map_prod]
  have hd1 : d (t c0) = 1 := by
    rw [ht0]
    have := hθ1 1 H.one_mem
    simpa [h1] using this
  have hd0 : ∀ c, c ≠ c0 → d (t c) = 0 := by
    intro c
    induction c using QuotientGroup.induction_on with
    | H σ =>
      intro hne
      have e1 : t (σ : Δ ⧸ H) = a σ⁻¹ θ := hat_mk hm hθH σ
      rw [e1]
      refine hθ0 σ fun h => hne ?_
      exact QuotientGroup.eq.2 (by simpa using h)
  rw [Finset.prod_eq_one]
  · exact one_ne_zero
  · intro c hc'
    simp [hd1, hd0 c (Finset.ne_of_mem_erase hc')]

end UniformisedCompactification
end
end
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace ModularityOverCMFields.QuasiAffineCharts
variable {Z Zb : SmallScheme₂} (j : Z ⟶ Zb) [IsOpenImmersion j]

theorem cptU [CompactSpace Z] [IsLocallyNoetherian Z] (U : Z.Opens) : IsCompact (U : Set Z) :=
  haveI : IsNoetherian Z := {}
  TopologicalSpace.NoetherianSpace.isCompact _

theorem pre_basic {W : Zb.Opens} {U : Z.Opens} (e : U ≤ j ⁻¹ᵁ W) (t : Γ(Zb, W)) :
    Z.basicOpen (j.appLE W U e t) = U ⊓ j ⁻¹ᵁ Zb.basicOpen t := by
  rw [Scheme.preimage_basicOpen]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact Scheme.basicOpen_res _ _ _

theorem dense_chart {W : Zb.Opens} {U : Z.Opens} (hW : IsAffineOpen W) (pre : j ⁻¹ᵁ W = U)
    (hc : IsCompact (U : Set Z)) (inj : Function.Injective (j.appLE W U pre.ge)) {y : Zb} (hy : y ∈ W) :
    y ∈ closure (Set.range j) := by
  rw [mem_closure_iff]
  intro o ho hyo
  by_contra hne
  obtain ⟨f, hf, hyf⟩ := hW.exists_basicOpen_le (V := ⟨o, ho⟩) ⟨y, hyo⟩ hy
  have hb : Z.basicOpen (j.appLE W U pre.ge f) = ⊥ := by
    rw [pre_basic, eq_bot_iff]
    intro z hz
    exact hne ⟨j z, hf hz.2, z, rfl⟩
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hc _).2 hb
  have h0 : f ^ n = 0 := inj (by rw [map_pow, hn, map_zero])
  have h1 : IsNilpotent f := ⟨n, h0⟩
  have h2 : Zb.basicOpen f = ⊥ := Zb.basicOpen_eq_bot_of_isNilpotent W f h1
  rw [h2] at hyf
  exact hyf

theorem loc_bij {W : Zb.Opens} {U : Z.Opens} (hW : IsAffineOpen W) (pre : j ⁻¹ᵁ W = U)
    (hc : IsCompact (U : Set Z)) (hq : IsQuasiSeparated (U : Set Z))
    (bij : Function.Bijective (j.appLE W U pre.ge)) (t : Γ(Zb, W))
    (le : Z.basicOpen (j.appLE W U pre.ge t) ≤ j ⁻¹ᵁ Zb.basicOpen t) :
    Function.Bijective (j.appLE (Zb.basicOpen t) (Z.basicOpen (j.appLE W U pre.ge t)) le) := by
  let e : Γ(Zb, W) ≃+* Γ(Z, U) := RingEquiv.ofBijective (j.appLE W U pre.ge).hom bij
  haveI := hW.isLocalization_basicOpen t
  haveI := isLocalization_basicOpen_of_qcqs hc hq (j.appLE W U pre.ge t)
  let E : Γ(Zb, Zb.basicOpen t) ≃+* Γ(Z, Z.basicOpen (j.appLE W U pre.ge t)) :=
    IsLocalization.ringEquivOfRingEquiv (M := .powers t) (T := .powers (j.appLE W U pre.ge t)) _ _ e
      (Submonoid.map_powers e.toMonoidHom t)
  have h : (j.appLE (Zb.basicOpen t) (Z.basicOpen (j.appLE W U pre.ge t)) le).hom = (E : _ →+* _) := by
    refine IsLocalization.ringHom_ext (.powers t) ?_
    ext x
    have h3 : E (algebraMap _ _ x) = algebraMap _ _ (e x) := IsLocalization.ringEquivOfRingEquiv_eq _ x
    simp only [RingHom.comp_apply, RingHom.coe_coe, h3]
    change (Zb.presheaf.map (homOfLE (Zb.basicOpen_le t)).op ≫ j.appLE _ _ le) x =
      (j.appLE W U pre.ge ≫ Z.presheaf.map (homOfLE (Z.basicOpen_le _)).op) x
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  rw [show (⇑(j.appLE (Zb.basicOpen t) (Z.basicOpen (j.appLE W U pre.ge t)) le)) = E from
    congrArg DFunLike.coe h]
  exact E.bijective

theorem mem_range {W : Zb.Opens} {U : Z.Opens} (hW : IsAffineOpen W) (pre : j ⁻¹ᵁ W = U)
    (hc : IsCompact (U : Set Z)) (hq : IsQuasiSeparated (U : Set Z))
    (bij : Function.Bijective (j.appLE W U pre.ge)) (t : Γ(Zb, W))
    (hB : IsAffineOpen (Z.basicOpen (j.appLE W U pre.ge t))) {y : Zb} (hy : y ∈ Zb.basicOpen t) :
    y ∈ Set.range j := by
  have le : Z.basicOpen (j.appLE W U pre.ge t) ≤ j ⁻¹ᵁ Zb.basicOpen t := by
    rw [pre_basic]; exact inf_le_right
  have hD := hW.basicOpen t
  have h0 := hD.SpecMap_appLE_fromSpec j hB le
  have hi : IsIso (j.appLE (Zb.basicOpen t) (Z.basicOpen (j.appLE W U pre.ge t)) le) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (loc_bij j hW pre hc hq bij t le)
  have hr : y ∈ Set.range hD.fromSpec := by rw [hD.range_fromSpec]; exact hy
  obtain ⟨p, rfl⟩ := hr
  obtain ⟨q, rfl⟩ := (Spec.map (j.appLE (Zb.basicOpen t) (Z.basicOpen (j.appLE W U pre.ge t)) le)).surjective p
  refine ⟨hB.fromSpec q, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← h0, Scheme.Hom.comp_apply]
end ModularityOverCMFields.QuasiAffineCharts
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.QuasiAffineCharts
variable {Z Zb : SmallScheme₂} (j : Z ⟶ Zb) [IsOpenImmersion j] {W : Zb.Opens} {U : Z.Opens}
  (hW : IsAffineOpen W) (pre : j ⁻¹ᵁ W = U)

def chart : Sp Γ(Z, U) ⟶ Zb := Spec.map (j.appLE W U pre.ge) ≫ hW.fromSpec

theorem chart_open (bij : Function.Bijective (j.appLE W U pre.ge)) : IsOpenImmersion (chart j hW pre) := by
  have hi : IsIso (j.appLE W U pre.ge) := (ConcreteCategory.isIso_iff_bijective _).2 bij
  unfold chart
  infer_instance

theorem chart_mem (y : Sp Γ(Z, U)) (t : Γ(Zb, W)) :
    chart j hW pre y ∈ Zb.basicOpen t ↔ j.appLE W U pre.ge t ∉ (y : PrimeSpectrum Γ(Z, U)).asIdeal := by
  have h := hW.fromSpec_preimage_basicOpen t
  have h2 : hW.fromSpec (Spec.map (j.appLE W U pre.ge) y) ∈ Zb.basicOpen t ↔
      Spec.map (j.appLE W U pre.ge) y ∈ PrimeSpectrum.basicOpen t := by
    rw [← h]; rfl
  exact h2

theorem chart_W (y : Sp Γ(Z, U)) : chart j hW pre y ∈ W := by
  have h : chart j hW pre y ∈ Set.range hW.fromSpec := ⟨Spec.map (j.appLE W U pre.ge) y, rfl⟩
  rwa [hW.range_fromSpec] at h

theorem chart_range (hc : IsCompact (U : Set Z)) (hq : IsQuasiSeparated (U : Set Z))
    (bij : Function.Bijective (j.appLE W U pre.ge)) (G : Finset Γ(Z, U))
    (aff : ∀ g ∈ G, IsAffineOpen (Z.basicOpen g)) (sup : ⨆ g ∈ G, Z.basicOpen g = U) (y : Sp Γ(Z, U)) :
    chart j hW pre y ∈ Set.range j ↔ ∃ c ∈ G, c ∉ (y : PrimeSpectrum Γ(Z, U)).asIdeal := by
  constructor
  · rintro ⟨z, hz⟩
    have hzU : z ∈ U := by
      rw [← pre]; change j z ∈ W; rw [hz]; exact chart_W j hW pre y
    rw [← sup] at hzU
    obtain ⟨c, hc'⟩ := Opens.mem_iSup.1 hzU
    obtain ⟨hcG, hzc⟩ := Opens.mem_iSup.1 hc'
    obtain ⟨t, rfl⟩ := bij.2 c
    refine ⟨_, hcG, ?_⟩
    rw [← chart_mem j hW pre y t, ← hz]
    rw [pre_basic] at hzc
    exact hzc.2
  · rintro ⟨c, hcG, hcy⟩
    obtain ⟨t, rfl⟩ := bij.2 c
    exact mem_range j hW pre hc hq bij t (aff _ hcG) ((chart_mem j hW pre y t).2 hcy)

theorem top_fromSpec {κ : Type} [Field κ] :
    (isAffineOpen_top (Sp κ)).fromSpec = Spec.map (Scheme.ΓSpecIso (.of κ)).inv := by
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]

theorem chart_over {κ : Type} [Field κ] {hb : Zb ⟶ Sp κ} {h : Z ⟶ Sp κ} (ov : j ≫ hb = h) :
    chart j hW pre ≫ hb = specMapOfRingHom₂ (UniformisedCompactification.sectionsStructureHom h U) := by
  subst ov
  have h0 := (isAffineOpen_top (Sp κ)).SpecMap_appLE_fromSpec hb hW le_top
  rw [top_fromSpec] at h0
  unfold chart
  rw [Category.assoc, ← h0, ← Spec.map_comp_assoc, ← Spec.map_comp]
  congr 1
  change (Scheme.ΓSpecIso (.of κ)).inv ≫ hb.appLE ⊤ W (show W ≤ hb ⁻¹ᵁ ⊤ from le_top) ≫ j.appLE W U pre.ge =
    (Scheme.ΓSpecIso (.of κ)).inv ≫ (j ≫ hb).appLE ⊤ U (show U ≤ (j ≫ hb) ⁻¹ᵁ ⊤ from le_top)
  rw [Scheme.Hom.appLE_comp_appLE]

theorem exists_chi {κ : Type} [Field κ] (bij : Function.Bijective (j.appLE W U pre.ge)) (x : Sp κ ⟶ Zb)
    (hx : x (IsLocalRing.closedPoint κ) ∈ W) : ∃ χ : Γ(Z, U) →+* κ, specMapOfRingHom₂ χ ≫ chart j hW pre = x := by
  have hr : Set.range x ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (IsLocalRing.closedPoint κ)]
  let x' := IsOpenImmersion.lift hW.fromSpec x hr
  let ψ := Spec.preimage x'
  let e : Γ(Zb, W) ≃+* Γ(Z, U) := RingEquiv.ofBijective (j.appLE W U pre.ge).hom bij
  refine ⟨ψ.hom.comp e.symm.toRingHom, ?_⟩
  unfold chart
  have h1 : specMapOfRingHom₂ (ψ.hom.comp e.symm.toRingHom) ≫ Spec.map (j.appLE W U pre.ge) = x' := by
    rw [← Spec.map_preimage x', ← Spec.map_comp]
    congr 1
    ext t
    change ψ (e.symm (e t)) = ψ t
    rw [RingEquiv.symm_apply_apply]
  rw [← Category.assoc, h1]
  exact IsOpenImmersion.lift_fac _ _ _

include hW in
theorem hypC_of {κ : Type} [Field κ] {hb : Zb ⟶ Sp κ} {h : Z ⟶ Sp κ} (ov : j ≫ hb = h)
    (hc : IsCompact (U : Set Z)) (hq : IsQuasiSeparated (U : Set Z))
    (bij : Function.Bijective (j.appLE W U pre.ge)) (G : Finset Γ(Z, U))
    (aff : ∀ g ∈ G, IsAffineOpen (Z.basicOpen g)) (sup : ⨆ g ∈ G, Z.basicOpen g = U)
    (V : Zb.Opens) (η : Γ(Z, U)) (hη : ∀ u : Γ(Zb, W), j.appLE W U pre.ge u = η → Zb.basicOpen u = V ⊓ W)
    (l : ℕ) (x : Sp κ ⟶ Zb) (hx : x ≫ hb = 𝟙 _) (hxW : x (IsLocalRing.closedPoint κ) ∈ W)
    (hxj : x (IsLocalRing.closedPoint κ) ∉ Set.range j)
    (hH : ∀ χ : Γ(Z, U) →+* κ, χ.comp (UniformisedCompactification.sectionsStructureHom h U) = RingHom.id κ → (∀ g ∈ G, χ g = 0) →
      ∃ e : ℕ, 0 < e ∧ UniformisedCompactification.HypCore l (Ideal.span (G : Set Γ(Z, U))) (η ^ e) χ) :
    EtaleDuality.CorrespondenceFixedPointHypothesis l (Set.range j)ᶜ (V : Set Zb)ᶜ x := by
  obtain ⟨χ, hχ⟩ := exists_chi j hW pre bij x hxW
  have hs : χ.comp (UniformisedCompactification.sectionsStructureHom h U) = RingHom.id κ := by
    have h1 : specMapOfRingHom₂ χ ≫ specMapOfRingHom₂ (UniformisedCompactification.sectionsStructureHom h U) = 𝟙 _ := by
      rw [← chart_over j hW pre ov, ← Category.assoc, hχ, hx]
    rw [← Spec.map_comp] at h1
    have h3 : CommRingCat.ofHom (UniformisedCompactification.sectionsStructureHom h U) ≫ CommRingCat.ofHom χ = 𝟙 _ :=
      Spec.map_injective (h1.trans (Spec.map_id _).symm)
    exact congrArg CommRingCat.Hom.hom h3
  have hpt : chart j hW pre (specMapOfRingHom₂ χ (IsLocalRing.closedPoint κ)) = x (IsLocalRing.closedPoint κ) := by
    rw [← hχ]; rfl
  have hG : ∀ g ∈ G, χ g = 0 := by
    intro g hg
    by_contra hne
    refine hxj ?_
    rw [← hpt, chart_range j hW pre hc hq bij G aff sup]
    refine ⟨g, hg, fun hm => hne ?_⟩
    have h2 : χ g ∈ IsLocalRing.maximalIdeal κ := hm
    simpa using h2
  obtain ⟨e, he, a₁, a₂, B, iB, p₂, b, p₁, z, Γ', iΓ, fΓ, C, q, σ, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ := hH χ hs hG
  have := chart_open j hW pre bij
  refine ⟨Γ(Z, U), inferInstance, chart j hW pre, inferInstance, Ideal.span (G : Set Γ(Z, U)), η ^ e, a₁, a₂,
    B, iB, p₂, b, p₁, z, Γ', iΓ, fΓ, C, q, σ, ?_, ?_, c1, c2, c3, c4, c5, c6, c7, ?_, c9, c10, c11, c12, c13,
    c14, c15, c16, c17, c18⟩
  · ext y
    rw [PrimeSpectrum.zeroLocus_span]
    refine Iff.trans ?_ (PrimeSpectrum.mem_zeroLocus (y : PrimeSpectrum Γ(Z, U)) _).symm
    constructor
    · intro h' c hc'
      by_contra hn
      exact h' ((chart_range j hW pre hc hq bij G aff sup y).2 ⟨c, hc', hn⟩)
    · intro h' hr
      obtain ⟨c, hc', hn⟩ := (chart_range j hW pre hc hq bij G aff sup y).1 hr
      exact hn (h' hc')
  · obtain ⟨u, hu⟩ := bij.2 η
    have hbu := hη u hu
    ext y
    have key : chart j hW pre y ∈ V ↔ η ∉ (y : PrimeSpectrum Γ(Z, U)).asIdeal := by
      rw [← hu, ← chart_mem j hW pre y u, hbu]
      exact ⟨fun h' => ⟨h', chart_W j hW pre y⟩, fun h' => h'.1⟩
    refine Iff.trans ?_ ((PrimeSpectrum.mem_zeroLocus (y : PrimeSpectrum Γ(Z, U)) _).trans
      Set.singleton_subset_iff).symm
    change chart j hW pre y ∉ V ↔ η ^ e ∈ (y : PrimeSpectrum Γ(Z, U)).asIdeal
    rw [key, not_not]
    exact (Ideal.IsPrime.pow_mem_iff_mem (PrimeSpectrum.isPrime (y : PrimeSpectrum Γ(Z, U))) e he).symm
  · rw [c8]; exact hχ
end ModularityOverCMFields.QuasiAffineCharts
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace ModularityOverCMFields
theorem quasiAffineChart_auxStatement_holds : UniformisedCompactification.ATr := by
  intro κ _ _ Z _ h n M _ U r C V
  have hp := C.proj.isProper
  have : LocallyOfFiniteType h := C.ov ▸ (inferInstance : LocallyOfFiniteType (C.j ≫ C.hb))
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h
  have hd : ∀ y : C.Zb, y ∈ closure (C.j '' Set.univ) := fun y => by
    have hy : y ∈ (⨆ i, C.Ub i : C.Zb.Opens) := by rw [C.cov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
    rw [Set.image_univ]
    exact QuasiAffineCharts.dense_chart C.j (C.aff i) (C.pre i) (QuasiAffineCharts.cptU _) (C.bij i).1 hi
  have t0 : EtaleCohomologyTheory.TrLe (C.j ≫ C.hb) (Set.univ : Set Z) n := by
    rw [C.ov]; intro Ω _ _ x hx hp _; exact EtaleCohomologyTheory.ExtensionByZeroVanishing.trdeg_smooth h n Ω x hx hp
  have t1 := EtaleDuality.trCl C.hb C.j isClosed_univ n t0
  intro Ω _ _ x hx hp hr
  exact t1 Ω x hx hp fun _ _ => hd _
theorem chart_property_holds : UniformisedCompactification.AChart := by
  intro κ _ _ X Z _ ω a _ h _ k M s r G hG l C V η hη hH x hx hxj
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h
  have hy : x (IsLocalRing.closedPoint κ) ∈ (⨆ i, C.Ub i : C.Zb.Opens) := by rw [C.cov]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
  exact QuasiAffineCharts.hypC_of C.j (C.aff i) (C.pre i) C.ov (QuasiAffineCharts.cptU _)
    ((isQuasiSeparated_univ (α := Z)).of_subset (Set.subset_univ _)) (C.bij i) (G i) (hG.aff i) (hG.sup i) V (η i)
    (hη i) l x hx hi hxj (hH i)
end ModularityOverCMFields
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open UniformisedCompactification UniformisedCompactification.SectionRestrictionPullback
noncomputable section
namespace DerivedPatching.AmpleCocycleSections
section rat
variable {X Z : SmallScheme₂} {ω : Coc X} {a : Z ⟶ X}
theorem eq_of_cover {ι : Type} {W : Z.Opens} (C : ι → Z.Opens) (hC : ∀ i, C i ≤ W) (hW : W ≤ ⨆ i, C i)
    {x y : Γ(Z, W)} (h : ∀ i, restrictSection₂ (hC i) x = restrictSection₂ (hC i) y) : x = y :=
  Z.sheaf.eq_of_locally_eq' C W (fun i => homOfLE (hC i)) hW x y h
theorem unit_res {U W : Z.Opens} (x : Γ(Z, U)) (h : W ≤ U) (hb : W ≤ Z.basicOpen x) : IsUnit (restrictSection₂ h x) := by
  have h0 : IsUnit (restrictSection₂ (Z.basicOpen_le x) x) := RingedSpace.isUnit_res_basicOpen Z.toRingedSpace x
  rw [← res_res (Z.basicOpen_le x) hb x]
  exact h0.map (Z.presheaf.map (homOfLE hb).op).hom
theorem cancel {s : LocalSectionFamily₂ ω a} (e : ℕ) {W : Z.Opens} (hW : W ≤ ω.nz a s) {x y : Γ(Z, W)}
    (h : ∀ i, restrictSection₂ (inf_le_right : a ⁻¹ᵁ ω.U i ⊓ W ≤ W) x * restrictSection₂ inf_le_left (s i) ^ e =
      restrictSection₂ (inf_le_right : a ⁻¹ᵁ ω.U i ⊓ W ≤ W) y * restrictSection₂ inf_le_left (s i) ^ e) : x = y := by
  refine eq_of_cover (fun i => W ⊓ Z.basicOpen (s i)) (fun _ => inf_le_left) ?_ fun i => ?_
  · rw [← inf_iSup_eq]
    exact le_inf le_rfl hW
  · have hl : W ⊓ Z.basicOpen (s i) ≤ a ⁻¹ᵁ ω.U i ⊓ W :=
      le_inf (inf_le_right.trans (Z.basicOpen_le _)) inf_le_left
    have e1 := congrArg (restrictSection₂ hl) (h i)
    simp only [res_mul, res_pow, res_res] at e1
    have hu : IsUnit (restrictSection₂ (inf_le_right.trans (Z.basicOpen_le _) : W ⊓ Z.basicOpen (s i) ≤ _) (s i)) :=
      unit_res _ _ inf_le_right
    exact (hu.pow e).mul_right_cancel e1
theorem basicOpen_eq_nz_inf_nz_of_isRat {k e : ℕ} {s t : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (ht : ω.Sec a (k * e) t) {r : Γ(Z, ω.nz a s)}
    (hr : IsRat ω a s t e r) : Z.basicOpen r = ω.nz a s ⊓ ω.nz a t := by
  have key : ∀ i, Z.basicOpen (s i) ⊓ Z.basicOpen r = Z.basicOpen (s i) ⊓ ω.nz a t := fun i => by
    have hl : Z.basicOpen (s i) ≤ a ⁻¹ᵁ ω.U i ⊓ ω.nz a s := (inf_nz hs i).ge
    have e1 := congrArg (restrictSection₂ hl) (hr i)
    simp only [res_mul, res_pow, res_res] at e1
    have hu : IsUnit (restrictSection₂ (Z.basicOpen_le (s i)) (s i)) := unit_res _ _ le_rfl
    have e2 := congrArg Z.basicOpen e1
    rw [mul_comm, basicOpen_unit_pow_mul hu, basicOpen_restrictSection, basicOpen_restrictSection] at e2
    rw [← e2, ← inf_nz ht i, ← inf_assoc, inf_eq_left.2 (Z.basicOpen_le (s i))]
  calc Z.basicOpen r = ω.nz a s ⊓ Z.basicOpen r := (inf_eq_right.2 (Z.basicOpen_le r)).symm
    _ = ω.nz a s ⊓ ω.nz a t := by
      generalize Z.basicOpen r = A at key
      rw [show ω.nz a s = ⨆ i, Z.basicOpen (s i) from rfl, iSup_inf_eq, iSup_inf_eq]
      exact iSup_congr key
theorem rat_all {k e : ℕ} {s t : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (ht : ω.Sec a (k * e) t) :
    (∃! r, IsRat ω a s t e r) ∧ ∀ r, IsRat ω a s t e r → Z.basicOpen r = ω.nz a s ⊓ ω.nz a t :=
  ⟨existsUnique_of_exists_of_unique (exists_rat hs e t ht) (fun r r' h h' =>
    cancel e le_rfl fun i => by rw [← h i, ← h' i]), fun _ hr => basicOpen_eq_nz_inf_nz_of_isRat hs ht hr⟩
theorem rat_div {e : ℕ} {s s' t : LocalSectionFamily₂ ω a} {x : Γ(Z, ω.nz a s)} {y : Γ(Z, ω.nz a s')} {q : Γ(Z, ω.nz a s)}
    (hx : IsRat ω a s t e x) (hy : IsRat ω a s' t e y) (hq : IsRat ω a s s' 1 q) {W : Z.Opens}
    (h : W ≤ ω.nz a s ⊓ ω.nz a s') :
    restrictSection₂ (h.trans inf_le_left) x = restrictSection₂ (h.trans inf_le_left) q ^ e * restrictSection₂ (h.trans inf_le_right) y := by
  refine cancel (s := s) e (h.trans inf_le_left) fun i => ?_
  have l1 : a ⁻¹ᵁ ω.U i ⊓ W ≤ a ⁻¹ᵁ ω.U i ⊓ ω.nz a s := inf_le_inf_left _ (h.trans inf_le_left)
  have l2 : a ⁻¹ᵁ ω.U i ⊓ W ≤ a ⁻¹ᵁ ω.U i ⊓ ω.nz a s' := inf_le_inf_left _ (h.trans inf_le_right)
  have e1 := congrArg (restrictSection₂ l1) (hx i)
  have e2 := congrArg (restrictSection₂ l2) (hy i)
  have e3 := congrArg (restrictSection₂ l1) (hq i)
  simp only [res_mul, res_pow, res_res] at e1 e2 e3 ⊢
  rw [← e1, e2, e3, mul_pow, pow_one]
  ring
theorem sec_pow {m : ℕ} {t : LocalSectionFamily₂ ω a} (k : ℕ) (ht : ω.Sec a m t) : ω.Sec a (k * m) (fun c => t c ^ k) := by
  intro i j
  have := congrArg (· ^ k) (ht i j)
  simp only [mul_pow, ← pow_mul, map_pow] at this ⊢
  rw [this, mul_comm m k]
theorem nz_pow {k : ℕ} (hk : 0 < k) (t : LocalSectionFamily₂ ω a) : ω.nz a (fun c => t c ^ k) = ω.nz a t := by
  simp only [Coc.nz, Scheme.basicOpen_pow _ _ hk]
theorem compact_nz [IsAffineHom a] (s : LocalSectionFamily₂ ω a) : IsCompact (ω.nz a s : Set Z) := by
  rw [Coc.nz, Opens.coe_iSup]
  exact isCompact_iUnion fun i => (((ω.aff i).preimage a).basicOpen (s i)).isCompact
end rat
section dat
variable {Z Zb : SmallScheme₂}
structure Dat (j : Z ⟶ Zb) (M : ℕ) where
  U : Fin M → Z.Opens
  Ub : Fin M → Zb.Opens
  r : ∀ i, Fin M → Γ(Z, U i)
  ρ : ∀ i, Fin M → Γ(Zb, Ub i)
  pre : ∀ i, j ⁻¹ᵁ Ub i = U i
  aff : ∀ i, IsAffineOpen (Ub i)
  cov : ⨆ i, Ub i = ⊤
  cpt : ∀ i, IsCompact (U i : Set Z)
  inj : ∀ i, Function.Injective (j.appLE (Ub i) (U i) (pre i).ge)
  ext : ∀ i l, j.appLE (Ub i) (U i) (pre i).ge (ρ i l) = r i l
  bo : ∀ i l, Zb.basicOpen (ρ i l) = Ub i ⊓ Ub l
  mul : ∀ i p l (W : Z.Opens) (h : W ≤ U i ⊓ U p), restrictSection₂ (h.trans inf_le_left) (r i l) =
    restrictSection₂ (h.trans inf_le_left) (r i p) * restrictSection₂ (h.trans inf_le_right) (r p l)
variable {j : Z ⟶ Zb} {M : ℕ} (D : Dat j M)
abbrev Dat.ex (i : Fin M) (x : Γ(Zb, D.Ub i)) : Γ(Z, D.U i) := j.appLE (D.Ub i) (D.U i) (D.pre i).ge x
theorem Dat.ex_ρ (i l : Fin M) : D.ex i (D.ρ i l) = D.r i l := D.ext i l
theorem Dat.le_pre {i : Fin M} {W : Zb.Opens} (h : W ≤ D.Ub i) : j ⁻¹ᵁ W ≤ D.U i :=
  (j.preimage_mono h).trans (D.pre i).le
theorem Dat.app_res {i : Fin M} (x : Γ(Zb, D.Ub i)) {W : Zb.Opens} (h : W ≤ D.Ub i) (h' : j ⁻¹ᵁ W ≤ D.U i) :
    j.app W (restrictSection₂ h x) = restrictSection₂ h' (D.ex i x) := by
  rw [app_eq_appLE_apply, appLE_restrictSection, restrictSection_appLE]
theorem Dat.preimage_basicOpen_eq_basicOpen (i : Fin M) (x : Γ(Zb, D.Ub i)) : j ⁻¹ᵁ Zb.basicOpen x = Z.basicOpen (D.ex i x) := by
  have e : D.ex i x = restrictSection₂ (D.pre i).ge (j.app (D.Ub i) x) := by rw [app_eq_appLE_apply, restrictSection_appLE]
  rw [e, basicOpen_restrictSection, Scheme.preimage_basicOpen]
  exact (inf_eq_right.2 ((Z.basicOpen_le _).trans (D.pre i).le)).symm
theorem Dat.res_inj (i : Fin M) (f : Γ(Zb, D.Ub i)) {x : Γ(Zb, Zb.basicOpen f)} (hx : j.app _ x = 0) : x = 0 := by
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen Zb _ (D.aff i) f x
  have hle : Zb.basicOpen f ≤ D.Ub i := Zb.basicOpen_le f
  have hy' : restrictSection₂ hle y = restrictSection₂ hle f ^ n * x := hy
  have h0 : j.app _ (restrictSection₂ hle y) = 0 := by rw [hy', map_mul, hx, mul_zero]
  have h0' : ∀ {V : Z.Opens} (_ : V = j ⁻¹ᵁ Zb.basicOpen f) (h : V ≤ D.U i), restrictSection₂ h (D.ex i y) = 0 := by
    rintro _ rfl h
    rw [← D.app_res y hle h]
    exact h0
  obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Z (D.cpt i) (D.ex i y) (D.ex i f)
    (h0' (D.preimage_basicOpen_eq_basicOpen i f).symm _)
  have h1 : f ^ N * y = 0 := D.inj i (by rw [map_mul, map_pow, map_zero]; exact hN)
  have h2 := congrArg (restrictSection₂ hle) h1
  have hz : restrictSection₂ hle (0 : Γ(Zb, D.Ub i)) = 0 := map_zero _
  rw [res_mul, res_pow, hy', hz] at h2
  have hu : IsUnit (restrictSection₂ hle f) := unit_res _ _ le_rfl
  exact (hu.pow n).mul_right_eq_zero.1 ((hu.pow N).mul_right_eq_zero.1 h2)
theorem Dat.eq_of_app (i : Fin M) (f : Γ(Zb, D.Ub i)) {W : Zb.Opens} (hW : W = Zb.basicOpen f) {x y : Γ(Zb, W)}
    (h : j.app W x = j.app W y) : x = y := by
  subst hW
  rw [← sub_eq_zero]
  exact D.res_inj i f (by rw [map_sub, h, sub_self])
theorem Dat.unit (i l : Fin M) : IsUnit (restrictSection₂ (inf_le_left : D.Ub i ⊓ D.Ub l ≤ _) (D.ρ i l)) :=
  unit_res _ _ (D.bo i l).ge
def Dat.transitionCocycle : Coc Zb where
  I := Fin M
  U := D.Ub
  aff := D.aff
  cov := D.cov
  c i l := (D.unit i l).unit
  coc i p l := by
    simp only [IsUnit.unit_spec]
    change restrictSection₂ _ (restrictSection₂ _ (D.ρ i p)) * restrictSection₂ _ (restrictSection₂ _ (D.ρ p l)) = restrictSection₂ _ (restrictSection₂ _ (D.ρ i l))
    simp only [res_res]
    have hW : (D.Ub i ⊓ D.Ub p) ⊓ D.Ub l = Zb.basicOpen (D.ρ i p * D.ρ i l) := by
      rw [Scheme.basicOpen_mul, D.bo, D.bo]
      exact le_antisymm (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
        (le_inf (inf_le_left) (inf_le_right.trans inf_le_right))
    apply D.eq_of_app i _ hW
    have l1 : (D.Ub i ⊓ D.Ub p) ⊓ D.Ub l ≤ D.Ub i := inf_le_left.trans inf_le_left
    have l2 : (D.Ub i ⊓ D.Ub p) ⊓ D.Ub l ≤ D.Ub p := inf_le_left.trans inf_le_right
    have hm := D.mul i p l (j ⁻¹ᵁ ((D.Ub i ⊓ D.Ub p) ⊓ D.Ub l)) (le_inf (D.le_pre l1) (D.le_pre l2))
    rw [map_mul, D.app_res _ l1 (D.le_pre l1), D.app_res _ l2 (D.le_pre l2), D.app_res _ l1 (D.le_pre l1),
      D.ex_ρ, D.ex_ρ, D.ex_ρ]
    exact hm.symm
theorem Dat.sec {m : ℕ} (u : ∀ i, Γ(Zb, D.Ub i))
    (H : ∀ i l (W : Z.Opens) (h : W ≤ D.U i ⊓ D.U l), restrictSection₂ (h.trans inf_le_left) (D.ex i (u i)) =
      restrictSection₂ (h.trans inf_le_left) (D.r i l) ^ m * restrictSection₂ (h.trans inf_le_right) (D.ex l (u l))) :
    D.transitionCocycle.Sec (𝟙 Zb) m u := by
  intro (i : Fin M) (l : Fin M)
  have e : (𝟙 Zb : Zb ⟶ Zb).app _ ((D.transitionCocycle.c i l : Γ(Zb, D.transitionCocycle.U i ⊓ D.transitionCocycle.U l))) =
      restrictSection₂ (inf_le_left : D.Ub i ⊓ D.Ub l ≤ _) (D.ρ i l) := by
    simp only [Scheme.Hom.id_app]
    rfl
  rw [e]
  change restrictSection₂ (inf_le_left : D.Ub i ⊓ D.Ub l ≤ _) (u i) =
    restrictSection₂ (inf_le_left : D.Ub i ⊓ D.Ub l ≤ _) (D.ρ i l) ^ m * restrictSection₂ (inf_le_right : D.Ub i ⊓ D.Ub l ≤ _) (u l)
  apply D.eq_of_app i (D.ρ i l) (D.bo i l).symm
  have l1 : D.Ub i ⊓ D.Ub l ≤ D.Ub i := inf_le_left
  have l2 : D.Ub i ⊓ D.Ub l ≤ D.Ub l := inf_le_right
  rw [map_mul, map_pow, D.app_res _ l1 (D.le_pre l1), D.app_res _ l1 (D.le_pre l1),
    D.app_res _ l2 (D.le_pre l2), D.ex_ρ]
  exact H i l _ (le_inf (D.le_pre l1) (D.le_pre l2))
theorem Dat.nz_eq {m : ℕ} {u : ∀ i, Γ(Zb, D.Ub i)} (hu : D.transitionCocycle.Sec (𝟙 Zb) m u) (i : Fin M) :
    Zb.basicOpen (u i) = D.transitionCocycle.nz (𝟙 Zb) u ⊓ D.Ub i :=
  ((inf_comm _ _).trans (inf_nz hu i)).symm
theorem Dat.nz_ρ (l : Fin M) : D.transitionCocycle.nz (𝟙 Zb) (fun i => D.ρ i l) = D.Ub l := by
  change ⨆ i, Zb.basicOpen (D.ρ i l) = D.Ub l
  simp only [D.bo]
  rw [← iSup_inf_eq, D.cov, top_inf_eq]
theorem Dat.sec_ρ (l : Fin M) : D.transitionCocycle.Sec (𝟙 Zb) 1 (fun i => D.ρ i l) :=
  D.sec _ fun i p W h => by
    simp only [D.ex_ρ, pow_one]
    exact D.mul i p l W h
theorem Dat.ample : D.transitionCocycle.Ample (𝟙 Zb) :=
  ⟨1, M, fun l i => D.ρ i l, one_pos, D.sec_ρ, fun l => by rw [D.nz_ρ]; exact D.aff l, by
    simp only [D.nz_ρ]; exact D.cov⟩
end dat
end DerivedPatching.AmpleCocycleSections
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open UniformisedCompactification UniformisedCompactification.SectionRestrictionPullback DerivedPatching.AmpleCocycleSections
noncomputable section
namespace DerivedPatching
theorem assemblyRationality_holds : UniformisedCompactification.SectionRatiosExistUnique := fun _ _ _ _ _ _ _ _ hs ht => rat_all hs ht
theorem assemblyAffine_holds : UniformisedCompactification.NonvanishingLocusIsAffine := by
  intro κ _ _ X Z _ ω a _ h _ k M s r G hG C m t hm ht
  have hkt : ω.Sec a (k * m) (fun c => t c ^ k) := sec_pow k ht
  choose η hη using fun i => (rat_all (hG.sec i) hkt).1.exists
  have hbo : ∀ i, Z.basicOpen (η i) = ω.nz a (s i) ⊓ ω.nz a t := fun i => by
    rw [(rat_all (hG.sec i) hkt).2 _ (hη i), nz_pow hG.pos]
  choose ρ hρ using fun i l => (C.bij i).2 (r i l)
  choose u hu using fun i => (C.bij i).2 (η i)
  let D : Dat C.j M :=
    { U := fun i => ω.nz a (s i), Ub := C.Ub, r := r, ρ := ρ, pre := C.pre, aff := C.aff, cov := C.cov
      cpt := fun i => compact_nz (s i), inj := fun i => (C.bij i).1, ext := hρ
      bo := fun i l => C.inter i l _ (hρ i l)
      mul := fun i p l W hW => by
        simpa only [pow_one] using rat_div (hG.rat i l) (hG.rat p l) (hG.rat i p) hW }
  have hsu : D.transitionCocycle.Sec (𝟙 _) m u := D.sec u fun i l W hW => by
    change restrictSection₂ _ (C.j.appLE _ _ _ (u i)) = _ * restrictSection₂ _ (C.j.appLE _ _ _ (u l))
    rw [hu, hu]
    exact rat_div (hη i) (hη l) (hG.rat i l) hW
  refine ⟨D.transitionCocycle.nz (𝟙 _) u, η, ?_, ?_, hη, ?_⟩
  · haveI := EtaleCohomologyTheory.IsProj.isProper' C.proj
    exact UnitaryShimuraModels.ampleSpread_holds.2 κ _ _ C.hb (𝟙 _) D.transitionCocycle m u inferInstance D.ample hm hsu
  · change C.j ⁻¹ᵁ (⨆ i, C.Zb.basicOpen (u i)) = _
    rw [Scheme.Hom.preimage_iSup]
    have e : ∀ i, C.j ⁻¹ᵁ C.Zb.basicOpen (u i) = ω.nz a (s i) ⊓ ω.nz a t := fun i => by
      rw [D.preimage_basicOpen_eq_basicOpen i (u i), ← hbo i]
      exact congrArg Z.basicOpen (hu i)
    simp only [e]
    rw [← iSup_inf_eq, hG.cov, top_inf_eq]
  · intro i v hv
    obtain rfl := (C.bij i).1 (hv.trans (hu i).symm)
    exact D.nz_eq hsu i
end DerivedPatching
end
end
section
namespace UniformisedCompactification
theorem assemble_of (hY : InvariantSectionsSchemeProperties) : Assemble :=
  DerivedPatching.assemble_of_projectiveNormalisation (normalisation_projectiveSpace DerivedPatching.assemblyRationality_holds) DerivedPatching.assemblyAffine_holds ModularityOverCMFields.quasiAffineChart_auxStatement_holds ModularityOverCMFields.chart_property_holds
    (assemblyCore_of_spreadingOut galoisDataBaseChange_holds galois_cover_sections_invariants_finite DerivedPatching.hartogsDepthOfQuasiAffineRing_holds DerivedPatching.ring_depth_holds ModularityOverCMFields.invariantNeighbourhoodExists_holds ModularityOverCMFields.galoisCover_auxStatement_holds (ringHypothesis_of_etale rEt_holds) hY)
theorem spread_of (hG : FibreConditionIsGeneric) : Spread := DerivedPatching.spread_of_descends_of_chevalley descendsToFgSubring_holds spreading_to_fibre_holds hG ModularityOverCMFields.generic_fibre_chevalley
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem gIsoAll : SectionsCommuteWithGenericBaseChange := generic_iso_of_flatBaseChange_depth_hartogs flatBaseChangeSections_holds generic_le_holds (gAff_of_chevalleyPointsOverGenericPoints ModularityOverCMFields.generic_fibre_chevalley) ModularityOverCMFields.generic_fibre_regularity DerivedPatching.ring_depth_holds DerivedPatching.hartogsDepthOfQuasiAffineRing_holds DerivedPatching.hartogsExtension_holds
  (generic_iso_affine_of_chevalley ModularityOverCMFields.generic_fibre_chevalley)
theorem spreadAll : Spread := spread_of (fibreConditionIsGeneric_of flatBaseChangeSections_holds generic_le_holds (gAff_of_chevalleyPointsOverGenericPoints ModularityOverCMFields.generic_fibre_chevalley) gIsoAll ModularityOverCMFields.generic_fibre_integrality
  (DerivedPatching.ring_points_of_chevalley ModularityOverCMFields.generic_fibre_chevalley) galois_cover_sections_invariants_finite galoisDataBaseChange_holds)
theorem assembleAll : Assemble := assemble_of (schemeHypothesis_of_galois_free_etale galois_cover_sections_invariants_finite rFree_holds etaleDescentForRings_holds)
theorem mainAbs_core (h : CoreC) : MainAbs := mainAbs_of h spreadAll assembleAll
theorem weakLefschetz_holds₂ : WeakLefschetz₂ := DerivedPatching.weakLefschetz_holds
theorem cmpAll : Cmp := quasiProjective_open_immersion_finite_holds
end UniformisedCompactification
end
