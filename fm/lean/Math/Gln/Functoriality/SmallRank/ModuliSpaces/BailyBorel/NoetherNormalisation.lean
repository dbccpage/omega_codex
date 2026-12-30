import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartPointsAgree
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GaloisCovers
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification

theorem tNoeth : TNoeth := by
  intro A _ _ _ _ g hg
  obtain ⟨s, f0, hi, hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  obtain ⟨δ, h0, hd, he⟩ := GenericEtaleMonic.gen_etale _ A f0.toRingHom hf hi g hg
  cases s with
  | zero =>
    left
    have hc : δ = C (coeff 0 δ) := eq_C_of_isEmpty δ
    have hc0 : coeff 0 δ ≠ 0 := fun h => h0 (by rw [hc, h, C_0])
    have hu : IsUnit (f0.toRingHom δ) := by
      rw [hc]
      exact ((isUnit_iff_ne_zero.2 hc0).map (C : ℂ →+* MvPolynomial (Fin 0) ℂ)).map f0.toRingHom
    exact isUnit_of_dvd_unit hd hu
  | succ e =>
    right
    obtain ⟨S, η, hm, hdv⟩ := GenericEtaleMonic.exists_monic δ h0
    have hP : (f0.comp S.toAlgHom).toRingHom.Finite := by
      have h1 : (S.toAlgHom.toRingHom).Finite := RingHom.Finite.of_surjective _ S.surjective
      exact RingHom.Finite.comp hf h1
    obtain ⟨D, hD⟩ := GenericEtaleMonic.fibre_bound _ A (f0.comp S.toAlgHom) hP
    refine ⟨e, D, f0.comp S.toAlgHom, η, hi.comp S.injective, hP, hm, hd.trans (map_dvd f0.toRingHom hdv), ?_, hD⟩
    exact GenericEtaleMonic.away_comp f0.toRingHom S.toAlgHom.toRingHom S.bijective η (he _ hdv)
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ProjectiveChartRings
abbrev chartD (R : Type) [CommRing R] (M : ℕ) (i : Fin (M + 1)) : (UnitaryShimuraModels.PP R M).Opens :=
  Proj.basicOpen _ (X i : MvPolynomial (Fin (M + 1)) R)
abbrev chartRing (R : Type) [CommRing R] (M : ℕ) (i : Fin (M + 1)) : Type :=
  HomogeneousLocalization.Away (homogeneousSubmodule (Fin (M + 1)) R) (X i : MvPolynomial (Fin (M + 1)) R)
abbrev projChartInclusion (R : Type) [CommRing R] (M : ℕ) (i : Fin (M + 1)) : Sp (chartRing R M i) ⟶ UnitaryShimuraModels.PP R M :=
  Proj.awayι _ (X i : MvPolynomial (Fin (M + 1)) R) (ProjSpace.X_mem_one R M i) one_pos
def chartSec (R : Type) [CommRing R] (M : ℕ) (i : Fin (M + 1)) : chartRing R M i →+* Γ(UnitaryShimuraModels.PP R M, chartD R M i) :=
  (Proj.awayToSection _ (X i : MvPolynomial (Fin (M + 1)) R)).hom
variable {R : Type} [CommRing R] {M : ℕ}
theorem restrictSection_sectionsStructureHom {Z : SmallScheme₂} (h : Z ⟶ Sp R) {U V : Z.Opens} (e : V ≤ U) (c : R) :
    restrictSection₂ e (sectionsStructureHom h U c) = sectionsStructureHom h V c := by
  have H : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ U le_top) ≫ Z.presheaf.map (homOfLE e).op =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ V le_top := by
    rw [Category.assoc]; congr 1; exact Scheme.Hom.appLE_map _ _ _
  exact congrArg (fun φ => φ.hom c) H
theorem exPsi {Z : SmallScheme₂} (h : Z ⟶ Sp R) (V : Fin (M + 1) → Z.Opens) (r : ∀ i, Fin (M + 1) → Γ(Z, V i))
    (h1 : ∀ i, r i i = 1) : ∃ ψ : ∀ i, chartRing R M i →+* Γ(Z, V i),
      ∀ i, (∀ l, ψ i (ProjSpace.ratio R M i l) = r i l) ∧ (ψ i).comp (algebraMap R _) = sectionsStructureHom h (V i) := by
  have : ∀ i, ∃ ψ : chartRing R M i →+* Γ(Z, V i),
      (∀ l, ψ (ProjSpace.ratio R M i l) = r i l) ∧ ψ.comp (algebraMap R _) = sectionsStructureHom h (V i) := by
    intro i
    let := (sectionsStructureHom h (V i)).toAlgebra
    obtain ⟨φ, hφ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R M i (B := Γ(Z, V i)) (r i) (h1 i)
    exact ⟨φ.toRingHom, hφ, φ.comp_algebraMap⟩
  choose ψ hψ using this
  exact ⟨ψ, hψ⟩
def chartMap (i : Fin (M + 1)) {Z : SmallScheme₂} {V : Z.Opens} (ψ : chartRing R M i →+* Γ(Z, V)) : (V : SmallScheme₂) ⟶ UnitaryShimuraModels.PP R M :=
  V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ projChartInclusion R M i
theorem homOfLE_comp_chartMap (i : Fin (M + 1)) {Z : SmallScheme₂} {V W : Z.Opens} (e : W ≤ V) (ψ : chartRing R M i →+* Γ(Z, V)) :
    Z.homOfLE e ≫ chartMap i ψ = chartMap i ((Z.presheaf.map (homOfLE e).op).hom.comp ψ) := by
  simp only [chartMap]
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, ← Spec.map_comp_assoc]
  rfl
theorem isUnit_restrictSection {Z : SmallScheme₂} {U W : Z.Opens} (f : Γ(Z, U)) (e : W ≤ U) (hW : W ≤ Z.basicOpen f) :
    IsUnit (restrictSection₂ e f) := by
  have h1 := Z.toRingedSpace.isUnit_res_basicOpen f
  have h2 : restrictSection₂ e f = restrictSection₂ hW (restrictSection₂ (Z.basicOpen_le f) f) := by
    simp only [restrictSection₂]; rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
  rw [h2]; exact h1.map _
theorem compat {Z : SmallScheme₂} (h : Z ⟶ Sp R) (V : Fin (M + 1) → Z.Opens) (r : ∀ i, Fin (M + 1) → Γ(Z, V i))
    (h1 : ∀ i, r i i = 1) (hb : ∀ i j, Z.basicOpen (r i j) = V i ⊓ V j)
    (hc : ∀ i j l, restrictSection₂ (inf_le_left : V i ⊓ V j ≤ V i) (r i l) =
      restrictSection₂ inf_le_left (r i j) * restrictSection₂ inf_le_right (r j l))
    (ψ : ∀ i, chartRing R M i →+* Γ(Z, V i)) (hψ : ∀ i, (∀ l, ψ i (ProjSpace.ratio R M i l) = r i l) ∧
      (ψ i).comp (algebraMap R _) = sectionsStructureHom h (V i)) (x y : Fin (M + 1)) :
    Z.homOfLE (inf_le_left : V x ⊓ V y ≤ V x) ≫ chartMap x (ψ x) = Z.homOfLE inf_le_right ≫ chartMap y (ψ y) := by
  rw [homOfLE_comp_chartMap, homOfLE_comp_chartMap]
  let := (sectionsStructureHom h (V x ⊓ V y)).toAlgebra
  let φx : chartRing R M x →ₐ[R] Γ(Z, V x ⊓ V y) :=
    { (Z.presheaf.map (homOfLE (inf_le_left : V x ⊓ V y ≤ V x)).op).hom.comp (ψ x) with
      commutes' := fun c => by
        change restrictSection₂ _ (((ψ x).comp (algebraMap R _)) c) = sectionsStructureHom h _ c
        rw [(hψ x).2, restrictSection_sectionsStructureHom] }
  let φy : chartRing R M y →ₐ[R] Γ(Z, V x ⊓ V y) :=
    { (Z.presheaf.map (homOfLE (inf_le_right : V x ⊓ V y ≤ V y)).op).hom.comp (ψ y) with
      commutes' := fun c => by
        change restrictSection₂ _ (((ψ y).comp (algebraMap R _)) c) = sectionsStructureHom h _ c
        rw [(hψ y).2, restrictSection_sectionsStructureHom] }
  have key := ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq R M Γ(Z, V x ⊓ V y)
    (fun l => restrictSection₂ (inf_le_left : V x ⊓ V y ≤ V x) (r x l)) x y
    (by simp only [h1, restrictSection₂, map_one]; exact isUnit_one)
    (isUnit_restrictSection (r x y) inf_le_left (by rw [hb])) φx φy
    (fun l => by
      simp only [h1, restrictSection₂, map_one, mul_one]
      change restrictSection₂ _ (ψ x _) = _
      rw [(hψ x).1])
    (fun l => by
      change restrictSection₂ _ (ψ y _) * restrictSection₂ _ (r x y) = restrictSection₂ _ (r x l)
      rw [(hψ y).1, hc x y l, mul_comm])
  simp only [chartMap]
  congr 1
theorem toSpecGamma_comp_sectionsStructureHom {Z : SmallScheme₂} (h : Z ⟶ Sp R) (U : Z.Opens) :
    U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (sectionsStructureHom h U)) = U.ι ≫ h := by
  have e1 : CommRingCat.ofHom (sectionsStructureHom h U) = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appTop ≫
      Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := rfl
  rw [e1, Spec.map_comp, Spec.map_comp, ← Category.assoc, ← Category.assoc,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top]
  simp only [Category.assoc]
  rw [← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
theorem opens_eq_of_cover {Z : SmallScheme₂} {ι : Type} (V : ι → Z.Opens) (hV : ⨆ i, V i = ⊤) (A B : Z.Opens)
    (H : ∀ x, V x ⊓ A = V x ⊓ B) : A = B := by
  rw [← top_inf_eq A, ← top_inf_eq B, ← hV, iSup_inf_eq, iSup_inf_eq]
  exact iSup_congr H
theorem top_le_projChartInclusion_preimage (i : Fin (M + 1)) : ⊤ ≤ projChartInclusion R M i ⁻¹ᵁ chartD R M i := by
  intro p _
  have h2 : projChartInclusion R M i p ∈ (projChartInclusion R M i).opensRange := Set.mem_range_self p
  rwa [Proj.opensRange_awayι] at h2
theorem chartSec_bijective (i : Fin (M + 1)) : Function.Bijective (chartSec R M i) :=
  (Proj.basicOpenIsoAway _ (X i : MvPolynomial (Fin (M + 1)) R) (ProjSpace.X_mem_one R M i)
    one_pos).commRingCatIsoToRingEquiv.bijective
theorem projChartInclusion_preimage_chartD (x i : Fin (M + 1)) :
    projChartInclusion R M x ⁻¹ᵁ chartD R M i = PrimeSpectrum.basicOpen (ProjSpace.ratio R M x i) := by
  rw [Proj.awayι_preimage_basicOpen _ (ProjSpace.X_mem_one R M x) one_pos (ProjSpace.X_mem_one R M i) one_pos]
  congr 1
  simp only [ProjSpace.ratio, HomogeneousLocalization.Away.isLocalizationElem, pow_one]
theorem chartMap_preimage_chartD (x i : Fin (M + 1)) {Z : SmallScheme₂} {V : Z.Opens} (ψ : chartRing R M x →+* Γ(Z, V)) :
    chartMap x ψ ⁻¹ᵁ chartD R M i = V.ι ⁻¹ᵁ Z.basicOpen (ψ (ProjSpace.ratio R M x i)) := by
  simp only [chartMap, Scheme.Hom.comp_preimage]
  rw [projChartInclusion_preimage_chartD, SpecMap_preimage_basicOpen, Scheme.Opens.toSpecΓ_preimage_basicOpen]
  rfl
theorem projChartInclusion_appLE_chartSec (i : Fin (M + 1)) (a : chartRing R M i) :
    (projChartInclusion R M i).appLE (chartD R M i) ⊤ (top_le_projChartInclusion_preimage i) (chartSec R M i a) =
      (Scheme.ΓSpecIso (CommRingCat.of (chartRing R M i))).inv a := by
  have h0 := Proj.basicOpenToSpec_app_top (homogeneousSubmodule (Fin (M + 1)) R) (X i : MvPolynomial (Fin (M + 1)) R)
  have e1 : Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) R) (X i : MvPolynomial (Fin (M + 1)) R) ≫
      projChartInclusion R M i = (chartD R M i).ι :=
    (Proj.basicOpenIsoSpec _ (X i : MvPolynomial (Fin (M + 1)) R) (ProjSpace.X_mem_one R M i) one_pos).hom_inv_id_assoc _
  have e2 : (chartD R M i).ι.appLE (chartD R M i) ⊤ (by intro p _; exact p.2) = (chartD R M i).topIso.inv := by
    simp [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
    exact ((UnitaryShimuraModels.PP R M).presheaf.map_comp _ _).symm
  have e3 := Scheme.Hom.appLE_comp_appLE (Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) R)
    (X i : MvPolynomial (Fin (M + 1)) R)) (projChartInclusion R M i) (chartD R M i) ⊤ ⊤ (top_le_projChartInclusion_preimage i) le_top
  have e4 : (Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) R) (X i : MvPolynomial (Fin (M + 1)) R)).appLE
      ⊤ ⊤ le_top = (Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) R)
        (X i : MvPolynomial (Fin (M + 1)) R)).app ⊤ := Scheme.Hom.appLE_eq_app _
  simp only [e1, e2, e4, h0] at e3
  have e6 : (projChartInclusion R M i).appLE (chartD R M i) ⊤ (top_le_projChartInclusion_preimage i) ≫ (Scheme.ΓSpecIso (CommRingCat.of (chartRing R M i))).hom ≫
      Proj.awayToSection (homogeneousSubmodule (Fin (M + 1)) R) (X i : MvPolynomial (Fin (M + 1)) R) = 𝟙 _ := by
    rw [← cancel_mono (chartD R M i).topIso.inv]
    simp only [Category.assoc, Category.id_comp]
    exact e3
  have e7 := ConcreteCategory.congr_hom e6 (chartSec R M i a)
  simp only [CommRingCat.comp_apply, CommRingCat.id_apply] at e7
  have e8 : (Scheme.ΓSpecIso _).hom ((projChartInclusion R M i).appLE (chartD R M i) ⊤ (top_le_projChartInclusion_preimage i) (chartSec R M i a)) = a :=
    (chartSec_bijective i).1 e7
  have e9 : ∀ y, y = (Scheme.ΓSpecIso (CommRingCat.of (chartRing R M i))).inv ((Scheme.ΓSpecIso _).hom y) :=
    fun y => by simp
  exact (e9 _).trans (congrArg _ e8)
theorem ι_appLE_top {Z : SmallScheme₂} (U : Z.Opens) : U.ι.appLE U ⊤ (by intro p _; exact p.2) = U.topIso.inv := by
  simp [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
  exact (Z.presheaf.map_comp _ _).symm
theorem chartMap_appLE_chartSec (x : Fin (M + 1)) {Z : SmallScheme₂} {V : Z.Opens} (ψ : chartRing R M x →+* Γ(Z, V)) (g : (V : SmallScheme₂) ⟶ UnitaryShimuraModels.PP R M)
    (hg : g = chartMap x ψ) (e : ⊤ ≤ g ⁻¹ᵁ chartD R M x) (a : chartRing R M x) :
    g.appLE (chartD R M x) ⊤ e (chartSec R M x a) = V.topIso.inv (ψ a) := by
  subst hg
  have H := Scheme.Hom.appLE_comp_appLE (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)) (projChartInclusion R M x) (chartD R M x) ⊤ ⊤
    (top_le_projChartInclusion_preimage x) le_top
  have h2 : (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ projChartInclusion R M x = chartMap x ψ := Category.assoc _ _ _
  have key := ConcreteCategory.congr_hom H (chartSec R M x a)
  simp only [h2, CommRingCat.comp_apply, projChartInclusion_appLE_chartSec] at key
  rw [← key]
  have e4 : (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)).appLE ⊤ ⊤ le_top =
      (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)).appTop := Scheme.Hom.appLE_eq_app _
  have H3 : (Scheme.ΓSpecIso (CommRingCat.of (chartRing R M x))).inv ≫
      (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)).appLE ⊤ ⊤ le_top = CommRingCat.ofHom ψ ≫ V.topIso.inv := by
    rw [e4, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop,
      Iso.inv_hom_id_assoc]
  have H4 := ConcreteCategory.congr_hom H3 a
  exact H4
end ProjectiveChartRings
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjectiveChartRings
variable {R : Type} [CommRing R] {M : ℕ}
theorem toProjSpace {Z : SmallScheme₂} (h : Z ⟶ Sp R) (V : Fin (M + 1) → Z.Opens) (hV : ⨆ i, V i = ⊤)
    (r : ∀ i, Fin (M + 1) → Γ(Z, V i)) (h1 : ∀ i, r i i = 1) (hb : ∀ i j, Z.basicOpen (r i j) = V i ⊓ V j)
    (hc : ∀ i j l, restrictSection₂ (inf_le_left : V i ⊓ V j ≤ V i) (r i l) =
      restrictSection₂ inf_le_left (r i j) * restrictSection₂ inf_le_right (r j l)) :
    ∃ F : Z ⟶ UnitaryShimuraModels.PP R M, F ≫ ProjSpace.π R M = h ∧ (∀ i, F ⁻¹ᵁ chartD R M i = V i) ∧
      ∀ i j (e : V i ≤ F ⁻¹ᵁ chartD R M i),
        F.appLE (chartD R M i) (V i) e (chartSec R M i (ProjSpace.ratio R M i j)) = r i j := by
  obtain ⟨ψ, hψ⟩ := exPsi h V r h1
  let 𝒰 := Z.openCoverOfIsOpenCover V hV
  have hf : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ chartMap x (ψ x) =
      pullback.snd (𝒰.f x) (𝒰.f y) ≫ chartMap y (ψ y) := by
    intro x y
    have P := isPullback_opens_inf (V x) (V y)
    change pullback.fst (V x).ι (V y).ι ≫ _ = pullback.snd (V x).ι (V y).ι ≫ _
    rw [← cancel_epi P.isoPullback.hom, P.isoPullback_hom_fst_assoc, P.isoPullback_hom_snd_assoc]
    exact compat h V r h1 hb hc ψ hψ x y
  let F := 𝒰.glueMorphisms (fun x => chartMap x (ψ x)) hf
  have hF : ∀ x, (V x).ι ≫ F = chartMap x (ψ x) := fun x => 𝒰.ι_glueMorphisms _ hf x
  have hpre : ∀ i, F ⁻¹ᵁ chartD R M i = V i := by
    intro i
    refine opens_eq_of_cover V hV _ _ fun x => ?_
    have e1 : (V x).ι ⁻¹ᵁ (F ⁻¹ᵁ chartD R M i) = (V x).ι ⁻¹ᵁ (V x ⊓ V i) := by
      rw [← Scheme.Hom.comp_preimage, hF, chartMap_preimage_chartD, (hψ x).1, hb]
    have e2 := congrArg (fun W => (V x).ι ''ᵁ W) e1
    simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at e2
    rw [e2, ← inf_assoc, inf_idem]
  refine ⟨F, ?_, hpre, fun i j e => ?_⟩
  · refine 𝒰.hom_ext _ _ fun (x : Fin (M + 1)) => ?_
    change (V x).ι ≫ F ≫ _ = (V x).ι ≫ h
    rw [← Category.assoc, hF]
    simp only [chartMap, Category.assoc, ProjSpace.awayι_comp_π]
    rw [← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap R (chartRing R M x)) ≫ CommRingCat.ofHom (ψ x) =
        CommRingCat.ofHom (sectionsStructureHom h (V x)) := by
      rw [← (hψ x).2]; rfl
    rw [this, toSpecGamma_comp_sectionsStructureHom]
  · have H := Scheme.Hom.appLE_comp_appLE (V i).ι F (chartD R M i) (V i) ⊤ e (by intro p _; exact p.2)
    rw [ι_appLE_top] at H
    have H2 := ConcreteCategory.congr_hom H (chartSec R M i (ProjSpace.ratio R M i j))
    rw [chartMap_appLE_chartSec i (ψ i) _ (hF i), (hψ i).1] at H2
    simp only [CommRingCat.comp_apply] at H2
    exact (ConcreteCategory.bijective_of_isIso (V i).topIso.inv).1 H2
end UniformisedCompactification
end
end
section
open Filter Topology
noncomputable section
namespace UniformisedCompactification
namespace LocalHolomorphicSections

theorem simple_root (F : ℂ × ℂ → ℂ) (u : ℂ × ℂ) (hF : ContDiffAt ℂ 1 F u) (h0 : F u = 0)
    (hd : fderiv ℂ F u (0, 1) ≠ 0) :
    ∃ z : ℂ → ℂ, z u.1 = u.2 ∧ (∀ᶠ v in 𝓝 u.1, F (v, z v) = 0) ∧ (∀ᶠ v in 𝓝 u.1, DifferentiableAt ℂ z v) ∧
      ∀ᶠ w in 𝓝 u, F w = 0 → z w.1 = w.2 := by
  have hinv : (fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have pn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  refine ⟨hF.implicitFunction pn hinv, hF.implicitFunction_apply_self pn hinv, ?_, ?_, ?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunction pn hinv] with v hv
    rw [hv, h0]
  · have := (hF.contDiffAt_implicitFunction pn hinv).eventually (by simp)
    filter_upwards [this] with v hv
    exact hv.differentiableAt (by simp)
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction pn hinv] with w hw hw0
    exact hw.1 (by rw [hw0, h0])

section poly
variable {L : Type} [CommRing L] (b : ℂ → L →+* ℂ) {Ω : Set ℂ}

theorem ev_contDiffAt (hΩ : IsOpen Ω) (hb : ∀ l, DifferentiableOn ℂ (fun v => b v l) Ω) (Q : Polynomial L)
    (u : ℂ × ℂ) (hu : u.1 ∈ Ω) : ContDiffAt ℂ 1 (fun w : ℂ × ℂ => (Q.map (b w.1)).eval w.2) u := by
  have h : (fun w : ℂ × ℂ => (Q.map (b w.1)).eval w.2) =
      fun w => ∑ i ∈ Finset.range (Q.natDegree + 1), b w.1 (Q.coeff i) * w.2 ^ i := by
    funext w
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine ContDiffAt.sum fun i _ => ContDiffAt.mul ?_ (contDiffAt_snd.pow i)
  have h1 : ContDiffAt ℂ 1 (fun v => b v (Q.coeff i)) u.1 :=
    ((hb _).contDiffOn hΩ).contDiffAt (hΩ.mem_nhds hu)
  exact ContDiffAt.comp u h1 contDiffAt_fst

theorem ev_deriv (hΩ : IsOpen Ω) (hb : ∀ l, DifferentiableOn ℂ (fun v => b v l) Ω) (Q : Polynomial L)
    (u : ℂ × ℂ) (hu : u.1 ∈ Ω) :
    fderiv ℂ (fun w : ℂ × ℂ => (Q.map (b w.1)).eval w.2) u (0, 1) = (Q.map (b u.1)).derivative.eval u.2 := by
  have h1 := ((ev_contDiffAt b hΩ hb Q u hu).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun z : ℂ => (u.1, z)) ((0 : ℂ), (1 : ℂ)) u.2 :=
    (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
  have h3 := HasFDerivAt.comp_hasDerivAt (x := u.2) (f := fun z : ℂ => (u.1, z)) h1 h2
  exact h3.unique ((Q.map (b u.1)).hasDerivAt u.2)

theorem root_move (hΩ : IsOpen Ω) (hb : ∀ l, DifferentiableOn ℂ (fun v => b v l) Ω) (Q : Polynomial L)
    {v₀ z₀ : ℂ} (hv : v₀ ∈ Ω) (h0 : (Q.map (b v₀)).eval z₀ = 0) (hd : (Q.map (b v₀)).derivative.eval z₀ ≠ 0) :
    ∃ z : ℂ → ℂ, z v₀ = z₀ ∧ (∀ᶠ v in 𝓝 v₀, (Q.map (b v)).eval (z v) = 0) ∧
      (∀ᶠ v in 𝓝 v₀, DifferentiableAt ℂ z v) ∧
      ∀ᶠ w : ℂ × ℂ in 𝓝 (v₀, z₀), (Q.map (b w.1)).eval w.2 = 0 → z w.1 = w.2 :=
  simple_root (fun w : ℂ × ℂ => (Q.map (b w.1)).eval w.2) (v₀, z₀) (ev_contDiffAt b hΩ hb Q _ hv) h0
    (by rw [ev_deriv b hΩ hb Q _ hv]; exact hd)

theorem ev_diff (hΩ : IsOpen Ω) (hb : ∀ l, DifferentiableOn ℂ (fun v => b v l) Ω) (Q : Polynomial L)
    {z : ℂ → ℂ} {v : ℂ} (hv : v ∈ Ω) (hz : DifferentiableAt ℂ z v) :
    DifferentiableAt ℂ (fun v => (Q.map (b v)).eval (z v)) v := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ × ℂ => (Q.map (b w.1)).eval w.2) (v, z v) :=
    (ev_contDiffAt b hΩ hb Q (v, z v) hv).differentiableAt (by simp)
  exact DifferentiableAt.comp (f := fun v => (v, z v)) v h1 (differentiableAt_id.prodMk hz)

end poly
end LocalHolomorphicSections
end UniformisedCompactification
end
end
section
open Filter Topology Algebra
noncomputable section
namespace UniformisedCompactification
namespace LocalHolomorphicSections
section
variable {L S : Type} [CommRing L] [CommRing S] [Algebra L S] (Pr : StandardEtalePresentation L S)

theorem hom_aeval (φ : S →+* ℂ) (x : S) (p : Polynomial L) :
    φ (Polynomial.aeval x p) = (p.map (φ.comp (algebraMap L S))).eval (φ x) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]

theorem over_ext (β : L →+* ℂ) (φ₁ φ₂ : S →+* ℂ) (h₁ : φ₁.comp (algebraMap L S) = β)
    (h₂ : φ₂.comp (algebraMap L S) = β) (h : φ₁ Pr.x = φ₂ Pr.x) : φ₁ = φ₂ := by
  let _ : Algebra L ℂ := β.toAlgebra
  let a₁ : S →ₐ[L] ℂ := { φ₁ with commutes' := fun r => DFunLike.congr_fun h₁ r }
  let a₂ : S →ₐ[L] ℂ := { φ₂ with commutes' := fun r => DFunLike.congr_fun h₂ r }
  have : a₁ = a₂ := Pr.hom_ext h
  ext s
  exact DFunLike.congr_fun this s

theorem over_exists (β : L →+* ℂ) (z : ℂ) (hf : (Pr.f.map β).eval z = 0) (hg : (Pr.g.map β).eval z ≠ 0) :
    ∃ φ : S →+* ℂ, φ.comp (algebraMap L S) = β ∧ φ Pr.x = z := by
  let _ : Algebra L ℂ := β.toAlgebra
  have hm : Pr.P.HasMap z := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hf
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact isUnit_iff_ne_zero.mpr hg
  let a : S →ₐ[L] ℂ := (Pr.P.lift z hm).comp Pr.equivRing.toAlgHom
  refine ⟨a.toRingHom, ?_, ?_⟩
  · ext r
    exact a.commutes r
  · change Pr.P.lift z hm (Pr.equivRing Pr.x) = z
    rw [Pr.equivRing_x, StandardEtalePair.lift_X]

theorem over_root (φ : S →+* ℂ) :
    (Pr.f.map (φ.comp (algebraMap L S))).eval (φ Pr.x) = 0 ∧
      (Pr.g.map (φ.comp (algebraMap L S))).eval (φ Pr.x) ≠ 0 := by
  rw [← hom_aeval, ← hom_aeval, Pr.hasMap.1, map_zero]
  exact ⟨rfl, (Pr.hasMap.2.map φ).ne_zero⟩

theorem deriv_ne (β : L →+* ℂ) (z : ℂ) (hf : (Pr.f.map β).eval z = 0) (hg : (Pr.g.map β).eval z ≠ 0) :
    (Pr.f.map β).derivative.eval z ≠ 0 := by
  obtain ⟨p₁, p₂, n, e⟩ := Pr.cond
  have := congrArg (fun p => (p.map β).eval z) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, hf, zero_mul, add_zero] at this
  intro h0
  rw [← Polynomial.derivative_map, h0, zero_mul] at this
  exact pow_ne_zero n hg this.symm

theorem chart (b : ℂ → L →+* ℂ) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : ∀ l, DifferentiableOn ℂ (fun v => b v l) Ω)
    {v₀ : ℂ} (hv : v₀ ∈ Ω) (φ₀ : S →+* ℂ) (h₀ : φ₀.comp (algebraMap L S) = b v₀) :
    ∃ (U : Set ℂ) (s : ℂ → S →+* ℂ), IsOpen U ∧ v₀ ∈ U ∧ U ⊆ Ω ∧ s v₀ = φ₀ ∧
      (∀ v ∈ U, (s v).comp (algebraMap L S) = b v) ∧
      (∀ a : S, DifferentiableOn ℂ (fun v => s v a) U) ∧
      ∀ᶠ w : ℂ × ℂ in 𝓝 (v₀, φ₀ Pr.x), ∀ φ : S →+* ℂ, φ.comp (algebraMap L S) = b w.1 → φ Pr.x = w.2 →
        w.1 ∈ U → φ = s w.1 := by
  classical
  obtain ⟨hf0, hg0⟩ := over_root Pr φ₀
  rw [h₀] at hf0 hg0
  obtain ⟨z, hz0, hzf, hzd, hzu⟩ := root_move b hΩ hb Pr.f hv hf0 (deriv_ne Pr _ _ hf0 hg0)
  have hzc : ContinuousAt z v₀ := hzd.self_of_nhds.continuousAt
  have hgc : ContinuousAt (fun v => (Pr.g.map (b v)).eval (z v)) v₀ :=
    (ev_diff b hΩ hb Pr.g hv hzd.self_of_nhds).continuousAt
  have hg1 : ∀ᶠ v in 𝓝 v₀, (Pr.g.map (b v)).eval (z v) ≠ 0 :=
    hgc.eventually_ne (by rw [hz0]; exact hg0)
  set G : Set ℂ := {v | v ∈ Ω ∧ (Pr.f.map (b v)).eval (z v) = 0 ∧ DifferentiableAt ℂ z v ∧
    (Pr.g.map (b v)).eval (z v) ≠ 0} with hG
  have hGn : G ∈ 𝓝 v₀ := by
    filter_upwards [hΩ.mem_nhds hv, hzf, hzd, hg1] with v a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  have hex : ∀ v ∈ G, ∃ φ : S →+* ℂ, φ.comp (algebraMap L S) = b v ∧ φ Pr.x = z v :=
    fun v hv' => over_exists Pr _ _ hv'.2.1 hv'.2.2.2
  let s : ℂ → S →+* ℂ := fun v => if h : v ∈ G then (hex v h).choose else φ₀
  have hs : ∀ v ∈ G, (s v).comp (algebraMap L S) = b v ∧ s v Pr.x = z v := fun v hv' => by
    simp only [s, dif_pos hv']
    exact (hex v hv').choose_spec
  have hv₀G : v₀ ∈ G := mem_of_mem_nhds hGn
  refine ⟨interior G, s, isOpen_interior, mem_interior_iff_mem_nhds.mpr hGn,
    interior_subset.trans fun v h => h.1, ?_, fun v h => (hs v (interior_subset h)).1, ?_, ?_⟩
  · apply over_ext Pr (b v₀) _ _ (hs _ hv₀G).1 h₀
    rw [(hs _ hv₀G).2, hz0]
  · intro a v hvU
    have hvG := interior_subset hvU
    obtain ⟨p, n, e⟩ := Pr.exists_mul_aeval_x_g_pow_eq_aeval_x a
    have hfm : ∀ w ∈ G, s w a = (p.map (b w)).eval (z w) / ((Pr.g.map (b w)).eval (z w)) ^ n := fun w hw => by
      have h1 := congrArg (s w) e
      rw [map_mul, map_pow, hom_aeval, hom_aeval, (hs w hw).1, (hs w hw).2] at h1
      rw [eq_div_iff (pow_ne_zero n hw.2.2.2), h1]
    have hd : DifferentiableAt ℂ (fun w => (p.map (b w)).eval (z w) / ((Pr.g.map (b w)).eval (z w)) ^ n) v :=
      (ev_diff b hΩ hb p hvG.1 hvG.2.2.1).div ((ev_diff b hΩ hb Pr.g hvG.1 hvG.2.2.1).pow n)
        (pow_ne_zero n hvG.2.2.2)
    have hev : (fun w => s w a) =ᶠ[𝓝 v] _ :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hvU) hfm
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  · filter_upwards [hzu] with w hw φ h1 h2 hU
    have hr := (over_root Pr φ).1
    rw [h1, h2] at hr
    apply over_ext Pr (b w.1) _ _ h1 (hs _ (interior_subset hU)).1
    rw [(hs _ (interior_subset hU)).2, h2]
    exact (hw hr).symm
end
end LocalHolomorphicSections
end UniformisedCompactification
end
end
section
open Filter Topology Algebra
noncomputable section
namespace UniformisedCompactification
namespace LocalHolomorphicSections
section
variable {L T : Type} [CommRing L] [CommRing T] [Algebra ℂ L] [Algebra ℂ T] [Algebra L T] [IsScalarTower ℂ L T]

def Over (β : L →ₐ[ℂ] ℂ) (y : T →ₐ[ℂ] ℂ) : Prop := ∀ l, y (algebraMap L T l) = β l

theorem root_over (β : L →ₐ[ℂ] ℂ) (y : T →ₐ[ℂ] ℂ) (h : Over β y) (p : Polynomial L) (t : T)
    (hp : Polynomial.aeval t p = 0) : (p.map (β : L →+* ℂ)).eval (y t) = 0 := by
  have h1 := congrArg (y : T →+* ℂ) hp
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h1
  rw [Polynomial.eval_map]
  have h2 : (y : T →+* ℂ).comp (algebraMap L T) = (β : L →+* ℂ) := RingHom.ext h
  rw [← h2]; exact h1

theorem over_span {k : ℕ} (g : Fin k → T) (hg : Submodule.span L (Set.range g) = ⊤) (β : L →ₐ[ℂ] ℂ)
    (y y' : T →ₐ[ℂ] ℂ) (h : Over β y) (h' : Over β y') (he : ∀ j, y (g j) = y' (g j)) : y = y' := by
  ext t
  have hb : t ∈ Submodule.span L (Set.range g) := by rw [hg]; trivial
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact he j
  | zero => simp
  | add a c _ _ ha hc => rw [map_add, map_add, ha, hc]
  | smul a c _ hc => rw [Algebra.smul_def, map_mul, map_mul, hc, h, h']

theorem fib_finite [Module.Finite L T] (β : L →ₐ[ℂ] ℂ) : {y : T →ₐ[ℂ] ℂ | Over β y}.Finite := by
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := L) (M := T)
  have hint : ∀ j, ∃ p : Polynomial L, p.Monic ∧ Polynomial.aeval (g j) p = 0 := fun j =>
    (Algebra.IsIntegral.isIntegral (R := L) (g j))
  choose p hpm hp using hint
  have hfin : (Set.pi Set.univ fun j => {z : ℂ | ((p j).map (β : L →+* ℂ)).IsRoot z}).Finite :=
    Set.Finite.pi' (fun j => Polynomial.finite_setOf_isRoot ((hpm j).map _).ne_zero) |>.subset (fun f hf j => hf j trivial)
  refine Set.Finite.of_finite_image (f := fun y (j : Fin k) => y (g j)) (hfin.subset ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩ j -
    exact root_over β y hy _ _ (hp j)
  · intro y hy y' hy' he
    exact over_span g hg β y y' hy hy' fun j => congrFun he j

theorem root_bound {ι : Type} (β : ι → L →+* ℂ) (hM : ∀ l, ∃ M : ℝ, ∀ n, ‖β n l‖ ≤ M) (p : Polynomial L) (hp : p.Monic) :
    ∃ C : ℝ, ∀ n (z : ℂ), (p.map (β n)).eval z = 0 → ‖z‖ ≤ C := by
  choose M hM using fun k => hM (p.coeff k)
  refine ⟨∑ k ∈ Finset.range p.natDegree, |M k| + 1, fun n z hz => ?_⟩
  have hm : (p.map (β n)).Monic := hp.map _
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero hz
  have h1' : ‖z‖ < (Polynomial.cauchyBound (p.map (β n)) : ℝ) := by exact_mod_cast h1
  refine h1'.le.trans ?_
  rw [Polynomial.cauchyBound, hm.leadingCoeff]
  simp only [nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one]
  gcongr
  have h0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range p.natDegree, |M k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  lift (∑ k ∈ Finset.range p.natDegree, |M k|) to NNReal using h0 with S hS
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro k hk
  rw [hp.natDegree_map] at hk
  rw [← NNReal.coe_le_coe, hS, coe_nnnorm, Polynomial.coeff_map]
  exact (hM k n).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _) hk))

theorem fib_subseq [Module.Finite L T] (β : ℕ → L →ₐ[ℂ] ℂ) (β₀ : L →ₐ[ℂ] ℂ)
    (hβ : ∀ l, Tendsto (fun n => β n l) atTop (𝓝 (β₀ l))) (y : ℕ → T →ₐ[ℂ] ℂ) (hy : ∀ n, Over (β n) (y n)) :
    ∃ (χ : T →ₐ[ℂ] ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ t, Tendsto (fun n => y (φ n) t) atTop (𝓝 (χ t))) ∧ Over β₀ χ := by
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := L) (M := T)
  have hM : ∀ l, ∃ M : ℝ, ∀ n, ‖(β n : L →+* ℂ) l‖ ≤ M := fun l => by
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ (hβ l)).exists_norm_le
    exact ⟨M, fun n => hM _ ⟨n, rfl⟩⟩
  have hb : ∀ j, ∃ C : ℝ, ∀ n, ‖y n (g j)‖ ≤ C := fun j => by
    obtain ⟨p, hpm, hp⟩ : ∃ p : Polynomial L, p.Monic ∧ Polynomial.aeval (g j) p = 0 :=
      Algebra.IsIntegral.isIntegral (R := L) (g j)
    obtain ⟨C, hC⟩ := root_bound (fun n => (β n : L →+* ℂ)) hM p hpm
    exact ⟨C, fun n => hC n _ (root_over _ _ (hy n) p _ hp)⟩
  choose C hC using hb
  have hK : IsCompact (Set.pi Set.univ fun j => Metric.closedBall (0 : ℂ) (C j)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨w, -, φ, hφ, hw⟩ := hK.tendsto_subseq (x := fun n j => y n (g j))
    (fun n j _ => by simpa using hC j n)
  have hgc : ∀ j, g j ∈ PolynomialRootBounds.convergenceSubalgebra (fun n => y (φ n)) := fun j => ⟨w j, tendsto_pi_nhds.1 hw j⟩
  have hA : ∀ l, algebraMap L T l ∈ PolynomialRootBounds.convergenceSubalgebra (fun n => y (φ n)) := fun l =>
    ⟨β₀ l, by
      have := (hβ l).comp hφ.tendsto_atTop
      refine this.congr fun n => ?_
      exact (hy (φ n) l).symm⟩
  have hall : ∀ t, t ∈ PolynomialRootBounds.convergenceSubalgebra (fun n => y (φ n)) := by
    intro t
    have ht : t ∈ Submodule.span L (Set.range g) := by rw [hg]; trivial
    induction ht using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hgc j
    | zero => exact zero_mem _
    | add a c _ _ ha hc => exact add_mem ha hc
    | smul a c _ hc => rw [Algebra.smul_def]; exact mul_mem (hA a) hc
  obtain ⟨χ, hχ⟩ := PolynomialRootBounds.exists_lim (fun n => y (φ n)) hall
  refine ⟨χ, φ, hφ, hχ, fun l => ?_⟩
  refine tendsto_nhds_unique (hχ _) ?_
  have := (hβ l).comp hφ.tendsto_atTop
  exact this.congr fun n => (hy (φ n) l).symm
end
end LocalHolomorphicSections
end UniformisedCompactification
end
end
section
open Filter Topology Algebra
noncomputable section
namespace UniformisedCompactification
namespace LocalHolomorphicSections
section
variable {L T : Type} [CommRing L] [CommRing T] [Algebra ℂ L] [Algebra ℂ T] [Algebra L T] [IsScalarTower ℂ L T]

theorem chartT [Algebra.Etale L T] (b : ℂ → L →ₐ[ℂ] ℂ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hb : ∀ l, DifferentiableOn ℂ (fun v => b v l) Ω) {v₀ : ℂ} (hv : v₀ ∈ Ω) (χ₀ : T →ₐ[ℂ] ℂ) (h₀ : Over (b v₀) χ₀) :
    ∃ (U : Set ℂ) (σ : ℂ → T →ₐ[ℂ] ℂ), IsOpen U ∧ v₀ ∈ U ∧ U ⊆ Ω ∧ σ v₀ = χ₀ ∧ (∀ v ∈ U, Over (b v) (σ v)) ∧
      (∀ t, DifferentiableOn ℂ (fun v => σ v t) U) ∧
      ∀ (vs : ℕ → ℂ) (ys : ℕ → T →ₐ[ℂ] ℂ), Tendsto vs atTop (𝓝 v₀) → (∀ n, Over (b (vs n)) (ys n)) →
        (∀ t, Tendsto (fun n => ys n t) atTop (𝓝 (χ₀ t))) → ∀ᶠ n in atTop, ys n = σ (vs n) := by
  classical
  let Q : Ideal T := RingHom.ker (χ₀ : T →+* ℂ)
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have he : Algebra.IsEtaleAt L Q := by
    have : Algebra.FormallyEtale T (Localization.AtPrime Q) := Algebra.FormallyEtale.of_isLocalization Q.primeCompl
    exact Algebra.FormallyEtale.comp L T (Localization.AtPrime Q)
  obtain ⟨f, hf, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := L) Q
  obtain ⟨⟨Pr⟩⟩ := hst
  have hfu : χ₀ f ≠ 0 := fun h => hf h
  let S := Localization.Away f
  have hlift : ∀ y : T →ₐ[ℂ] ℂ, y f ≠ 0 → ∃ ψ : S →+* ℂ, ∀ t, ψ (algebraMap T S t) = y t := fun y hy =>
    ⟨IsLocalization.Away.lift (S := S) f (g := (y : T →+* ℂ)) (isUnit_iff_ne_zero.mpr hy),
      fun t => IsLocalization.Away.lift_eq f _ t⟩
  have hover : ∀ (β : L →ₐ[ℂ] ℂ) (y : T →ₐ[ℂ] ℂ) (ψ : S →+* ℂ), Over β y → (∀ t, ψ (algebraMap T S t) = y t) →
      ψ.comp (algebraMap L S) = (β : L →+* ℂ) := fun β y ψ h1 h2 => by
    ext l
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply L T S, h2, h1]
    rfl
  obtain ⟨φ₀, hφ₀⟩ := hlift χ₀ hfu
  obtain ⟨U, s, hUo, hvU, hUΩ, hs0, hso, hsd, hsu⟩ :=
    chart Pr (fun v => (b v : L →+* ℂ)) hΩ hb hv φ₀ (hover _ _ _ h₀ hφ₀)
  have hcomm : ∀ v ∈ U, ∀ r : ℂ, s v (algebraMap T S (algebraMap ℂ T r)) = r := fun v hvU r => by
    rw [IsScalarTower.algebraMap_apply ℂ L T, ← IsScalarTower.algebraMap_apply L T S]
    have h1 := DFunLike.congr_fun (hso v hvU) (algebraMap ℂ L r)
    rw [RingHom.comp_apply] at h1
    rw [h1]
    exact (b v).commutes r
  let mk : ∀ v, v ∈ U → (T →ₐ[ℂ] ℂ) := fun v h =>
    { (s v).comp (algebraMap T S) with commutes' := hcomm v h }
  let σ : ℂ → T →ₐ[ℂ] ℂ := fun v => if h : v ∈ U then mk v h else χ₀
  have hσ : ∀ v ∈ U, ∀ t, σ v t = s v (algebraMap T S t) := fun v h t => by
    simp only [σ, dif_pos h]; rfl
  refine ⟨U, σ, hUo, hvU, hUΩ, ?_, ?_, ?_, ?_⟩
  · ext t
    rw [hσ _ hvU, hs0, hφ₀]
  · intro v h l
    rw [hσ v h, ← IsScalarTower.algebraMap_apply L T S]
    exact DFunLike.congr_fun (hso v h) l
  · intro t
    exact (hsd (algebraMap T S t)).congr fun v h => hσ v h t
  · intro vs ys hvs hys hlim
    obtain ⟨k, a, hka⟩ := IsLocalization.Away.surj (S := S) f Pr.x
    have hne : ∀ᶠ n in atTop, ys n f ≠ 0 := (hlim f).eventually_ne hfu
    have hx : ∀ ψ : S →+* ℂ, ∀ y : T →ₐ[ℂ] ℂ, (∀ t, ψ (algebraMap T S t) = y t) → y f ≠ 0 →
        ψ Pr.x = y a / y f ^ k := fun ψ y h1 h2 => by
      have := congrArg ψ hka
      rw [map_mul, map_pow, h1, h1] at this
      rw [eq_div_iff (pow_ne_zero k h2), this]
    have hw : Tendsto (fun n => (vs n, ys n a / ys n f ^ k)) atTop (𝓝 (v₀, φ₀ Pr.x)) := by
      rw [hx φ₀ χ₀ hφ₀ hfu]
      exact hvs.prodMk_nhds ((hlim a).div ((hlim f).pow k) (pow_ne_zero k hfu))
    filter_upwards [hne, hvs (hUo.mem_nhds hvU), hw.eventually hsu] with n h1 h2 h3
    obtain ⟨ψ, hψ⟩ := hlift (ys n) h1
    have h4 := h3 ψ (hover _ _ _ (hys n) hψ) (hx ψ _ hψ h1) h2
    ext t
    rw [hσ _ h2, ← hψ, h4]

theorem loc_sections [Module.Finite L T] [Algebra.Etale L T] (b : ℂ → L →ₐ[ℂ] ℂ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hb : ∀ l, DifferentiableOn ℂ (fun v => b v l) Ω) {v₀ : ℂ} (hv : v₀ ∈ Ω) :
    {y : T →ₐ[ℂ] ℂ | Over (b v₀) y}.Finite ∧ ∃ U : Set ℂ, IsOpen U ∧ v₀ ∈ U ∧
      ∃ σ : (T →ₐ[ℂ] ℂ) → ℂ → (T →ₐ[ℂ] ℂ), (∀ x, Over (b v₀) x → (∀ t, DifferentiableOn ℂ (fun v => σ x v t) U) ∧
        σ x v₀ = x ∧ ∀ v ∈ U, Over (b v) (σ x v)) ∧
        ∀ v ∈ U, ∀ y, Over (b v) y → ∃ x, Over (b v₀) x ∧ y = σ x v := by
  classical
  have hfin : {y : T →ₐ[ℂ] ℂ | Over (b v₀) y}.Finite := fib_finite (b v₀)
  refine ⟨hfin, ?_⟩
  have hch : ∀ x : T →ₐ[ℂ] ℂ, ∃ (U : Set ℂ) (σ : ℂ → T →ₐ[ℂ] ℂ), Over (b v₀) x → IsOpen U ∧ v₀ ∈ U ∧ U ⊆ Ω ∧
      σ v₀ = x ∧ (∀ v ∈ U, Over (b v) (σ v)) ∧ (∀ t, DifferentiableOn ℂ (fun v => σ v t) U) ∧
      ∀ (vs : ℕ → ℂ) (ys : ℕ → T →ₐ[ℂ] ℂ), Tendsto vs atTop (𝓝 v₀) → (∀ n, Over (b (vs n)) (ys n)) →
        (∀ t, Tendsto (fun n => ys n t) atTop (𝓝 (x t))) → ∀ᶠ n in atTop, ys n = σ (vs n) := fun x => by
    by_cases h : Over (b v₀) x
    · obtain ⟨U, σ, h1⟩ := chartT b hΩ hb hv x h
      exact ⟨U, σ, fun _ => h1⟩
    · exact ⟨∅, fun _ => x, fun h' => absurd h' h⟩
  choose U σ hσ using hch
  let W : Set ℂ := ⋂ x ∈ {y : T →ₐ[ℂ] ℂ | Over (b v₀) y}, U x
  have hWo : IsOpen W := hfin.isOpen_biInter fun x hx => (hσ x hx).1
  have hvW : v₀ ∈ W := Set.mem_iInter₂.mpr fun x hx => (hσ x hx).2.1
  have hWU : ∀ x, Over (b v₀) x → W ⊆ U x := fun x hx => Set.biInter_subset_of_mem hx
  have hex : ∀ᶠ v in 𝓝 v₀, ∀ y, Over (b v) y → ∃ x, Over (b v₀) x ∧ y = σ x v := by
    by_contra hcon
    obtain ⟨vs, hvs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hcon)
    simp only [not_forall, not_exists, not_and] at hbad
    choose ys hys hno using hbad
    have hβ : ∀ l, Tendsto (fun n => b (vs n) l) atTop (𝓝 (b v₀ l)) := fun l =>
      (((hb l).continuousOn.continuousAt (hΩ.mem_nhds hv)).tendsto).comp hvs
    obtain ⟨χ, φ, hφ, hχ, hχo⟩ := fib_subseq (fun n => b (vs n)) (b v₀) hβ ys hys
    have h1 := (hσ χ hχo).2.2.2.2.2.2 (vs ∘ φ) (ys ∘ φ) (hvs.comp hφ.tendsto_atTop) (fun n => hys _) hχ
    obtain ⟨n, hn⟩ := h1.exists
    exact hno (φ n) χ hχo hn
  refine ⟨interior (W ∩ {v | ∀ y, Over (b v) y → ∃ x, Over (b v₀) x ∧ y = σ x v}), isOpen_interior,
    mem_interior_iff_mem_nhds.mpr (inter_mem (hWo.mem_nhds hvW) hex), σ, fun x hx => ⟨fun t => ?_, (hσ x hx).2.2.2.1, fun v h => ?_⟩,
    fun v h => (interior_subset h).2⟩
  · exact ((hσ x hx).2.2.2.2.2.1 t).mono (interior_subset.trans (Set.inter_subset_left.trans (hWU x hx)))
  · exact (hσ x hx).2.2.2.2.1 v (hWU x hx (interior_subset h).1)
end
end LocalHolomorphicSections
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.NoetherNormalisationLemmas

theorem qs_of_isAffineHom₂ {Z X : SmallScheme₂} (a : Z ⟶ X) [IsAffineHom a] [IsQuasiCompactSeparated X] : IsQuasiCompactSeparated Z := by
  have h1 : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace a
  have h2 : IsSeparated a := IsSeparated.of_isAffineHom a
  have h3 : IsSeparated (a ≫ terminal.from X) := inferInstance
  refine ⟨h1, ?_⟩
  have e : terminal.from Z = a ≫ terminal.from X := Subsingleton.elim _ _
  exact ⟨e ▸ h3⟩

theorem kill {B : Type} [CommRing B] [IsReduced B] {p : Ideal B} (hp : p ∈ minimalPrimes B) {g : B} (hg : g ∈ p) :
    ∃ w, w ∉ p ∧ w * g = 0 := by
  have hpr : p.IsPrime := hp.isPrime
  let S := Localization.AtPrime p
  have h1 := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (R := B) (A := S) p ⊥ hp
  have h2 : algebraMap B S g ∈ ((⊥ : Ideal B).map (algebraMap B S)).radical := by
    rw [h1]
    exact Ideal.mem_map_of_mem _ hg
  obtain ⟨n, hn⟩ := h2
  rw [Ideal.map_bot, Ideal.mem_bot, ← map_pow, IsLocalization.map_eq_zero_iff p.primeCompl S] at hn
  obtain ⟨m, hm⟩ := hn
  refine ⟨m.1, m.2, ?_⟩
  have : (m.1 * g) ^ (n + 1) = 0 := by
    have e : (m.1 * g) ^ (n + 1) = m.1 ^ n * g * (m.1 * g ^ n) := by ring
    rw [e, hm, mul_zero]
  exact IsReduced.eq_zero _ ⟨_, this⟩

theorem exists_notMem {Y : SmallScheme₂} [IsReduced Y] {U : Y.Opens} {ι : Type} (s : Finset ι) (v : ι → Γ(Y, U))
    (hs : ⨆ i ∈ s, Y.basicOpen (v i) = U) (p : Ideal Γ(Y, U)) (hp : p ∈ minimalPrimes Γ(Y, U)) : ∃ i ∈ s, v i ∉ p := by
  classical
  by_contra hc
  push Not at hc
  have hpr : p.IsPrime := hp.isPrime
  choose! w hw hw0 using fun i (hi : i ∈ s) => kill hp (hc i hi)
  have hW : ∏ i ∈ s, w i ∉ p := fun h => by
    obtain ⟨i, hi, h'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hpr)).1 h
    exact hw i hi h'
  have h0 : ∏ i ∈ s, w i = 0 := by
    rw [← basicOpen_eq_bot_iff, eq_bot_iff]
    have hle : Y.basicOpen (∏ i ∈ s, w i) ≤ ⨆ i ∈ s, Y.basicOpen (v i) := by rw [hs]; exact Y.basicOpen_le _
    intro x hx
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x ∈ Y.basicOpen (v i) := by simpa using hle hx
    have hd : (∏ i ∈ s, w i) * v i = 0 := by
      rw [← Finset.mul_prod_erase s w hi, mul_right_comm, hw0 i hi, zero_mul]
    have : x ∈ Y.basicOpen ((∏ i ∈ s, w i) * v i) := by rw [Scheme.basicOpen_mul]; exact ⟨hx, hxi⟩
    rw [hd, Scheme.basicOpen_zero] at this
    exact this
  exact hW (h0 ▸ p.zero_mem)

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_mul {a b : GL RankFourIndex F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  unfold IsUni at *
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConj F))ᵀ * (((a.val.map (cmConj F))ᵀ * Sfm F * a.val)) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, hb]

theorem uni_inv {a : GL RankFourIndex F} (ha : IsUni a) : IsUni a⁻¹ := by
  unfold IsUni at *
  have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  have h1 : ((a⁻¹).val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, h2]; simp
  calc _ = ((a⁻¹).val.map (cmConj F))ᵀ * ((a.val.map (cmConj F))ᵀ * Sfm F * a.val) * (a⁻¹).val := by rw [ha]
    _ = (((a⁻¹).val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ) * Sfm F * (a.val * (a⁻¹).val) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

def leviDiagonal (one : Bool) (T : ℕ) (hT : 0 < T) : GL RankFourIndex F where
  val := diagonal fun i => (T : F) ^ wtW one i
  inv := diagonal fun i => ((T : F) ^ wtW one i)⁻¹
  val_inv := by
    have : (T : F) ≠ 0 := by exact_mod_cast hT.ne'
    rw [diagonal_mul_diagonal, show (fun i => (T : F) ^ wtW one i * ((T : F) ^ wtW one i)⁻¹) = fun _ => 1 from
      funext fun i => mul_inv_cancel₀ (zpow_ne_zero _ this)]
    exact diagonal_one
  inv_val := by
    have : (T : F) ≠ 0 := by exact_mod_cast hT.ne'
    rw [diagonal_mul_diagonal, show (fun i => ((T : F) ^ wtW one i)⁻¹ * (T : F) ^ wtW one i) = fun _ => 1 from
      funext fun i => inv_mul_cancel₀ (zpow_ne_zero _ this)]
    exact diagonal_one

theorem isUni_leviDiagonal (one : Bool) (T : ℕ) (hT : 0 < T) : IsUni (leviDiagonal (F := F) one T hT) := by
  have hT' : (T : F) ≠ 0 := by exact_mod_cast hT.ne'
  have hc : ∀ n : ℤ, cmConj F ((T : F) ^ n) = (T : F) ^ n := fun n => by simp
  have hw : ∀ i, wtW one (Sum.inr i) = - wtW one (Sum.inl i) := fun i => by
    simp only [wtW]; split_ifs <;> simp
  have e : (diagonal fun i => (T : F) ^ wtW one i).map (cmConj F) = diagonal fun i => (T : F) ^ wtW one i := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext i
    exact hc _
  have e2 : (leviDiagonal (F := F) one T hT).val = diagonal fun i => (T : F) ^ wtW one i := rfl
  unfold IsUni
  rw [e2, e, diagonal_transpose]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  have hp : ∀ i, (T : F) ^ wtW one (Sum.inl i) * (T : F) ^ wtW one (Sum.inr i) = 1 := fun i => by
    rw [hw, _root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hT')]
  rcases a with i | i <;> rcases b with j | j <;> simp only [Sfm, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
  · by_cases h : i = j
    · subst h
      simp only [Matrix.one_apply_eq, mul_one, hp]
    · simp [Matrix.one_apply_ne h]
  · by_cases h : i = j
    · subst h
      simp only [Matrix.one_apply_eq, mul_one, mul_comm _ ((T : F) ^ wtW one (Sum.inl i)), hp]
    · simp [Matrix.one_apply_ne h]

omit [IsCMField F] in
theorem lev_eq (g : GL RankFourIndex F) (one : Bool) (T : ℕ) (hT : 0 < T) :
    leviElement g one T = (g * leviDiagonal one T hT * g⁻¹).val := rfl

theorem neg_lev (hA : StandardSequenceProperties) {g : GL RankFourIndex F} (one : Bool) {T : ℕ} (hT : 0 < T) (hg : IsUni g) {Z : Frame₃ F}
    (hZ : IsNeg Z) : IsNeg (actF (leviElement g one T) Z) := by
  rw [lev_eq g one T hT]
  exact (hA F).2.1 Z _ (uni_mul (uni_mul hg (isUni_leviDiagonal one T hT)) (uni_inv hg)) hZ
end UniformisedCompactification.NoetherNormalisationLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.NoetherNormalisationLemmas

theorem comap_min {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] [Algebra A A'] [Algebra.HasGoingDown A A'] (φ : R →+* R') (s : R)
    [IsLocalization.Away s A] [IsLocalization.Away (φ s) A']
    (hc : (algebraMap A A').comp (algebraMap R A) = (algebraMap R' A').comp φ)
    {p : Ideal R'} (hp : p ∈ minimalPrimes R') (hs : φ s ∉ p) : p.comap φ ∈ minimalPrimes R := by
  have hpr : p.IsPrime := hp.isPrime
  have hd' := (Ideal.disjoint_powers_iff_notMem (φ s) hpr.isRadical).2 hs
  have hP' : (p.map (algebraMap R' A')).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (φ s)) A' p hpr hd'
  have hPc : (p.map (algebraMap R' A')).comap (algebraMap R' A') = p :=
    IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers (φ s)) A' hpr hd'
  refine ⟨⟨Ideal.comap_isPrime φ p, bot_le⟩, ?_⟩
  rintro I ⟨hI, -⟩ hle
  have hs' : s ∉ I := fun h => hs (hle h)
  have hd := (Ideal.disjoint_powers_iff_notMem s hI.isRadical).2 hs'
  have hIa : (I.map (algebraMap R A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) A I hI hd
  have hIc : (I.map (algebraMap R A)).comap (algebraMap R A) = I :=
    IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers s) A hI hd
  have hPa : ((p.map (algebraMap R' A')).comap (algebraMap A A')).IsPrime := Ideal.comap_isPrime _ _
  have hle2 : I.map (algebraMap R A) ≤ (p.map (algebraMap R' A')).comap (algebraMap A A') := by
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, hc, ← Ideal.comap_comap, hPc]
    exact hle
  have hlo : (p.map (algebraMap R' A')).LiesOver ((p.map (algebraMap R' A')).comap (algebraMap A A')) := ⟨rfl⟩
  obtain ⟨J, hJ, hJp, hJl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p.map (algebraMap R' A')) hle2
  have hJ0 : (J.comap (algebraMap R' A')).IsPrime := Ideal.comap_isPrime _ _
  have hJle : J.comap (algebraMap R' A') ≤ p := by
    conv_rhs => rw [← hPc]
    exact Ideal.comap_mono hJ
  have h3 : p ≤ J.comap (algebraMap R' A') := hp.2 ⟨hJ0, bot_le⟩ hJle
  intro x hx
  have h4 : algebraMap R' A' (φ x) ∈ J := h3 hx
  have h5 : algebraMap A A' (algebraMap R A x) ∈ J := by
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply] at this
    rw [this]; exact h4
  have h6 : algebraMap R A x ∈ I.map (algebraMap R A) := by
    rw [hJl.over]; exact h5
  rw [← hIc]; exact h6

theorem min_contr {Y Z : SmallScheme₂} [IsQuasiCompactSeparated Y] [IsQuasiCompactSeparated Z] (q : Y ⟶ Z) [IsFinite q] [Etale q] [IsReduced Y] {U : Z.Opens}
    (G : Finset Γ(Z, U)) (aff : ∀ g ∈ G, IsAffineOpen (Z.basicOpen g)) (sup : ⨆ g ∈ G, Z.basicOpen g = U)
    (p : Ideal Γ(Y, q ⁻¹ᵁ U)) (hp : p ∈ minimalPrimes Γ(Y, q ⁻¹ᵁ U)) :
    p.comap (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom ∈ minimalPrimes Γ(Z, U) := by
  classical
  have hb : ∀ g : Γ(Z, U), Y.basicOpen ((q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g) = q ⁻¹ᵁ Z.basicOpen g := fun g => by
    rw [Scheme.preimage_basicOpen, Scheme.Hom.app_eq_appLE]
  have hsup : ⨆ g ∈ G, Y.basicOpen ((q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g) = q ⁻¹ᵁ U := by
    apply le_antisymm
    · exact iSup₂_le fun g _ => by rw [hb]; exact q.preimage_mono (Z.basicOpen_le g)
    · intro x hx
      have h : q x ∈ ⨆ g ∈ G, Z.basicOpen g := by rw [sup]; exact hx
      simp only [TopologicalSpace.Opens.mem_iSup] at h ⊢
      obtain ⟨g, hg, h⟩ := h
      exact ⟨g, hg, by rw [hb]; exact h⟩
  obtain ⟨g, hg, hgp⟩ := exists_notMem G (fun g => (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g) hsup p hp
  have hUc : IsCompact (U : Set Z) := by
    have h : (U : Set Z) = ⋃ g ∈ G, (Z.basicOpen g : Set Z) := by
      conv_lhs => rw [← sup]
      simp
    rw [h]
    exact G.isCompact_biUnion fun g hg => (aff g hg).isCompact
  have hUc' : IsCompact ((q ⁻¹ᵁ U : Y.Opens) : Set Y) := q.isCompact_preimage hUc
  have hq : QuasiSeparatedSpace Z := (quasiSeparatedSpace_iff_quasiSeparated Z).2 inferInstance
  have hq' : QuasiSeparatedSpace Y := (quasiSeparatedSpace_iff_quasiSeparated Y).2 inferInstance
  have l1 := isLocalization_basicOpen_of_qcqs hUc (IsQuasiSeparated.of_quasiSeparatedSpace _) g
  have l2 := isLocalization_basicOpen_of_qcqs hUc' (IsQuasiSeparated.of_quasiSeparatedSpace _)
    ((q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g)
  letI : Algebra Γ(Z, Z.basicOpen g) Γ(Y, Y.basicOpen ((q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g)) :=
    (q.appLE (Z.basicOpen g) _ (hb g).le).hom.toAlgebra
  have fl : Module.Flat Γ(Z, Z.basicOpen g) Γ(Y, Y.basicOpen ((q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g)) :=
    q.flat_appLE (aff g hg) (by rw [hb]; exact (aff g hg).preimage q) (hb g).le
  refine comap_min (A := Γ(Z, Z.basicOpen g)) (A' := Γ(Y, Y.basicOpen ((q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g)))
    (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom g ?_ hp hgp
  have e1 : Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op ≫ q.appLE (Z.basicOpen g) _ (hb g).le =
      q.appLE U _ ((hb g).le.trans (q.preimage_mono (Z.basicOpen_le g))) := Scheme.Hom.map_appLE ..
  have e2 : q.appLE U (q ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op =
      q.appLE U _ ((hb g).le.trans (q.preimage_mono (Z.basicOpen_le g))) := Scheme.Hom.appLE_map ..
  exact congrArg CommRingCat.Hom.hom (e1.trans e2.symm)
end UniformisedCompactification.NoetherNormalisationLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace NoetherNormalisationLemmas
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem fin_chart (x : BaseVarietyData F) : Algebra.FiniteType ℂ x.B := by
  have h := x.good.fin x.i
  have h1 : algebraMap ℂ x.B =
      (MvPolynomial.eval₂Hom (sectionsStructureHom x.fC x.U) (x.r x.i)).comp (algebraMap ℂ (MvPolynomial (Fin x.M) ℂ)) :=
    RingHom.ext fun c => (MvPolynomial.eval₂_C (sectionsStructureHom x.fC x.U) (x.r x.i) c).symm
  rw [← RingHom.finiteType_algebraMap, h1]
  exact RingHom.FiniteType.comp h.finiteType (RingHom.finiteType_algebraMap.2 inferInstance)

theorem loc_noeth {Y : SmallScheme₂} (g : Y ⟶ Sp ℂ) [LocallyOfFiniteType g] : IsLocallyNoetherian Y :=
  LocallyOfFiniteType.isLocallyNoetherian g

theorem x_base (x : BaseVarietyData F) : IsQuasiCompactSeparated x.XC ∧ SmoothOfRelativeDimension (domainDim F) x.fC ∧ IsAffineHom x.b ∧
    IsLocallyNoetherian x.XC ∧ IsReduced x.XC := by
  have h1 : IsAffineHom x.b := MorphismProperty.of_isPullback (P := @IsAffineHom) x.sq.flip inferInstance
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension (domainDim F)) :=
    smoothOfRelativeDimension_isStableUnderBaseChange ..
  have h2 : SmoothOfRelativeDimension (domainDim F) x.fC :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (domainDim F)) x.sq inferInstance
  have h3 : Smooth x.fC := SmoothOfRelativeDimension.smooth (domainDim F) x.fC
  exact ⟨qs_of_isAffineHom₂ x.b, h2, h1, loc_noeth x.fC, UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth h3⟩

variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

theorem squareY (y : AdaptedCorrespondenceData x c) : IsPullback y.y.b y.y.q₁ c.p₁ x.b := by
  have s : IsPullback y.y.b (y.y.q₁ ≫ x.fC) (c.p₁ ≫ x.f) (specMapOfRingHom₂ (algebraMap x.R ℂ)) := by
    rw [y.y.q₁h]; exact y.y.sq
  exact IsPullback.of_bot s y.y.q₁a.symm x.sq

theorem y_base (y : AdaptedCorrespondenceData x c) : IsQuasiCompactSeparated y.y.Y ∧ SmoothOfRelativeDimension (domainDim F) y.y.g ∧
    IsAffineHom (y.y.b ≫ c.p₁) ∧ IsLocallyNoetherian y.y.Y ∧ IsReduced y.y.Y ∧ IsFinite y.y.q₁ ∧ Etale y.y.q₁ := by
  obtain ⟨-, -, hb, -, -⟩ := x_base x
  have h1 : IsFinite y.y.q₁ := MorphismProperty.of_isPullback (P := @IsFinite) (squareY y) inferInstance
  have h2 : Etale y.y.q₁ := MorphismProperty.of_isPullback (P := @Etale) (squareY y) inferInstance
  have h3 : IsAffineHom (y.y.b ≫ c.p₁) := by rw [← y.y.q₁a]; infer_instance
  have h4 : SmoothOfRelativeDimension (0 + domainDim F) (c.p₁ ≫ x.f) := inferInstance
  rw [zero_add] at h4
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension (domainDim F)) :=
    smoothOfRelativeDimension_isStableUnderBaseChange ..
  have h5 : SmoothOfRelativeDimension (domainDim F) y.y.g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (domainDim F)) y.y.sq h4
  have h6 : Smooth y.y.g := SmoothOfRelativeDimension.smooth (domainDim F) y.y.g
  exact ⟨qs_of_isAffineHom₂ (y.y.b ≫ c.p₁), h5, h3, loc_noeth y.y.g, UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth h6, h1, h2⟩

theorem y_min (y : AdaptedCorrespondenceData x c) (q : Ideal y.B) (hq : q ∈ minimalPrimes y.B) : q.comap y.pull ∈ minimalPrimes x.B := by
  obtain ⟨h1, -, -, -, -⟩ := x_base x
  obtain ⟨h2, -, -, -, h3, h4, h5⟩ := y_base y
  exact min_contr y.y.q₁ (x.G x.i) (x.good.aff x.i) (x.good.sup x.i) q hq
end NoetherNormalisationLemmas

theorem tInst : StandardSequenceProperties → BaseVarietyProperties₂ := by
  intro hA F _ _ _ x
  obtain ⟨h1, h2, h3, h4, h5⟩ := NoetherNormalisationLemmas.x_base x
  refine ⟨⟨h1, h2, h3, h4, h5, NoetherNormalisationLemmas.fin_chart x, fun p hp => ?_⟩, fun l c y => ?_⟩
  · exact NoetherNormalisationLemmas.exists_notMem (x.G x.i) id (x.good.sup x.i) p hp
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := NoetherNormalisationLemmas.y_base y
    exact ⟨g1, g2, g3, g4, g5, g6, g7, NoetherNormalisationLemmas.y_min y, fun Z hZ => NoetherNormalisationLemmas.neg_lev hA y.one y.ParameterPos y.uni hZ⟩
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev ev_of in_iff in_basicOpen ev_add ev_rho rho complexPointsOver_ext_of_ev_eq ext_ev)
noncomputable section
namespace UniformisedCompactification.NoetherNormalisationLemmas

theorem ev_congr {Y : SmallScheme₂} {p p' : Sp ℂ ⟶ Y} (e : p = p') {U : Y.Opens} (h : ⊤ ≤ p ⁻¹ᵁ U) (h' : ⊤ ≤ p' ⁻¹ᵁ U)
    (t : Γ(Y, U)) : evalAt p U h t = evalAt p' U h' t := by
  subst e; rfl

theorem evalAt_comp {Y Z : SmallScheme₂} (q : Y ⟶ Z) (p : Sp ℂ ⟶ Y) (U : Z.Opens) (V : Y.Opens) (le : V ≤ q ⁻¹ᵁ U)
    (h : ⊤ ≤ p ⁻¹ᵁ V) (h' : ⊤ ≤ (p ≫ q) ⁻¹ᵁ U) (t : Γ(Z, U)) :
    evalAt p V h ((q.appLE U V le).hom t) = evalAt (p ≫ q) U h' t := by
  have e : q.appLE U V le ≫ p.appLE V ⊤ h = (p ≫ q).appLE U ⊤ h' := Scheme.Hom.appLE_comp_appLE ..
  unfold evalAt
  rw [← e]
  rfl

theorem pre_of {X Y Z : SmallScheme₂} {q : Y ⟶ Z} {a : Z ⟶ X} {a' : Y ⟶ X} (e : q ≫ a = a') {p : Sp ℂ ⟶ Y} {W : X.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ (a' ⁻¹ᵁ W)) : ⊤ ≤ (p ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ W) := by
  subst e
  simpa [Scheme.Hom.comp_preimage] using h

theorem complexPoint_ext_closedPoint {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {y y' : ComplexPointsOver f}
    (hp : y.1 (IsLocalRing.closedPoint ℂ) = y'.1 (IsLocalRing.closedPoint ℂ)) : y = y' := by
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y.1 (IsLocalRing.closedPoint ℂ)) (by simp)
  have h : In y W := (in_iff y W).2 hx
  have h' : In y' W := (in_iff y' W).2 (hp ▸ hx)
  refine complexPointsOver_ext_of_ev_eq hW h h' fun b => ?_
  have e0 : ev W (b + rho f W (-ev W b y)) y = 0 := by
    rw [ev_add _ _ h, ev_rho _ h]; ring
  have n : ¬ In y (Y.basicOpen (b + rho f W (-ev W b y))) := fun hh => (in_basicOpen _ h).1 hh e0
  have n' : ¬ In y' (Y.basicOpen (b + rho f W (-ev W b y))) := fun hh =>
    n ((in_iff _ _).2 (hp ▸ (in_iff _ _).1 hh))
  have e1 : ev W (b + rho f W (-ev W b y)) y' = 0 := by
    by_contra hne
    exact n' ((in_basicOpen _ h').2 hne)
  rw [ev_add _ _ h', ev_rho _ h'] at e1
  linear_combination -e1

theorem fib_finite {Y Z : SmallScheme₂} (q : Y ⟶ Z) [IsFinite q] (g : Y ⟶ Sp ℂ) (S : Set (Sp ℂ ⟶ Y))
    (hS : ∀ y ∈ S, y ≫ g = 𝟙 _) (hT : ((fun y => y ≫ q) '' S).Finite) : S.Finite := by
  have hinj : Set.InjOn (fun y : Sp ℂ ⟶ Y => y (IsLocalRing.closedPoint ℂ)) S := fun y hy y' hy' e =>
    congrArg Subtype.val (complexPoint_ext_closedPoint (y := ⟨y, hS y hy⟩) (y' := ⟨y', hS y' hy'⟩) e)
  refine Set.Finite.of_finite_image ?_ hinj
  have hf : (⋃ z ∈ (fun y => y ≫ q) '' S, ⇑q ⁻¹' {z (IsLocalRing.closedPoint ℂ)}).Finite :=
    hT.biUnion fun z _ => q.finite_preimage_singleton _
  refine hf.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_iUnion]
  exact ⟨y ≫ q, ⟨y, hy, rfl⟩, by simp; rfl⟩

theorem fin_of_rat {Y Z : SmallScheme₂} (q : Y ⟶ Z) (hZ : Z ⟶ Sp ℂ) (hY : Y ⟶ Sp ℂ) (e : q ≫ hZ = hY) [IsReduced Y]
    [LocallyOfFiniteType hY] (U : Z.Opens) (V : Y.Opens) (hV : V = q ⁻¹ᵁ U) {M : ℕ} (r : Fin M → Γ(Z, U))
    (r' : Fin M → Γ(Y, V))
    (hval : ∀ (p : Sp ℂ ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ V) (h' : ⊤ ≤ (p ≫ q) ⁻¹ᵁ U) (j : Fin M),
      evalAt p V h (r' j) = evalAt (p ≫ q) U h' (r j))
    (fin : (MvPolynomial.eval₂Hom (sectionsStructureHom hY V) r').Finite) : (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom.Finite := by
  subst hV
  have hr : ∀ j, r' j = (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom (r j) := fun j => ext_ev (f := hY) fun y hy => by
    have h2 : ⊤ ≤ y.1 ⁻¹ᵁ (q ⁻¹ᵁ U) := hy
    have h' : ⊤ ≤ (y.1 ≫ q) ⁻¹ᵁ U := by simpa [Scheme.Hom.comp_preimage] using h2
    rw [ev_of _ hy, ev_of _ hy, hval y.1 hy h' j]
    exact (evalAt_comp q y.1 U _ le_rfl hy h' (r j)).symm
  have hc : MvPolynomial.eval₂Hom (sectionsStructureHom hY (q ⁻¹ᵁ U)) r' =
      (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom.comp (MvPolynomial.eval₂Hom (sectionsStructureHom hZ U) r) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
      exact (appLE_structureMap_apply q hZ hY e U _ le_rfl c).symm
    · intro j
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, RingHom.comp_apply, hr]
  rw [hc] at fin
  exact RingHom.Finite.of_comp_finite fin

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem famA_of_subgroup_le₂ {Γ Γ' : Subgroup (GL RankFourIndex F)} (hle : Γ' ≤ Γ) {k M : ℕ} {f : Fin M → Frame₃ F → ℂ}
    (h : IsFormFamilyWithoutCommonZero Γ k f) : IsFormFamilyWithoutCommonZero Γ' k f :=
  ⟨fun i => ⟨(h.mf i).hol, (h.mf i).hom, fun γ hγ => (h.mf i).inv γ (hle hγ)⟩, h.mod, h.bv, h.int, h.boundary₂, h.low⟩
end UniformisedCompactification.NoetherNormalisationLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace NoetherNormalisationLemmas
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

theorem fam_pull (y : AdaptedCorrespondenceData x c) [IsFinite y.y.q₁] (s' : Fin x.M → LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁))
    (hsec : ∀ i, x.ω.Sec (y.y.b ≫ c.p₁) x.k (s' i))
    (hev : ∀ i (p : Sp ℂ ⟶ y.y.Y) i₀ (h : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i₀))
      (h' : ⊤ ≤ (p ≫ y.y.q₁) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₀)), evalAt p _ h (s' i i₀) = evalAt (p ≫ y.y.q₁) _ h' (x.s i i₀)) :
    y.u'.Fam x.k x.M s' (fun i m => x.φ i (y.ι m)) where
  pos := x.fam.pos
  sec := hsec
  rep i i₀ j Z h hZ := by
    have hp := y.π₁ j Z hZ
    have h' := pre_of y.y.q₁a h
    have h'' : ⊤ ≤ x.u.π (y.ι j) Z ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₀) := hp ▸ h'
    rw [hev i _ i₀ h h', ev_congr hp h' h'', x.fam.rep i i₀ (y.ι j) Z h'' hZ, y.φeq j Z hZ i₀]
  fam j := famA_of_subgroup_le₂ (y.sub j) (x.fam.fam (y.ι j))
  fib t := by
    refine fib_finite y.y.q₁ y.y.g _ ?_ ((x.fam.fib t).subset ?_)
    · rintro _ ⟨j, Z, c', hZ, rfl, -⟩
      exact y.u'.ovr j Z hZ
    · rintro _ ⟨_, ⟨j, Z, c', hZ, rfl, h⟩, rfl⟩
      exact ⟨y.ι j, Z, c', hZ, (y.π₁ j Z hZ).symm, h⟩

theorem pull_fin (hS : SectionsOfCocyclePowers) (hG : UniformisationChartsAreGood) (hI : BaseVarietyProperties₂) (y : AdaptedCorrespondenceData x c) : y.pull.toRingHom.Finite := by
  obtain ⟨⟨xQ, xS, xA, xN, xR, -, -⟩, hY⟩ := hI F x
  obtain ⟨yQ, yS, yA, yN, yR, yF, yE, -, -⟩ := hY l c y
  have h4 := fun i => (hS x.X x.XC x.ω x.b x.k (x.s i) (x.fam.sec i)).2.2.2.1 y.y.Y y.y.q₁ (y.y.b ≫ c.p₁) y.y.q₁a
  choose s' hsec hnz hev using h4
  have fam := fam_pull y s' hsec hev
  obtain ⟨r', G', good⟩ := hG F x.X y.y.Y y.y.g x.ω (y.y.b ≫ c.p₁) y.u' x.sieg x.k x.M s' _ fam
  have h6 : Smooth y.y.g := SmoothOfRelativeDimension.smooth (domainDim F) y.y.g
  refine fin_of_rat y.y.q₁ x.fC y.y.g y.y.q₁h x.U (x.ω.nz _ (s' x.i)) (hnz x.i) (x.r x.i) (r' x.i) ?_ (good.fin x.i)
  intro p h h' j
  obtain ⟨⟨i₀, h₀⟩, H⟩ := (hS x.X y.y.Y x.ω _ x.k (s' x.i) (hsec x.i)).2.2.1 p
  obtain ⟨A, B⟩ := H i₀ h₀
  have h₀' := pre_of y.y.q₁a h₀
  obtain ⟨-, B'⟩ := ((hS x.X x.XC x.ω x.b x.k (x.s x.i) (x.fam.sec x.i)).2.2.1 (p ≫ y.y.q₁)).2 i₀ h₀'
  have e1 := B (s' j) 1 (r' x.i j) h (good.rat x.i j)
  have e2 := B' (x.s j) 1 (x.r x.i j) h' (x.good.rat x.i j)
  have ne := A.1 h
  rw [hev x.i p i₀ h₀ h₀'] at ne
  rw [hev j p i₀ h₀ h₀', hev x.i p i₀ h₀ h₀', pow_one] at e1
  rw [pow_one] at e2
  exact mul_right_cancel₀ ne (e1.symm.trans e2)
end NoetherNormalisationLemmas

theorem tFinY : StandardSequenceProperties → SectionsOfCocyclePowers → UniformisationChartsAreGood → BaseVarietyProperties₂ → CharactersAndPoints → AdaptedPullbackIsFinite :=
  fun _ hS hG hI _ _ _ _ _ _ _ _ y => NoetherNormalisationLemmas.pull_fin hS hG hI y
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology Opposite
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SectionRestriction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem contr_main (hA : StandardSequenceProperties) (hInt : IntegralOfBoundedOnLines) (hV : IdealIntegralDependenceProperties) (hR : RingTheoreticFiniteness) (hT : CharactersAndPoints) (hB : BoundaryCharactersAreLimits) (hAd : AdaptedCorrespondenceDataExists)
    (hI : BaseVarietyProperties₂) (hY : AdaptedPullbackIsFinite) (hF : AdaptedFunctionsExist₂) (h12 : BoundaryPointEstimates) (h3a : BoundaryEquationsFromCuspForms) (h3s : AnalyticBoundaryDecay) (x : BaseVarietyData F) {l : ℕ} {𝒞 : Type}
    (c : 𝒞 → Cor l x.f x.ω)
    (rich : ∀ (j : x.u.J) (g : GL RankFourIndex F) (one : Bool) (T₀ : ℕ), IsUni g → ∃ (g' : GL RankFourIndex F) (T : ℕ) (a : 𝒞), IsUni g' ∧
      cuspSubspace₂ g' one = cuspSubspace₂ g one ∧ T₀ ≤ T ∧ (c a).Adapted x.u j g' one T) :
    Contr c (algebraMap x.R ℂ) x.fC x.b x.U (x.G x.i) := by
  obtain ⟨⟨hQ, hSm, hAf, hLN, hRed, hFT, hMin⟩, hYI⟩ := hI F x
  obtain ⟨N, hN, ν, hE⟩ := hR hInt hV tCpt tNoeth x.B (x.G x.i) hMin
  have hT₀ := fun n => h3s F x (ν n)
  choose T₀ hT₀ using hT₀
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, ∀ n, T₀ n ≤ T₁ := by
    obtain ⟨T₁, h⟩ := (Set.finite_range T₀).bddAbove
    exact ⟨T₁, fun n => h ⟨n, rfl⟩⟩
  have hsieg := fun j => x.sieg (x.u.Γ j) (x.u.Λ j) x.u.n (x.u.ari j)
  choose G₀ 𝔖 hG₀ using hsieg
  have pick : ∀ p : (Σ j : x.u.J, {g // g ∈ G₀ j} × Bool), ∃ (cc : 𝒞) (y : AdaptedCorrespondenceData x (c cc)),
      y.ι y.j' = p.1 ∧ y.one = p.2.2 ∧ cuspSubspace₂ y.g y.one = cuspSubspace₂ p.2.1.1 p.2.2 ∧ T₁ + 1 ≤ y.T := by
    rintro ⟨j, ⟨g, hg⟩, one⟩
    obtain ⟨g', T, cc, hu, hc, hle, ad⟩ := rich j g one (T₁ + 1) ((hG₀ j).uni g hg)
    obtain ⟨y, e1, e2, e3, e4⟩ := hAd F x l (c cc) j g' one T hu (by omega) ad
    exact ⟨cc, y, e1, e3, by rw [e2, e3]; exact hc, by omega⟩
  choose cc y hι hone hcusp hTy using pick
  have hfun := fun p => hF F x l (c (cc p)) (y p)
  choose w hw hzf hβ using hfun
  have instQ : ∀ p, IsQuasiCompactSeparated (y p).y.Y := fun p => (hYI l _ (y p)).1
  have instL : ∀ p, LocallyOfFiniteType (y p).y.g := fun p => by
    have h1 := (hYI l _ (y p)).2.1
    have h2 : Smooth (y p).y.g := SmoothOfRelativeDimension.smooth (domainDim F) _
    infer_instance
  have hNx : IsNoetherianRing x.B := Algebra.FiniteType.isNoetherianRing ℂ x.B
  have noeth : ∀ p, IsNoetherianRing Γ((y p).y.Y, (y p).U₁) := fun p => by
    have h1 := hY F x l _ (y p)
    letI := (y p).pull.toRingHom.toAlgebra
    have h2 : Module.Finite x.B (y p).B := h1
    exact (IsNoetherianRing.of_finite x.B (y p).B)
  refine contr_pack hT c cc y noeth ?_
  intro χ hχ hG
  obtain ⟨j, g, hg, ζ, δ, h, hs, ht⟩ := exists_boundary_sequence_tendsto hB x hFT G₀ 𝔖 hG₀ χ hχ hG
  let p : (Σ j : x.u.J, {g // g ∈ G₀ j} × Bool) := ⟨j, ⟨⟨g, hg⟩, δ.isSome⟩⟩
  obtain ⟨ζ', δ', h', hsome, hs', ht'⟩ := move_std hA x (hι p) ((hG₀ j).uni g hg) (y p).uni h hs
    (by have := hcusp p; rw [hone p] at this; exact this) χ ht
  let χa : x.B →ₐ[ℂ] ℂ := { toRingHom := χ, commutes' := fun r => congr($hχ r) }
  obtain ⟨d, L, m, β, d1, dw, hBs, dβ, dσ, dl⟩ := h12 F x l _ (y p) ζ' δ' χa h' (w p) hs'
    (hsome.trans (hone p).symm) ht' (hw p)
  refine ⟨p, d.toRingHom, RingHom.ext fun t => DFunLike.congr_fun d1 t, ?_, fun d' hd => dl d' hd⟩
  refine good_of hV hT h3a (y p) (w p) (hw p) (hzf p) β ?_ d.toRingHom dw dβ dσ
  intro e τ z hmf hc hb hinv hval
  have hdec : ∀ n, (ν n).Dec (y p).pull β z := fun n =>
    hT₀ n l _ (y p) (((hT₁ n).trans (Nat.le_succ _)).trans (hTy p)) L m β e τ z hBs hmf hc hb hinv hval
  have hred : IsReduced (y p).B := by
    have := (hYI l _ (y p)).2.2.2.2.1
    exact inferInstanceAs (IsReduced Γ((y p).y.Y, (y p).U₁))
  obtain ⟨m₀, h⟩ := hE (y p).B (y p).pull β z (hY F x l _ (y p)) (hYI l _ (y p)).2.2.2.2.2.2.2.1 hdec
  exact ⟨m₀, h⟩
end SectionRestriction

theorem coreC_of : StandardSequenceProperties → ExistsSectionFamily → IntegralOfBoundedOnLines → IdealIntegralDependenceProperties → RingTheoreticFiniteness → CharactersAndPoints → UniformisationChartsAreGood → BoundaryCharactersAreLimits → AdaptedCorrespondenceDataExists → BaseVarietyProperties₂ → AdaptedPullbackIsFinite → AdaptedFunctionsExist₂ →
    BoundaryPointEstimates → BoundaryEquationsFromCuspForms → AnalyticBoundaryDecay → CoreC := by
  intro hA hFam hInt hV hR hT hG hB hAd hI hY hF h12 h3a h3s F _ _ _ l R _ _ X XC _ f _ ω fC b u 𝒞 c sq sieg rich
  have h1 : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension (domainDim F)) :=
    smoothOfRelativeDimension_isStableUnderBaseChange ..
  have h2 : SmoothOfRelativeDimension (domainDim F) fC :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (domainDim F)) sq inferInstance
  have h3 : IsQuasiCompactSeparated XC := NoetherNormalisationLemmas.qs_of_isAffineHom₂ b
  obtain ⟨k, M, s, φ, fam⟩ := hFam F X XC fC ω b u sieg
  obtain ⟨r, G, good⟩ := hG F X XC fC ω b u sieg k M s φ fam
  refine ⟨k, M, s, r, G, good, fun i => ?_⟩
  exact SectionRestriction.contr_main hA hInt hV hR hT hB hAd hI hY hF h12 h3a h3s
    ({ R := R, X := X, XC := XC, f := f, ω := ω, fC := fC, b := b, u := u, sq := sq, sieg := sieg, k := k, M := M,
       s := s, φ := φ, fam := fam, r := r, G := G, good := good, i := i } : BaseVarietyData F) c rich
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SpreadingOutAffineOpens
theorem pre_comp {A B C : SmallScheme₂} (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (w : f ≫ g = k) (V : C.Opens) :
    f ⁻¹ᵁ (g ⁻¹ᵁ V) = k ⁻¹ᵁ V := by
  subst w
  rw [Scheme.Hom.comp_preimage]
section
variable {I : Type} [SmallCategory I] {T Z : SmallScheme₂} (h : Z ⟶ T) (Sc : I ⥤ SmallScheme₂) (b : ∀ i, Sc.obj i ⟶ T)
  (hb : ∀ {i j : I} (f : i ⟶ j), Sc.map f ≫ b j = b i)
include hb
def bcD : I ⥤ SmallScheme₂ where
  obj i := pullback h (b i)
  map {i j} f := pullback.lift (pullback.fst h (b i)) (pullback.snd h (b i) ≫ Sc.map f) (by
    rw [Category.assoc, hb, pullback.condition])
  map_id i := by
    apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  map_comp f g := by
    apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
omit hb in
theorem isPullback_of_pullback_lift (i : I) {P Y : SmallScheme₂} (e : P ⟶ Z) (q : P ⟶ Y) (g : Y ⟶ T) (u : Y ⟶ Sc.obj i) (hu : u ≫ b i = g)
    (H : IsPullback e q h g) (l : P ⟶ pullback h (b i)) (hl : l ≫ pullback.fst h (b i) = e)
    (hl2 : l ≫ pullback.snd h (b i) = q ≫ u) : IsPullback l q (pullback.snd h (b i)) u := by
  have R : IsPullback (pullback.fst h (b i)) (pullback.snd h (b i)) h (b i) := IsPullback.of_hasPullback _ _
  exact IsPullback.of_right (by rw [hl, hu]; exact H) hl2 R
theorem aff_stage [IsCofiltered I] [∀ {i j : I} (f : i ⟶ j), IsAffineHom (Sc.map f)] [∀ i, IsAffineHom (b i)]
    [IsQuasiCompactSeparated Z] (d : Cone Sc) (hd : IsLimit d) (g : d.pt ⟶ T) (hg : ∀ i, d.π.app i ≫ b i = g) {ZC : SmallScheme₂}
    (eC : ZC ⟶ Z) (hC : ZC ⟶ d.pt) (H : IsPullback eC hC h g) (U : Z.Opens) (hUc : IsCompact (X := Z) U)
    (hU : IsAffineOpen (eC ⁻¹ᵁ U)) : ∃ i, IsAffineOpen (pullback.fst h (b i) ⁻¹ᵁ U) := by
  let D := bcD h Sc b hb
  have sqm : ∀ {i j : I} (f : i ⟶ j), IsPullback (D.map f) (pullback.snd h (b i)) (pullback.snd h (b j)) (Sc.map f) :=
    fun {i j} f => isPullback_of_pullback_lift h Sc b j (pullback.fst h (b i)) (pullback.snd h (b i)) (b i) (Sc.map f) (hb f)
      (IsPullback.of_hasPullback _ _) (D.map f) (by simp [D, bcD, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]) (by simp [D, bcD, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc])
  have : ∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f) := fun f =>
    MorphismProperty.of_isPullback (P := @IsAffineHom) (sqm f).flip inferInstance
  have hfa : ∀ i, IsAffineHom (pullback.fst h (b i)) := fun i =>
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback h (b i)).flip inferInstance
  have : ∀ i, IsQuasiCompactSeparated (D.obj i) := fun i => @NoetherNormalisationLemmas.qs_of_isAffineHom₂ _ _ (pullback.fst h (b i)) (hfa i) _
  have := IsCofiltered.isConnected I
  let lf (i : I) : ZC ⟶ pullback h (b i) := pullback.lift eC (hC ≫ d.π.app i) (by
    rw [Category.assoc, hg, H.w])
  have hnat : ∀ (i j : I) (f : i ⟶ j), lf i ≫ D.map f = lf j := fun i j f => by
    apply pullback.hom_ext <;> simp [D, bcD, lf, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  let cD : Cone D := { pt := ZC, π := { app := lf, naturality := fun i j f => (Category.id_comp _).trans (hnat i j f).symm } }
  let α : D ⟶ Sc := { app := fun i => pullback.snd h (b i), naturality := fun i j f => by simp [D, bcD, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc] }
  have hcD : IsLimit cD := isLimitOfIsPullbackOfIsConnected α cD d
    { hom := hC, w := fun i => by
        simp only [Cone.postcompose_obj_π, NatTrans.comp_app, cD, α, lf]
        exact (pullback.lift_snd _ _ _).symm }
    (fun i => isPullback_of_pullback_lift h Sc b i eC hC g (d.π.app i) (hg i) H (lf i) (by simp [lf, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]) (by simp [lf, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc])) hd
  let i₀ : I := Classical.arbitrary I
  let U₀ : (D.obj i₀).Opens := pullback.fst h (b i₀) ⁻¹ᵁ U
  have := hfa i₀
  have qq : QuasiCompact (pullback.fst h (b i₀)) := by infer_instance
  have hU₀ : IsCompact (X := D.obj i₀) U₀ := @QuasiCompact.isCompact_preimage _ _ (pullback.fst h (b i₀)) qq _ U.2 hUc
  have (j : Over i₀) : CompactSpace ((opensDiagram D i₀ U₀).obj j) :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ U₀.2 hU₀)
  have (j : Over i₀) : QuasiSeparatedSpace ((opensDiagram D i₀ U₀).obj j) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (D.map _ ⁻¹ᵁ _).2).mp (.of_quasiSeparatedSpace _)
  have e0 : cD.π.app i₀ ⁻¹ᵁ U₀ = eC ⁻¹ᵁ U := pre_comp (lf i₀) _ eC (pullback.lift_fst _ _ _) U
  have : IsAffine (opensCone D cD i₀ U₀).pt := by
    change IsAffineOpen (cD.π.app i₀ ⁻¹ᵁ U₀)
    rw [e0]; exact hU
  obtain ⟨j, hj⟩ := Scheme.exists_isAffine_of_isLimit _ _ (isLimitOpensCone D cD hcD i₀ U₀)
  refine ⟨j.left, ?_⟩
  have hj' : IsAffineOpen (D.map j.hom ⁻¹ᵁ U₀) := hj
  have e1 : D.map j.hom ⁻¹ᵁ U₀ = pullback.fst h (b j.left) ⁻¹ᵁ U :=
    pre_comp (D.map j.hom) _ _ (pullback.lift_fst _ _ _) U
  rw [e1] at hj'
  exact hj'
end
end SpreadingOutAffineOpens
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SpreadingOutAffineOpens
section
variable (S : Type) [CommRing S] [Algebra S ℂ]
abbrev FGSubalgebraComplex : Type := {A : Subalgebra S ℂ // A.FG}
instance : IsDirected (FGSubalgebraComplex S) (· ≤ ·) :=
  ⟨fun A B => ⟨⟨A.1 ⊔ B.1, A.2.sup B.2⟩, le_sup_left (a := A.1), le_sup_right (a := A.1)⟩⟩
instance : Nonempty (FGSubalgebraComplex S) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
def ringD : FGSubalgebraComplex S ⥤ CommRingCat.{0} where
  obj A := CommRingCat.of A.1
  map {A B} f := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom f)).toRingHom
  map_id A := by ext x; rfl
  map_comp f g := by ext x; rfl
def ringC : Cocone (ringD S) where
  pt := CommRingCat.of ℂ
  ι := { app := fun A => CommRingCat.ofHom A.1.val.toRingHom
         naturality := fun A B f => by ext x; rfl }
def ringLim : IsColimit (ringC S) := by
  have : ReflectsColimit (ringD S) (forget CommRingCat) := reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget CommRingCat) ?_
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    have hfg (y : ℂ) : (Algebra.adjoin S ({y} : Set ℂ)).FG := ⟨{y}, by rw [Finset.coe_singleton]⟩
    exact ⟨⟨Algebra.adjoin S {(x : ℂ)}, hfg x⟩, ⟨x, Algebra.subset_adjoin rfl⟩, rfl⟩
  · intro A B a c hac
    refine ⟨⟨A.1 ⊔ B.1, A.2.sup B.2⟩, homOfLE (le_sup_left (a := A.1)), homOfLE (le_sup_right (a := A.1)), ?_⟩
    exact Subtype.ext hac
abbrev subalgebraSpecDiagram : (FGSubalgebraComplex S)ᵒᵖ ⥤ SmallScheme₂ := (ringD S).op ⋙ Scheme.Spec
def subalgebraSpecToBase (A : (FGSubalgebraComplex S)ᵒᵖ) : (subalgebraSpecDiagram S).obj A ⟶ Sp S := specMapOfRingHom₂ (algebraMap S A.unop.1)
theorem map_comp_subalgebraSpecToBase {A B : (FGSubalgebraComplex S)ᵒᵖ} (f : A ⟶ B) : (subalgebraSpecDiagram S).map f ≫ subalgebraSpecToBase S B = subalgebraSpecToBase S A := by
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap S B.unop.1)) ((ringD S).map f.unop)).symm.trans
    (congrArg Spec.map (by ext; rfl))
instance {A B : (FGSubalgebraComplex S)ᵒᵖ} (f : A ⟶ B) : IsAffineHom ((subalgebraSpecDiagram S).map f) := by
  change IsAffineHom (Spec.map _)
  infer_instance
instance (A : (FGSubalgebraComplex S)ᵒᵖ) : IsAffineHom (subalgebraSpecToBase S A) := by
  change IsAffineHom (Spec.map _)
  infer_instance
def subalgebraSpecCone : Cone (subalgebraSpecDiagram S) := Scheme.Spec.mapCone (ringC S).op
def specLim : IsLimit (subalgebraSpecCone S) := isLimitOfPreserves Scheme.Spec (ringLim S).op
end
end SpreadingOutAffineOpens
theorem isAffineOpen_over_fg_subalgebra (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ]
    (Z ZC : SmallScheme₂) [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp S) [LocallyOfFiniteType h] (hC : ZC ⟶ Sp ℂ) (eC : ZC ⟶ Z)
    (hpb : IsPullback eC hC h (specMapOfRingHom₂ (algebraMap S ℂ))) (U : Z.Opens) (hU : IsAffineOpen (eC ⁻¹ᵁ U)) :
    ∃ S' : Subalgebra S ℂ, S'.FG ∧ ∀ (Z' : SmallScheme₂) (h' : Z' ⟶ Sp S') (e' : Z' ⟶ Z),
      IsPullback e' h' h (specMapOfRingHom₂ (algebraMap S S')) → IsAffineOpen (e' ⁻¹ᵁ U) := by
  have := SpreadingOutAffineOpens.noeth h
  have hUc : IsCompact (X := Z) U := TopologicalSpace.NoetherianSpace.isCompact _
  have hg : ∀ i, (SpreadingOutAffineOpens.subalgebraSpecCone S).π.app i ≫ SpreadingOutAffineOpens.subalgebraSpecToBase S i = specMapOfRingHom₂ (algebraMap S ℂ) := fun i =>
    (Spec.map_comp (CommRingCat.ofHom (algebraMap S i.unop.1)) (CommRingCat.ofHom i.unop.1.val.toRingHom)).symm.trans
      (congrArg Spec.map (by ext; rfl))
  obtain ⟨i, hi⟩ := SpreadingOutAffineOpens.aff_stage h (SpreadingOutAffineOpens.subalgebraSpecDiagram S) (SpreadingOutAffineOpens.subalgebraSpecToBase S) (fun f => SpreadingOutAffineOpens.map_comp_subalgebraSpecToBase S f)
    (SpreadingOutAffineOpens.subalgebraSpecCone S) (SpreadingOutAffineOpens.specLim S) (specMapOfRingHom₂ (algebraMap S ℂ)) hg eC hC hpb U hUc hU
  refine ⟨i.unop.1, i.unop.2, fun Z' h' e' H => ?_⟩
  have hi' : IsAffineOpen (pullback.fst h (specMapOfRingHom₂ (algebraMap S i.unop.1)) ⁻¹ᵁ U) := hi
  have e1 : H.isoPullback.hom ⁻¹ᵁ (pullback.fst h (specMapOfRingHom₂ (algebraMap S i.unop.1)) ⁻¹ᵁ U) = e' ⁻¹ᵁ U :=
    SpreadingOutAffineOpens.pre_comp _ _ _ (H.isoPullback_hom_fst) U
  rw [← e1]
  exact hi'.preimage _
theorem gAff_of_chevalleyPointsOverGenericPoints (hR : ChevalleyPointsOverGenericPoints) : AffineOpenOnGenericFibres := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U hU
  obtain ⟨S', hfg, H⟩ := isAffineOpen_over_fg_subalgebra S Z ZC h hC eC hpb U hU
  have : FaithfulSMul S S' := (faithfulSMul_iff_algebraMap_injective S S').mpr fun x y hxy =>
    FaithfulSMul.algebraMap_injective S ℂ (congrArg Subtype.val hxy)
  have : Algebra.FiniteType S S' := S'.fg_iff_finiteType.mp hfg
  obtain ⟨r, hr, hk⟩ := hR S S' 1 one_ne_zero
  refine ⟨r, hr, fun κ _ _ φ hφ Z' h' e hp => ?_⟩
  obtain ⟨ψ, -, hψ⟩ := hk κ φ hφ
  have R := IsPullback.of_hasPullback h (specMapOfRingHom₂ (algebraMap S S'))
  have H1 := H _ _ _ R
  have wψ : specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ (algebraMap S S') = specMapOfRingHom₂ φ := by
    rw [← hψ]; exact (Spec.map_comp _ _).symm
  let l : Z' ⟶ pullback h (specMapOfRingHom₂ (algebraMap S S')) := pullback.lift e (h' ≫ specMapOfRingHom₂ ψ) (by
    rw [Category.assoc, wψ, hp.w])
  have le : l ≫ pullback.fst h (specMapOfRingHom₂ (algebraMap S S')) = e := pullback.lift_fst _ _ _
  have sq : IsPullback l h' (pullback.snd h (specMapOfRingHom₂ (algebraMap S S'))) (specMapOfRingHom₂ ψ) :=
    IsPullback.of_right (by rw [le, wψ]; exact hp) (pullback.lift_snd _ _ _) R
  have : IsAffineHom l := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  rw [← SpreadingOutAffineOpens.pre_comp l _ e le U]
  exact H1.preimage l
end UniformisedCompactification
end
end
