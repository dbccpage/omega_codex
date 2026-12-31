import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartPointsAgree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ReducedInducedSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.LineBundleOfMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.IsoMatchingSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ThetaFunctionAlgebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ReducedPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionPointCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfGeometricallyReduced
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.ConstantScalarUnique
section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
abbrev S : Scheme.{0} := Spec (CommRingCat.of ℂ)
abbrev Pt {X : Scheme.{0}} (f : X ⟶ S) := SchemeHomOver (𝟙 S) f
def pt {X : Scheme.{0}} (P : S ⟶ X) : X := P (IsLocalRing.closedPoint ℂ)
variable {X Y : Scheme.{0}}

theorem mem_iff (P : S ⟶ X) (U : X.Opens) : ⊤ ≤ P ⁻¹ᵁ U ↔ pt P ∈ U := by
  constructor
  · intro h; exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h x _
    have : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    subst this; exact h

theorem pt_comp (P : S ⟶ X) (φ : X ⟶ Y) : pt (P ≫ φ) = φ (pt P) := Scheme.Hom.comp_apply ..

def sectionValueHom (P : S ⟶ X) (U : X.Opens) (h : pt P ∈ U) : Γ(X, U) ⟶ CommRingCat.of ℂ :=
  P.appLE U ⊤ ((mem_iff P U).2 h) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom

open Classical in
def ev (P : S ⟶ X) (U : X.Opens) (s : Γ(X, U)) : ℂ := if h : pt P ∈ U then sectionValueHom P U h s else 0

theorem ev_eq {P : S ⟶ X} {U : X.Opens} (h : pt P ∈ U) (s : Γ(X, U)) : ev P U s = sectionValueHom P U h s :=
  dif_pos h

theorem ev_eq' {P : S ⟶ X} {U : X.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(X, U)) :
    ev P U s = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (P.appLE U ⊤ h s) := by
  rw [ev_eq ((mem_iff P U).1 h)]; rfl

theorem ev_res {P : S ⟶ X} {U V : X.Opens} (hV : V ≤ U) (h : pt P ∈ V) (s : Γ(X, U)) :
    ev P V (X.presheaf.map (homOfLE hV).op s) = ev P U s := by
  rw [ev_eq h, ev_eq (hV h), ← CommRingCat.comp_apply, sectionValueHom, sectionValueHom, Scheme.Hom.map_appLE_assoc]

theorem ev_comp (P : S ⟶ X) (φ : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    ev (P ≫ φ) U s = ev P (φ ⁻¹ᵁ U) (φ.app U s) := by
  by_cases h : pt (P ≫ φ) ∈ U
  · have h' : pt P ∈ φ ⁻¹ᵁ U := by rw [pt_comp] at h; exact h
    rw [ev_eq h, ev_eq h', ← CommRingCat.comp_apply, sectionValueHom, sectionValueHom, Scheme.Hom.comp_appLE, Category.assoc]
  · have h' : ¬ pt P ∈ φ ⁻¹ᵁ U := by rw [pt_comp] at h; exact h
    rw [ev, ev, dif_neg h, dif_neg h']

theorem ev_comp_appLE (P : S ⟶ X) (φ : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ φ ⁻¹ᵁ U)
    (h : pt P ∈ V) (s : Γ(Y, U)) : ev (P ≫ φ) U s = ev P V (φ.appLE U V e s) := by
  rw [ev_comp, Scheme.Hom.appLE, CommRingCat.comp_apply, ev_res e h]

theorem mem_basicOpen {P : S ⟶ X} {U : X.Opens} (h : pt P ∈ U) (s : Γ(X, U)) :
    pt P ∈ X.basicOpen s ↔ ev P U s ≠ 0 := by
  rw [← mem_iff, ev_eq' ((mem_iff P U).2 h), ← isUnit_iff_ne_zero]
  have h1 : S.basicOpen (P.appLE U ⊤ ((mem_iff P U).2 h) s) = P ⁻¹ᵁ X.basicOpen s := by
    rw [Scheme.basicOpen_appLE]; simp
  rw [← h1]
  generalize P.appLE U ⊤ ((mem_iff P U).2 h) s = t
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).2 t
  rw [basicOpen_eq_of_affine, Iso.inv_hom_id_apply, isUnit_iff_ne_zero]
  constructor
  · rintro h rfl
    have := h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
    simp at this
    exact this
  · intro h x _
    exact fun hx => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.2 h))

theorem eq_spec {P : S ⟶ X} {U : X.Opens} (hU : IsAffineOpen U) (h : pt P ∈ U) :
    P = Spec.map (sectionValueHom P U h) ≫ hU.fromSpec := by
  rw [sectionValueHom, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top S), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc]
  simp

def cst (f : X ⟶ S) (U : X.Opens) : CommRingCat.of ℂ ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U (le_top.trans f.preimage_top.ge)

theorem const_comp_evalHom {f : X ⟶ S} (P : Pt f) {U : X.Opens} (h : pt P.1 ∈ U) :
    cst f U ≫ sectionValueHom P.1 U h = 𝟙 _ := by
  rw [cst, sectionValueHom, Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc]
  have : ∀ (g : S ⟶ S) (e), g = 𝟙 S → g.appLE ⊤ ⊤ e = 𝟙 _ := by
    rintro _ e rfl; simp [Scheme.Hom.appLE]; exact S.presheaf.map_id _
  rw [this _ _ P.2]; simp

theorem ev_cst {f : X ⟶ S} (P : Pt f) {U : X.Opens} (h : pt P.1 ∈ U) (c : ℂ) :
    ev P.1 U (cst f U c) = c := by
  rw [ev_eq h, ← CommRingCat.comp_apply, const_comp_evalHom]; rfl

def regAt (f : X ⟶ S) (P₀ : Pt f) : Subalgebra ℂ (Pt f → ℂ) where
  carrier := {F | ∃ (U : X.Opens) (s : Γ(X, U)), pt P₀.1 ∈ U ∧ ∀ P : Pt f, pt P.1 ∈ U → F P = ev P.1 U s}
  mul_mem' := by
    rintro F G ⟨U, s, hU, hs⟩ ⟨V, t, hV, ht⟩
    refine ⟨U ⊓ V, X.presheaf.map (homOfLE inf_le_left).op s * X.presheaf.map (homOfLE inf_le_right).op t,
      ⟨hU, hV⟩, fun P h => ?_⟩
    rw [ev_eq h, map_mul, ← ev_eq h, ← ev_eq h, ev_res _ h, ev_res _ h, ← hs P h.1, ← ht P h.2]; rfl
  add_mem' := by
    rintro F G ⟨U, s, hU, hs⟩ ⟨V, t, hV, ht⟩
    refine ⟨U ⊓ V, X.presheaf.map (homOfLE inf_le_left).op s + X.presheaf.map (homOfLE inf_le_right).op t,
      ⟨hU, hV⟩, fun P h => ?_⟩
    rw [ev_eq h, map_add, ← ev_eq h, ← ev_eq h, ev_res _ h, ev_res _ h, ← hs P h.1, ← ht P h.2]; rfl
  algebraMap_mem' c := ⟨⊤, cst f ⊤ c, trivial, fun P h => (ev_cst P h c).symm⟩

variable {f : X ⟶ S} {P₀ : Pt f}
theorem reg_ev {U : X.Opens} (s : Γ(X, U)) (h : pt P₀.1 ∈ U) : (fun P : Pt f => ev P.1 U s) ∈ regAt f P₀ :=
  ⟨U, s, h, fun _ _ => rfl⟩

theorem reg_congr {F G : Pt f → ℂ} (hF : F ∈ regAt f P₀) (W : X.Opens) (h : pt P₀.1 ∈ W)
    (e : ∀ P : Pt f, pt P.1 ∈ W → G P = F P) : G ∈ regAt f P₀ := by
  obtain ⟨U, s, hU, hs⟩ := hF
  exact ⟨U ⊓ W, X.presheaf.map (homOfLE inf_le_left).op s, ⟨hU, h⟩, fun P hP => by
    rw [ev_res _ hP, e P hP.2, hs P hP.1]⟩

theorem reg_ne {F : Pt f → ℂ} (hF : F ∈ regAt f P₀) (h : F P₀ ≠ 0) :
    ∃ W : X.Opens, pt P₀.1 ∈ W ∧ ∀ P : Pt f, pt P.1 ∈ W → F P ≠ 0 := by
  obtain ⟨U, s, hU, hs⟩ := hF
  refine ⟨X.basicOpen s, (mem_basicOpen hU s).2 (hs _ hU ▸ h), fun P hP => ?_⟩
  have := X.basicOpen_le s hP
  rw [hs P this]; exact (mem_basicOpen this s).1 hP

theorem reg_inv {F : Pt f → ℂ} (hF : F ∈ regAt f P₀) (h : F P₀ ≠ 0) : F⁻¹ ∈ regAt f P₀ := by
  obtain ⟨U, s, hU, hs⟩ := hF
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s) :=
    X.toRingedSpace.isUnit_res_basicOpen s
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  refine ⟨X.basicOpen s, t, (mem_basicOpen hU s).2 (hs _ hU ▸ h), fun P hP => ?_⟩
  have hP' := X.basicOpen_le s hP
  have := congrArg (sectionValueHom P.1 _ hP) ht
  rw [map_mul, map_one, ← ev_eq hP, ← ev_eq hP] at this
  rw [ev_res (X.basicOpen_le s) hP] at this
  rw [Pi.inv_apply, hs P hP']
  exact (eq_inv_of_mul_eq_one_right this).symm

def mapPt {g : Y ⟶ S} (φ : X ⟶ Y) (h : φ ≫ g = f) (P : Pt f) : Pt g :=
  ⟨P.1 ≫ φ, by rw [Category.assoc, h, P.2]⟩

theorem reg_comp {g : Y ⟶ S} (φ : X ⟶ Y) (h : φ ≫ g = f) {F : Pt g → ℂ}
    (hF : F ∈ regAt g (mapPt φ h P₀)) : (fun P => F (mapPt φ h P)) ∈ regAt f P₀ := by
  obtain ⟨U, s, hU, hs⟩ := hF
  refine ⟨φ ⁻¹ᵁ U, φ.app U s, by simpa [mapPt, pt_comp] using hU, fun P hP => ?_⟩
  rw [← ev_comp]; exact hs _ (by simpa [mapPt, pt_comp] using hP)

theorem reg_fin {ι : Type} [Finite ι] {F : ι → Pt f → ℂ} (hF : ∀ i, F i ∈ regAt f P₀) (W : X.Opens)
    (hW : pt P₀.1 ∈ W) : ∃ (U : X.Opens) (s : ι → Γ(X, U)), IsAffineOpen U ∧ U ≤ W ∧ pt P₀.1 ∈ U ∧
      ∀ P : Pt f, pt P.1 ∈ U → ∀ i, F i P = ev P.1 U (s i) := by
  choose U s hU hs using hF
  have ho : IsOpen ((W : Set X) ∩ ⋂ i, (U i : Set X)) :=
    W.2.inter (isOpen_iInter_of_finite fun i => (U i).2)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_inter hW (Set.mem_iInter.2 hU)) ho
  have hVU : ∀ i, V ≤ U i := fun i x hx => Set.mem_iInter.1 (hle hx).2 i
  exact ⟨V, fun i => X.presheaf.map (homOfLE (hVU i)).op (s i), hV, fun x hx => (hle hx).1, hxV,
    fun P hP i => by rw [ev_res _ hP, hs i P (hVU i hP)]⟩

theorem exists_pt [LocallyOfFiniteType f] (x : X) (hx : IsClosed {x}) : ∃ P : Pt f, pt P.1 = x :=
  ⟨⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx⟩, pointOfClosedPoint_apply ..⟩

theorem exists_pt_mem [LocallyOfFiniteType f] {Z : Set X} (hZ : IsLocallyClosed Z) (h : Z.Nonempty) :
    ∃ P : Pt f, pt P.1 ∈ Z := by
  have := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints h hZ
  obtain ⟨P, rfl⟩ := exists_pt (f := f) x hc
  exact ⟨P, hx⟩

theorem hom_ext [LocallyOfFiniteType f] [IsReduced X] (g : Y ⟶ S) [IsSeparated g] [LocallyOfFiniteType g]
    {φ ψ : X ⟶ Y} (hφ : φ ≫ g = f) (hψ : ψ ≫ g = f) (h : ∀ P : Pt f, P.1 ≫ φ = P.1 ≫ ψ) : φ = ψ := by
  have : LocallyOfFiniteType (φ ≫ g) := hφ ▸ ‹_›
  refine ext_of_apply_eq g Set.univ isOpen_univ.isLocallyClosed dense_univ (fun x _ hx => ?_)
    (hφ.trans hψ.symm)
  obtain ⟨P, rfl⟩ := exists_pt (f := f) x hx
  rw [← pt_comp, ← pt_comp, h]
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra MvPolynomial HomogeneousLocalization
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev HomogeneousGrading (M : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℂ
abbrev PS (M : ℕ) : Scheme.{0} := Proj (HomogeneousGrading M)
abbrev DD {M : ℕ} (i : Fin (M + 1)) : (PS M).Opens := Proj.basicOpen (HomogeneousGrading M) (X i)
abbrev HomogeneousAwayRing {M : ℕ} (i : Fin (M + 1)) := Away (HomogeneousGrading M) (X i : MvPolynomial (Fin (M + 1)) ℂ)
abbrev aι {M : ℕ} (i : Fin (M + 1)) : Spec (.of (HomogeneousAwayRing i)) ⟶ PS M :=
  Proj.awayι (HomogeneousGrading M) (X i) (ProjSpace.X_mem_one ℂ M i) one_pos
abbrev rat {M : ℕ} (i j : Fin (M + 1)) : Γ(PS M, DD i) :=
  Proj.awayToSection (HomogeneousGrading M) (X i) (ProjSpace.ratio ℂ M i j)
variable {M : ℕ}

theorem isAffineOpen_DD₂ (i : Fin (M + 1)) : IsAffineOpen (DD i) :=
  Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ M i) one_pos

theorem exists_mem_standardOpen (x : PS M) : ∃ i, x ∈ DD i :=
  TopologicalSpace.Opens.mem_iSup.1 ((Proj.iSup_basicOpen_eq_top (HomogeneousGrading M) _
    (ProjSpace.irrelevant_le_span_X ℂ M)).ge (Set.mem_univ x))

theorem spec_away (i : Fin (M + 1)) :
    Spec.map (Proj.awayToSection (HomogeneousGrading M) (X i)) ≫ aι i = (isAffineOpen_DD₂ i).fromSpec := by
  rw [← cancel_epi (isAffineOpen_DD₂ i).isoSpec.hom, IsAffineOpen.isoSpec_hom_fromSpec, ← Category.assoc]
  exact (Proj.basicOpenIsoSpec (HomogeneousGrading M) (X i) (ProjSpace.X_mem_one ℂ M i) one_pos).hom_inv_id_assoc _

variable {B : Type} [CommRing B] [Algebra ℂ B]
def awayCoordinateLift (a : Fin (M + 1) → B) (i : Fin (M + 1)) (h : IsUnit (a i)) :
    Localization.Away (X i : MvPolynomial (Fin (M + 1)) ℂ) →+* B :=
  IsLocalization.Away.lift (X i : MvPolynomial (Fin (M + 1)) ℂ) (g := (aeval (R := ℂ) a).toRingHom)
    (by simpa using h)

theorem awayCoordinateLift_algebraMap (a : Fin (M + 1) → B) (i) (h : IsUnit (a i)) (F : MvPolynomial (Fin (M + 1)) ℂ) :
    awayCoordinateLift a i h (algebraMap _ _ F) = aeval a F := IsLocalization.Away.lift_eq ..

def awayEval (a : Fin (M + 1) → B) (i : Fin (M + 1)) (h : IsUnit (a i)) : HomogeneousAwayRing i →ₐ[ℂ] B where
  toRingHom := (awayCoordinateLift a i h).comp (algebraMap _ _)
  commutes' r := by
    change awayCoordinateLift a i h (algebraMap ℂ (HomogeneousAwayRing i) r).val = _
    rw [ProjSpace.val_algebraMap, awayCoordinateLift_algebraMap]; simp

theorem awayEval_mk (a : Fin (M + 1) → B) (i) (h : IsUnit (a i)) (d : ℕ) (F) (hF) :
    awayEval a i h (Away.mk (HomogeneousGrading M) (ProjSpace.X_mem_one ℂ M i) d F hF) * a i ^ d = aeval a F := by
  change awayCoordinateLift a i h (Away.mk (HomogeneousGrading M) (ProjSpace.X_mem_one ℂ M i) d F hF).val * _ = _
  have : a i ^ d = awayCoordinateLift a i h (algebraMap _ _ (X i ^ d : MvPolynomial (Fin (M + 1)) ℂ)) := by
    rw [awayCoordinateLift_algebraMap]; simp
  rw [this, ← map_mul, Away.val_mk, Localization.mk_eq_mk']
  erw [IsLocalization.mk'_spec]
  rw [awayCoordinateLift_algebraMap]

theorem awayEval_ratio (a : Fin (M + 1) → B) (i) (h : IsUnit (a i)) (l) :
    awayEval a i h (ProjSpace.ratio ℂ M i l) * a i = a l := by
  have := awayEval_mk a i h 1 (X l) (by simpa using ProjSpace.X_mem_one ℂ M l)
  rwa [pow_one, aeval_X] at this

theorem homogeneousAwayRing_algHom_ext {i : Fin (M + 1)} {φ ψ : HomogeneousAwayRing i →ₐ[ℂ] B}
    (h : ∀ l, φ (ProjSpace.ratio ℂ M i l) = ψ (ProjSpace.ratio ℂ M i l)) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio ℂ M i) (by rintro _ ⟨l, rfl⟩; exact h l)

def pmap (a : Fin (M + 1) → B) (i : Fin (M + 1)) (h : IsUnit (a i)) : Spec (.of B) ⟶ PS M :=
  Spec.map (CommRingCat.ofHom (awayEval a i h).toRingHom) ≫ aι i

theorem pmap_π (a : Fin (M + 1) → B) (i) (h : IsUnit (a i)) :
    pmap a i h ≫ ProjSpace.π ℂ M = Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
  rw [pmap, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
  congr 1; ext r : 2; exact (awayEval a i h).commutes r

open Classical in
def ppt (x : Fin (M + 1) → ℂ) : S ⟶ PS M :=
  if h : ∃ i, x i ≠ 0 then pmap x h.choose h.choose_spec.isUnit else pmap (fun _ => 1) 0 isUnit_one

theorem projPoint_eq_pmap {x : Fin (M + 1) → ℂ} {i} (h : x i ≠ 0) : ppt x = pmap x i h.isUnit := by
  rw [ppt, dif_pos ⟨i, h⟩]
  exact ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq ℂ M ℂ x _ _
    (Exists.choose_spec (⟨i, h⟩ : ∃ i, x i ≠ 0)).isUnit h.isUnit _ _ (awayEval_ratio _ _ _) (awayEval_ratio _ _ _)

theorem projPoint_comp_structureMap (x : Fin (M + 1) → ℂ) : ppt x ≫ ProjSpace.π ℂ M = 𝟙 S := by
  unfold ppt; split_ifs <;> rw [pmap_π] <;> exact Spec.map_id _

theorem spec_pmap (a : Fin (M + 1) → B) (i) (h : IsUnit (a i)) (χ : B →ₐ[ℂ] ℂ) :
    Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ pmap a i h = ppt (fun l => χ (a l)) := by
  have h' : χ (a i) ≠ 0 := (h.map χ).ne_zero
  rw [projPoint_eq_pmap (i := i) h', pmap, pmap, ← Spec.map_comp_assoc]
  have : χ.comp (awayEval a i h) = awayEval (fun l => χ (a l)) i h'.isUnit := homogeneousAwayRing_algHom_ext fun l => by
    apply mul_right_cancel₀ h'
    rw [AlgHom.comp_apply, ← map_mul, awayEval_ratio]
    exact (awayEval_ratio (fun l => χ (a l)) i _ l).symm
  rw [← this]; rfl

theorem projPoint_const_mul {x : Fin (M + 1) → ℂ} {i} (h : x i ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    ppt (fun l => c * x l) = ppt x := by
  have h' : (fun l => c * x l) i ≠ 0 := mul_ne_zero hc h
  rw [projPoint_eq_pmap h, projPoint_eq_pmap h', pmap, pmap]
  have : awayEval (fun l => c * x l) i h'.isUnit = awayEval x i h.isUnit := homogeneousAwayRing_algHom_ext fun l => by
    apply mul_right_cancel₀ h'
    rw [awayEval_ratio]
    simp only [← awayEval_ratio x i h.isUnit l]; ring
  rw [this]

theorem projPoint_mem_basicOpen_iff {x : Fin (M + 1) → ℂ} {i} (h : x i ≠ 0) {F : MvPolynomial (Fin (M + 1)) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : 0 < d) : pt (ppt x) ∈ Proj.basicOpen (HomogeneousGrading M) F ↔ eval x F ≠ 0 := by
  have hF' : F ∈ HomogeneousGrading M d := hF
  rw [projPoint_eq_pmap h, pmap, pt_comp, ← Scheme.Hom.mem_preimage, Proj.awayι_preimage_basicOpen _ _ _ hF' hd]
  have := awayEval_mk x i h.isUnit d (F ^ 1) (by simpa using hF')
  rw [show eval x F = aeval x (F ^ 1) by rw [pow_one]; rfl, ← this, mul_ne_zero_iff_right (pow_ne_zero _ h), ← isUnit_iff_ne_zero]
  change ¬ (awayEval x i h.isUnit _ ∈ IsLocalRing.maximalIdeal ℂ) ↔ _
  rw [IsLocalRing.notMem_maximalIdeal]

theorem pt_ppt_mem_DD_iff {x : Fin (M + 1) → ℂ} {i} (h : x i ≠ 0) (j) : pt (ppt x) ∈ DD j ↔ x j ≠ 0 := by
  rw [projPoint_mem_basicOpen_iff h (isHomogeneous_X ℂ j) one_pos, eval_X]

theorem eq_away {P : S ⟶ PS M} {i} (h : pt P ∈ DD i) :
    P = Spec.map (Proj.awayToSection (HomogeneousGrading M) (X i) ≫ sectionValueHom P _ h) ≫ aι i := by
  conv_lhs => rw [eq_spec (isAffineOpen_DD₂ i) h]
  have : IsIso (Proj.awayToSection (HomogeneousGrading M) (X i)) :=
    (Proj.basicOpenIsoAway (HomogeneousGrading M) (X i) (ProjSpace.X_mem_one ℂ M i) one_pos).isIso_hom
  rw [Spec.map_comp, Category.assoc, spec_away]

theorem ev_projPoint_awayToSection {x : Fin (M + 1) → ℂ} {i} (h : x i ≠ 0) (z : HomogeneousAwayRing i) :
    ev (ppt x) (DD i) (Proj.awayToSection (HomogeneousGrading M) (X i) z) = awayEval x i h.isUnit z := by
  have h1 := (pt_ppt_mem_DD_iff h i).2 h
  have := (eq_away h1).symm.trans (projPoint_eq_pmap h)
  rw [pmap, cancel_mono, Spec.map_injective.eq_iff] at this
  rw [ev_eq h1, ← CommRingCat.comp_apply, this]; rfl

theorem ev_rat {x : Fin (M + 1) → ℂ} {i} (h : x i ≠ 0) (j) : ev (ppt x) (DD i) (rat i j) = x j / x i := by
  rw [ev_projPoint_awayToSection h, eq_div_iff h, awayEval_ratio]

theorem eq_projPoint_ev_ratio {P : S ⟶ PS M} (hP : P ≫ ProjSpace.π ℂ M = 𝟙 S) {i} (h : pt P ∈ DD i) :
    ev P (DD i) (rat i i) = 1 ∧ P = ppt (fun l => ev P (DD i) (rat i l)) := by
  have h1 : ev P (DD i) (rat i i) = 1 := by rw [ev_eq h, rat, ProjSpace.ratio_self, map_one, map_one]
  refine ⟨h1, ?_⟩
  have h2 : (fun l => ev P (DD i) (rat i l)) i ≠ 0 := by simp [h1]
  have h3 := hP
  rw [eq_away h, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ← Spec.map_id,
    Spec.map_injective.eq_iff] at h3
  let ψ : HomogeneousAwayRing i →ₐ[ℂ] ℂ := ⟨(Proj.awayToSection (HomogeneousGrading M) (X i) ≫ sectionValueHom P _ h).hom, fun r => congr($h3 r)⟩
  have : awayEval (fun l => ev P (DD i) (rat i l)) i h2.isUnit = ψ := homogeneousAwayRing_algHom_ext fun l => by
    have := awayEval_ratio (fun l => ev P (DD i) (rat i l)) i h2.isUnit l
    simp only [h1, mul_one] at this
    rw [this, ev_eq h]; rfl
  rw [projPoint_eq_pmap h2, pmap, this]
  exact eq_away h

theorem exists_eq_mul_of_projPoint_eq {x y : Fin (M + 1) → ℂ} {i j} (hx : x i ≠ 0) (hy : y j ≠ 0) (h : ppt x = ppt y) :
    ∃ c, ∀ l, x l = c * y l := by
  have hy' : y i ≠ 0 := (pt_ppt_mem_DD_iff hy i).1 (h ▸ (pt_ppt_mem_DD_iff hx i).2 hx)
  refine ⟨x i / y i, fun l => ?_⟩
  have := ev_rat hx l
  rw [h, ev_rat hy'] at this
  field_simp at this ⊢
  linear_combination -this
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra MvPolynomial Limits
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {M : ℕ} {X : Scheme.{0}} {f : X ⟶ S}

theorem local_hom (φ : Pt f → (S ⟶ PS M)) (P₀ : Pt f) (F : Fin (M + 1) → Pt f → ℂ)
    (hF : ∀ l, F l ∈ regAt f P₀) (i) (hi : F i P₀ ≠ 0) (W : X.Opens) (hW : pt P₀.1 ∈ W)
    (hφ : ∀ P : Pt f, pt P.1 ∈ W → φ P = ppt (fun l => F l P)) :
    ∃ (U : X.Opens) (Φ : U.toScheme ⟶ PS M), pt P₀.1 ∈ U ∧ Φ ≫ ProjSpace.π ℂ M = U.ι ≫ f ∧
      ∀ Q : Pt (U.ι ≫ f), Q.1 ≫ Φ = φ (mapPt U.ι rfl Q) := by
  obtain ⟨U, s, hU, hUW, h0, hs⟩ := reg_fin hF W hW
  have hle := X.basicOpen_le (s i)
  have hV := hU.basicOpen (s i)
  have hu : IsUnit (X.presheaf.map (homOfLE hle).op (s i)) := X.toRingedSpace.isUnit_res_basicOpen _
  have h1 : pt P₀.1 ∈ X.basicOpen (s i) := (mem_basicOpen h0 _).2 (hs _ h0 i ▸ hi)
  generalize X.basicOpen (s i) = V at *
  let : Algebra ℂ Γ(X, V) := (cst f V).hom.toAlgebra
  let a : Fin (M + 1) → Γ(X, V) := fun l => X.presheaf.map (homOfLE hle).op (s l)
  refine ⟨V, hV.isoSpec.hom ≫ pmap a i hu, h1, ?_, fun Q => ?_⟩
  · rw [Category.assoc, pmap_π, ← hV.isoSpec_hom_fromSpec, Category.assoc,
      ← Category.id_comp f]
    congr 1
    change Spec.map (cst f V) = _
    have := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top S) hV (le_top.trans f.preimage_top.ge)
    rw [Category.id_comp, ← this, cst, Spec.map_comp, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  · have hQ : pt (mapPt V.ι rfl Q : Pt f).1 ∈ V := by
      change pt (Q.1 ≫ V.ι) ∈ V
      rw [pt_comp]; exact (pt Q.1).2
    have h2 : Q.1 ≫ hV.isoSpec.hom = Spec.map (sectionValueHom _ V hQ) := by
      rw [← cancel_mono hV.fromSpec, ← eq_spec hV hQ, Category.assoc, hV.isoSpec_hom_fromSpec]; rfl
    let χ : Γ(X, V) →ₐ[ℂ] ℂ := ⟨(sectionValueHom _ V hQ).hom, fun r => congr($(const_comp_evalHom _ hQ) r)⟩
    rw [← Category.assoc, h2, hφ _ (hUW (hle hQ))]
    refine (spec_pmap a i hu χ).trans ?_
    congr 1; funext l
    rw [hs _ (hle hQ), ← ev_res hle hQ, ev_eq hQ]; rfl

theorem glue_hom [LocallyOfFiniteType f] [IsReduced X] {Y : Scheme.{0}} (g : Y ⟶ S) [IsSeparated g]
    [LocallyOfFiniteType g] (φ : Pt f → (S ⟶ Y))
    (h : ∀ P₀ : Pt f, ∃ (U : X.Opens) (Φ : U.toScheme ⟶ Y), pt P₀.1 ∈ U ∧ Φ ≫ g = U.ι ≫ f ∧
      ∀ Q : Pt (U.ι ≫ f), Q.1 ≫ Φ = φ (mapPt U.ι rfl Q)) :
    ∃ Φ : X ⟶ Y, Φ ≫ g = f ∧ ∀ P : Pt f, P.1 ≫ Φ = φ P := by
  choose U Φ h0 h1 h2 using h
  have hc : TopologicalSpace.IsOpenCover U := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x _
    by_contra hx
    obtain ⟨P, hP⟩ := exists_pt_mem (f := f) (iSup U).2.isClosed_compl.isLocallyClosed ⟨x, hx⟩
    exact hP (le_iSup U P (h0 P))
  let 𝒰 := X.openCoverOfIsOpenCover U hc
  have hg : ∀ x y : Pt f, pullback.fst (U x).ι (U y).ι ≫ Φ x = pullback.snd (U x).ι (U y).ι ≫ Φ y := by
    intro x y
    have : IsReduced (pullback (U x).ι (U y).ι) :=
      isReduced_of_isOpenImmersion (pullback.fst (U x).ι (U y).ι ≫ (U x).ι)
    refine hom_ext (f := pullback.fst (U x).ι (U y).ι ≫ (U x).ι ≫ f) g (by rw [Category.assoc, h1])
      (by rw [Category.assoc, h1, pullback.condition_assoc]) fun P => ?_
    rw [← Category.assoc P.1, ← Category.assoc P.1]
    refine (h2 x (mapPt _ rfl P)).trans (Eq.trans ?_
      (h2 y (mapPt _ (pullback.condition_assoc _).symm P)).symm)
    congr 1
    exact Subtype.ext (by simp [mapPt, pullback.condition])
  have hι : ∀ x : Pt f, (U x).ι ≫ 𝒰.glueMorphisms Φ hg = Φ x := 𝒰.ι_glueMorphisms Φ hg
  generalize 𝒰.glueMorphisms Φ hg = Ψ at hι
  refine ⟨Ψ, 𝒰.hom_ext _ _ fun x : Pt f => ?_, fun P => ?_⟩
  · change (U x).ι ≫ Ψ ≫ g = (U x).ι ≫ f
    rw [← Category.assoc, hι, h1]
  · have hr : Set.range P.1 ⊆ Set.range (U P).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (mem_iff P.1 _).2 (h0 P) (Set.mem_univ x)
    have e := IsOpenImmersion.lift_fac (U P).ι P.1 hr
    have := h2 P ⟨IsOpenImmersion.lift (U P).ι P.1 hr, by rw [← Category.assoc, e, P.2]⟩
    refine Eq.trans ?_ (this.trans (congrArg φ (Subtype.ext e)))
    rw [← hι P, ← Category.assoc]
    congr 1; exact e.symm

theorem proj_hom [LocallyOfFiniteType f] [IsReduced X] (φ : Pt f → (S ⟶ PS M))
    (h : ∀ P₀ : Pt f, ∃ (F : Fin (M + 1) → Pt f → ℂ) (i : Fin (M + 1)) (W : X.Opens),
      (∀ l, F l ∈ regAt f P₀) ∧ F i P₀ ≠ 0 ∧ pt P₀.1 ∈ W ∧
      ∀ P : Pt f, pt P.1 ∈ W → φ P = ppt (fun l => F l P)) :
    ∃ Φ : X ⟶ PS M, Φ ≫ ProjSpace.π ℂ M = f ∧ ∀ P : Pt f, P.1 ≫ Φ = φ P :=
  glue_hom (ProjSpace.π ℂ M) φ fun P₀ => by
    obtain ⟨F, i, W, a, b, c, d⟩ := h P₀
    exact local_hom φ P₀ F a i b W c d

theorem ker_eq_van {Y : Scheme.{0}} [IsReduced X] (Φ : X ⟶ Y) :
    Φ.ker = Scheme.IdealSheafData.vanishingIdeal (.closure (Set.range Φ)) := by
  have := Scheme.IdealSheafData.map_vanishingIdeal Φ ⊤
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at this
  simpa using this

theorem lift_hom [LocallyOfFiniteType f] [IsReduced X] {A Y : Scheme.{0}} [IsReduced A] (ι : A ⟶ Y)
    [IsClosedImmersion ι] (Φ : X ⟶ Y) (h : ∀ P : Pt f, Φ (pt P.1) ∈ Set.range ι) :
    ∃ Ψ : X ⟶ A, Ψ ≫ ι = Φ := by
  refine ⟨IsClosedImmersion.lift ι Φ ?_, IsClosedImmersion.lift_fac ..⟩
  rw [ker_eq_van, ker_eq_van]
  refine Scheme.IdealSheafData.vanishingIdeal_antimono (closure_mono ?_)
  rintro _ ⟨x, rfl⟩
  by_contra hx
  obtain ⟨P, hP⟩ := exists_pt_mem (f := f) (Z := Φ ⁻¹' (Set.range ι)ᶜ)
    (ι.isClosedEmbedding.isClosed_range.isOpen_compl.preimage Φ.continuous).isLocallyClosed ⟨x, hx⟩
  exact hP (h P)

theorem isReduced_van {Y : Scheme.{0}} (Z : TopologicalSpace.Closeds Y) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := 
  (Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker Z).1
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra MvPolynomial Limits Scheme.Modules
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {M : ℕ} {X : Scheme.{0}} {f : X ⟶ S}

abbrev rs {N : X.Modules} (V : X.Opens) (s : Γ(N, ⊤)) : Γ(N, V) :=
  N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s

theorem map_restrictGlobalSection {N : X.Modules} {U V : X.Opens} (h : V ≤ U) (s : Γ(N, ⊤)) :
    N.presheaf.map (homOfLE h).op (rs U s) = rs V s := by
  rw [rs, rs, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

theorem app_restrictGlobalSection {N N' : X.Modules} (α : N ⟶ N') (V : X.Opens) (s : Γ(N, ⊤)) :
    α.app V (rs V s) = rs V (α.app ⊤ s) :=
  congr($(α.mapPresheaf.naturality (homOfLE (le_top : V ≤ ⊤)).op) s)

theorem ratio_smul_restrictGlobalSection {N : X.Modules} (𝔓 : N.ProjPresentation f M) (i j) (V : X.Opens)
    (h : V ≤ 𝔓.toProj ⁻¹ᵁ DD i) :
    𝔓.toProj.appLE (DD i) V h (rat i j) • rs V (𝔓.σ i) = rs V (𝔓.σ j) := by
  have := congrArg (N.presheaf.map (homOfLE h).op) (𝔓.app_ratio_smul i j)
  rw [Scheme.Modules.map_smul] at this
  exact (congrArg _ (map_restrictGlobalSection h _).symm).trans (this.trans (map_restrictGlobalSection h _))

theorem exists_pres (φ : X ⟶ PS M) (h : φ ≫ ProjSpace.π ℂ M = f) :
    ∃ (L : X.Modules) (𝔓 : L.ProjPresentation f M), 𝔓.toProj = φ ∧ IsInvertible L := by
  subst h
  obtain ⟨L, 𝔓, h1, h2⟩ := ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial φ
  exact ⟨L, 𝔓, h1, ⟨h2⟩⟩

theorem pull_pres {N : X.Modules} (𝔓 : N.ProjPresentation f M) {X' : Scheme.{0}} {f' : X' ⟶ S}
    (p : X' ⟶ X) (h : p ≫ f = f') : ∃ 𝔔 : ((Scheme.Modules.pullback p).obj N).ProjPresentation f' M,
      (∀ i, 𝔔.σ i = pullbackLocalSection p (𝔓.σ i)) ∧ 𝔔.toProj = p ≫ 𝔓.toProj := by
  subst h
  exact 𝔓.exists_projPresentation_pullback_sigma_eq_toProj_eq p

theorem sub_pres [LocallyOfFiniteType f] [IsReduced X] {N N' : X.Modules} {M' : ℕ}
    (𝔓 : N.ProjPresentation f M') (𝔔 : N'.ProjPresentation f M) (κ : Fin (M + 1) → Fin (M' + 1))
    (h : ∀ P : Pt f, ∃ y : Fin (M' + 1) → ℂ, (∃ i, y (κ i) ≠ 0) ∧ P.1 ≫ 𝔓.toProj = ppt y ∧
      P.1 ≫ 𝔔.toProj = ppt fun l => y (κ l)) :
    ∃ α : N ≅ N', ∀ i, α.hom.app ⊤ (𝔓.σ (κ i)) = 𝔔.σ i := by
  have hm : ∀ (P : Pt f) (y : Fin (M' + 1) → ℂ) (i), y i ≠ 0 → P.1 ≫ 𝔓.toProj = ppt y →
      pt P.1 ∈ 𝔓.toProj ⁻¹ᵁ DD i := fun P y i hi e => by
    rw [Scheme.Hom.mem_preimage, ← pt_comp, e]; exact (pt_ppt_mem_DD_iff hi i).2 hi
  obtain ⟨𝔎, h1, h2⟩ := exists_projPresentation_of_iSup_eq_top f N M (fun i => 𝔓.σ (κ i))
    (fun i => 𝔓.toProj ⁻¹ᵁ DD (κ i)) (by
      rw [eq_top_iff]
      intro x _
      by_contra hx
      obtain ⟨P, hP⟩ := exists_pt_mem (f := f)
        (iSup fun i => 𝔓.toProj ⁻¹ᵁ DD (κ i)).2.isClosed_compl.isLocallyClosed ⟨x, hx⟩
      obtain ⟨y, ⟨i, hi⟩, e, -⟩ := h P
      exact hP (le_iSup (fun i => 𝔓.toProj ⁻¹ᵁ DD (κ i)) i (hm P y _ hi e)))
    (fun i V hV => 𝔓.frame (κ i) V hV)
  have h3 : 𝔎.toProj = 𝔔.toProj := hom_ext (ProjSpace.π ℂ M) 𝔎.toProj_π 𝔔.toProj_π fun P => by
    obtain ⟨y, ⟨i, hi⟩, e, e'⟩ := h P
    have hP := hm P y _ hi e
    have hP' : pt (P.1 ≫ 𝔎.toProj) ∈ DD i := by rw [pt_comp]; exact h2 i hP
    rw [(eq_projPoint_ev_ratio (by rw [Category.assoc, 𝔎.toProj_π, P.2]) hP').2, e',
      ← projPoint_const_mul (x := fun l => y (κ l)) hi (inv_ne_zero hi)]
    congr 1; funext l
    have h4 := ratio_smul_restrictGlobalSection 𝔎 i l _ (h2 i)
    rw [h1] at h4
    have h5 := (𝔓.frame (κ i) _ le_rfl).1 (h4.trans (ratio_smul_restrictGlobalSection 𝔓 (κ i) (κ l) _ le_rfl).symm)
    rw [ev_comp_appLE _ _ _ _ (h2 i) hP, h5, ← ev_comp_appLE _ _ _ _ _ hP, e, ev_rat hi, div_eq_inv_mul]
  obtain ⟨α, hα⟩ := 𝔎.exists_iso_forall_app_eq_of_toProj_eq 𝔔 h3
  exact ⟨α, fun i => by rw [← hα, h1]⟩

theorem congr_app {g g' : X ⟶ X} (h : g' = g) (N : X.Modules) (s : Γ(N, ⊤)) :
    ((pullbackCongr h).hom.app N).app ⊤ (pullbackLocalSection g' s) = pullbackLocalSection g s := by
  subst h; rfl

theorem transport_app {T g : X ⟶ X} (h : T ≫ g = g) (N : X.Modules) (s : Γ(N, ⊤)) :
    (RiemannForm.transportIso h N).hom.app ⊤ (pullbackLocalSection T (pullbackLocalSection g s)) =
      pullbackLocalSection g s :=
  (congrArg (((pullbackCongr h).hom.app N).app ⊤)
    (pullbackComp_hom_app_pullbackLocalSection T g N ⊤ s)).trans (congr_app h N s)

theorem inv_app {N N' : X.Modules} (α : N ≅ N') {U : X.Opens} {s : Γ(N, U)} {t : Γ(N', U)}
    (h : α.hom.app U s = t) : α.inv.app U t = s := by
  rw [← h, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, α.hom_inv_id]; rfl

theorem scalar_val {N : X.Modules} (T : X ⟶ X) (tr : (Scheme.Modules.pullback T).obj N ⟶ N)
    (a s : Γ(N, ⊤)) (c : Γ(X, ⊤)) (ha : tr.app ⊤ (pullbackLocalSection T a) = a)
    (hs : tr.app ⊤ (pullbackLocalSection T s) = c • s) (U : X.Opens) (r : Γ(X, U))
    (hr : r • rs U a = rs U s)
    (hi : ∀ V ≤ U, Function.Injective fun g : Γ(X, V) => g • rs V a)
    (P : S ⟶ X) (h1 : pt P ∈ U) (h2 : pt (P ≫ T) ∈ U) :
    ev (P ≫ T) U r = ev P ⊤ c * ev P U r := by
  have h2' : pt P ∈ T ⁻¹ᵁ U := by rwa [pt_comp] at h2
  have e0 : ∀ x : Γ(N, ⊤), pullbackLocalSection T (rs U x) = rs (T ⁻¹ᵁ U) (pullbackLocalSection T x) :=
    fun x => (map_homOfLE_pullbackLocalSection T le_top x).symm
  have e1 := congrArg (fun x => tr.app (T ⁻¹ᵁ U) (pullbackLocalSection T x)) hr
  simp only [pullbackLocalSection_smul, e0, Scheme.Modules.Hom.app_smul] at e1
  erw [app_restrictGlobalSection, app_restrictGlobalSection, ha, hs] at e1
  have e2 := congrArg (N.presheaf.map (homOfLE (inf_le_right : U ⊓ T ⁻¹ᵁ U ≤ _)).op) e1
  have e3 := congrArg (N.presheaf.map (homOfLE (inf_le_left : U ⊓ T ⁻¹ᵁ U ≤ _)).op) hr
  rw [Scheme.Modules.map_smul, map_restrictGlobalSection, map_restrictGlobalSection] at e2 e3
  rw [rs, rs, Scheme.Modules.map_smul, ← rs, ← rs, ← e3, smul_smul] at e2
  have hV : pt P ∈ U ⊓ T ⁻¹ᵁ U := ⟨h1, h2'⟩
  have e4 := congrArg (sectionValueHom P _ hV) (hi _ inf_le_left e2)
  rw [map_mul, ← ev_eq hV, ← ev_eq hV, ← ev_eq hV, ev_res _ hV, ev_res _ hV, ev_res _ hV] at e4
  rw [ev_comp, e4]
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra MvPolynomial Limits
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

structure ProjectiveThetaModel {V : Type} {M : ℕ} (θ : Fin (M + 1) → V → ℂ) where
  A : Scheme.{0}
  ι : A ⟶ PS M
  f : A ⟶ S
  hf : ι ≫ ProjSpace.π ℂ M = f
  cl : IsClosedImmersion ι
  red : IsReduced A
  p : V → Pt f
  surj : Function.Surjective p
  hp : ∀ v, (p v).1 ≫ ι = ppt (fun l => θ l v)
  thetaBasePointFree₂ : ∀ v, ∃ i, θ i v ≠ 0
attribute [instance] ProjectiveThetaModel.cl ProjectiveThetaModel.red

variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} {m M : ℕ}

theorem nonempty_Mdl_of_thetaEmb {θ : Fin (M + 1) → (Fin g → ℂ) → ℂ} (h : ThetaEmb Λ E m M θ) : Nonempty (ProjectiveThetaModel θ) := by
  let Z : TopologicalSpace.Closeds (PS M) := .closure (Set.range fun v => pt (ppt fun l => θ l v))
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hr : Set.range I.subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have := isReduced_van Z
  have h1 : ∀ v, ∃ Ψ : S ⟶ I.subscheme, Ψ ≫ I.subschemeι = ppt fun l => θ l v := fun v =>
    lift_hom (f := 𝟙 S) _ _ fun P => by
      rw [hr, show pt P.1 = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
      exact subset_closure ⟨v, rfl⟩
  choose p hp using h1
  refine ⟨⟨I.subscheme, I.subschemeι, _, rfl, inferInstance, this,
    fun v => ⟨p v, by rw [← Category.assoc, hp, projPoint_comp_structureMap]⟩, fun P => ?_, hp, h.basePointFree₃⟩⟩
  obtain ⟨i, hi⟩ := exists_mem_standardOpen (pt (P.1 ≫ I.subschemeι))
  obtain ⟨h1, h2⟩ := eq_projPoint_ev_ratio (by rw [Category.assoc]; exact P.2) hi
  generalize hx : (fun l => ev (P.1 ≫ I.subschemeι) (DD i) (rat i l)) = x at h2
  have hxi : x i ≠ 0 := by rw [← hx]; simp [h1]
  obtain ⟨v, c, hv⟩ := h.onto x (fun e => hxi (congrFun e i)) fun j F hF h0 => by
    by_contra hne
    have hF' : (X i * F).IsHomogeneous (1 + j) := (isHomogeneous_X ℂ i).mul hF
    have hm := (projPoint_mem_basicOpen_iff hxi hF' (by omega)).2 (by simp [hxi, hne])
    have hz : pt (ppt x) ∈ closure (Set.range fun v => pt (ppt fun l => θ l v)) := by
      rw [← h2, pt_comp]; exact hr.le ⟨_, rfl⟩
    obtain ⟨_, hy, w, rfl⟩ := mem_closure_iff.1 hz _ (Proj.basicOpen (HomogeneousGrading M) (X i * F)).2 hm
    obtain ⟨k, hk⟩ := h.basePointFree₃ w
    exact (projPoint_mem_basicOpen_iff (x := fun l => θ l w) hk hF' (by omega)).1 hy (by simp [h0])
  refine ⟨v, Subtype.ext ?_⟩
  rw [← cancel_mono I.subschemeι, hp, h2, funext hv]
  rw [hv i] at hxi
  exact (projPoint_const_mul (x := fun l => θ l v) (right_ne_zero_of_mul hxi) (left_ne_zero_of_mul hxi)).symm

theorem aeval_fun {σ W : Type} (G : σ → W → ℂ) (F : MvPolynomial σ ℂ) (w : W) :
    aeval G F w = eval (fun l => G l w) F := by
  induction F using MvPolynomial.induction_on <;> simp [*]

theorem eval_div {j} {F : MvPolynomial (Fin (M + 1)) ℂ} (hF : F.IsHomogeneous j) (x : Fin (M + 1) → ℂ)
    (c : ℂ) : eval (fun l => x l / c) F = eval x F / c ^ j := by
  rw [eval_eq', eval_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ l, d l = j := by
    rw [← hF (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, this, mul_div_assoc]

namespace ProjectiveThetaModel
section
variable {V : Type} {θ : Fin (M + 1) → V → ℂ} (D : ProjectiveThetaModel θ)
instance : IsProper D.f := D.hf ▸ inferInstance
def rep (P : Pt D.f) : V := (D.surj P).choose
theorem p_rep (P : Pt D.f) : D.p (D.rep P) = P := (D.surj P).choose_spec

theorem mem_chart (v) (i) : pt (D.p v).1 ∈ D.ι ⁻¹ᵁ DD i ↔ θ i v ≠ 0 := by
  obtain ⟨k, hk⟩ := D.thetaBasePointFree₂ v
  rw [Scheme.Hom.mem_preimage, ← pt_comp, D.hp, pt_ppt_mem_DD_iff (x := fun l => θ l v) hk]

theorem ev_chart {v i} (h : θ i v ≠ 0) (l) :
    ev (D.p v).1 (D.ι ⁻¹ᵁ DD i) (D.ι.app _ (rat i l)) = θ l v / θ i v := by
  rw [← ev_comp, D.hp, ev_rat (x := fun l => θ l v) h]

theorem ne_rep {P : Pt D.f} {i} : θ i (D.rep P) ≠ 0 ↔ pt P.1 ∈ D.ι ⁻¹ᵁ DD i := by
  rw [← D.mem_chart, p_rep]

theorem reg_rat {P₀ i} (h : θ i (D.rep P₀) ≠ 0) (l) :
    (fun P => θ l (D.rep P) / θ i (D.rep P)) ∈ regAt D.f P₀ :=
  ⟨_, D.ι.app _ (rat i l), D.ne_rep.1 h, fun P hP => by
    simp only; rw [← D.ev_chart (D.ne_rep.2 hP), p_rep]⟩

theorem reg_poly {P₀ i} (h : θ i (D.rep P₀) ≠ 0) {j} {F : MvPolynomial (Fin (M + 1)) ℂ}
    (hF : F.IsHomogeneous j) :
    (fun P => eval (fun l => θ l (D.rep P)) F / θ i (D.rep P) ^ j) ∈ regAt D.f P₀ := by
  have h1 : aeval (fun l P => θ l (D.rep P) / θ i (D.rep P)) F ∈ regAt D.f P₀ := by
    rw [aeval_def, eval₂_eq']
    exact sum_mem fun _ _ => mul_mem (Subalgebra.algebraMap_mem _ _)
      (prod_mem fun l _ => pow_mem (D.reg_rat h l) _)
  refine reg_congr h1 _ (D.ne_rep.1 h) fun P hP => ?_
  rw [aeval_fun, eval_div hF]

theorem hom {X : Scheme.{0}} {f : X ⟶ S} [LocallyOfFiniteType f] [IsReduced X] (u : Pt f → V)
    (h : ∀ P₀ : Pt f, ∃ c : Pt f → ℂ, c P₀ ≠ 0 ∧ ∀ l, (fun P => c P * θ l (u P)) ∈ regAt f P₀) :
    ∃ (Ψ : X ⟶ D.A) (e : Ψ ≫ D.f = f), ∀ P, mapPt Ψ e P = D.p (u P) := by
  obtain ⟨Φ, h1, h2⟩ := proj_hom (f := f) (fun P => ppt fun l => θ l (u P)) fun P₀ => by
    obtain ⟨c, hc, hr⟩ := h P₀
    obtain ⟨k, hk⟩ := D.thetaBasePointFree₂ (u P₀)
    obtain ⟨W, hW, hne⟩ := reg_ne (hr k) (mul_ne_zero hc hk)
    exact ⟨_, k, W, hr, mul_ne_zero hc hk, hW, fun P hP => (projPoint_const_mul (x := fun l => θ l (u P))
      (right_ne_zero_of_mul (hne P hP)) (left_ne_zero_of_mul (hne P hP))).symm⟩
  obtain ⟨Ψ, hΨ⟩ := lift_hom (f := f) D.ι Φ fun P => by
    rw [← pt_comp, h2, ← D.hp, pt_comp]; exact ⟨_, rfl⟩
  refine ⟨Ψ, by rw [← D.hf, ← Category.assoc, hΨ, h1], fun P => Subtype.ext ?_⟩
  rw [← cancel_mono D.ι, D.hp, ← h2]; exact (Category.assoc ..).trans (congrArg _ hΨ)
end

variable {θ : Fin (M + 1) → (Fin g → ℂ) → ℂ} (D : ProjectiveThetaModel θ)
theorem p_eq_iff (h : ThetaEmb Λ E m M θ) (v w) : D.p v = D.p w ↔ v - w ∈ Λ := by
  obtain ⟨i, hi⟩ := h.basePointFree₃ v
  obtain ⟨j, hj⟩ := h.basePointFree₃ w
  constructor
  · intro e
    obtain ⟨c, hc⟩ := exists_eq_mul_of_projPoint_eq (x := fun l => θ l v) (y := fun l => θ l w) hi hj (by rw [← D.hp, e, D.hp])
    exact h.sep v w c hc
  · intro e
    apply Subtype.ext
    rw [← cancel_mono D.ι, D.hp, D.hp, ← projPoint_const_mul (x := fun l => θ l w) hj (Complex.exp_ne_zero _)]
    congr 1; funext l
    rw [← (h.th l).2 _ e w, add_sub_cancel]

theorem reg_th (h : ThetaEmb Λ E m M θ) {P₀ i} (hi : θ i (D.rep P₀) ≠ 0) {j} {η}
    (hη : IsTheta Λ E (j * m) η) : (fun P => η (D.rep P) / θ i (D.rep P) ^ j) ∈ regAt D.f P₀ := by
  obtain ⟨F, hF, e⟩ := h.gen j η hη
  simpa only [e] using D.reg_poly hi hF
end ProjectiveThetaModel
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian MvPolynomial Limits
open NeronModelInfra (SchemeHomOver)
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
section Abs
variable {A : Scheme.{0}} {f : A ⟶ S}

theorem isReduced_pullback_of_locallyOfFiniteType [LocallyOfFiniteType f] [IsReduced A] {X : Scheme.{0}} (t : X ⟶ S) [LocallyOfFiniteType t]
    [IsReduced X] : IsReduced (pullback t f) := by
  have := GeometricallyReduced.of_isReduced_of_perfectField f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  infer_instance

variable (μ : pullback f f ⟶ A) (hμ : μ ≫ f = pullback.fst f f ≫ f) (ν : A ⟶ A) (hν : ν ≫ f = f)
def pointMul {T : Scheme.{0}} (t : T ⟶ S) (x y : SchemeHomOver t f) : SchemeHomOver t f :=
  ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ μ, by rw [Category.assoc, hμ, pullback.lift_fst_assoc, x.2]⟩
def ginv {T : Scheme.{0}} (t : T ⟶ S) (x : SchemeHomOver t f) : SchemeHomOver t f :=
  ⟨x.1 ≫ ν, by rw [Category.assoc, hν, x.2]⟩
def constPointOver (O : Pt f) {T : Scheme.{0}} (t : T ⟶ S) : SchemeHomOver t f :=
  ⟨t ≫ O.1, by rw [Category.assoc, O.2, Category.comp_id]⟩

variable {T T' : Scheme.{0}} {t : T ⟶ S} {t' : T' ⟶ S} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
theorem gmul_naturality (x y : SchemeHomOver t f) : schemeHomOverComp ψ hψ (pointMul μ hμ t x y) =
    pointMul μ hμ t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) := by
  apply Subtype.ext
  simp only [pointMul, schemeHomOverComp_coe]
  rw [← Category.assoc]; congr 1
  ext <;> simp
theorem schemeHomOverComp_groupInv (x : SchemeHomOver t f) : schemeHomOverComp ψ hψ (ginv ν hν t x) =
    ginv ν hν t' (schemeHomOverComp ψ hψ x) := Subtype.ext (Category.assoc ..).symm
theorem constPointOver_nat (O : Pt f) : schemeHomOverComp ψ hψ (constPointOver O t) = constPointOver O t' :=
  Subtype.ext (by simp [constPointOver, ← hψ])
theorem constPointOver_id (O : Pt f) : constPointOver O (𝟙 S) = O := Subtype.ext (Category.id_comp _)

theorem over_ext [IsProper f] [LocallyOfFiniteType t] [IsReduced T] {G : Type} (e : Pt f ≃ G)
    {x y : SchemeHomOver t f}
    (h : ∀ P : Pt t, e (schemeHomOverComp P.1 P.2 x) = e (schemeHomOverComp P.1 P.2 y)) : x = y :=
  Subtype.ext (hom_ext f x.2 y.2 fun P => congrArg Subtype.val (e.injective (h P)))

theorem exists_universal_triple_schemeHomOver [LocallyOfFiniteType f] [IsReduced A] (x y z : SchemeHomOver t f) :
    ∃ (U : Scheme.{0}) (u : U ⟶ S) (_ : LocallyOfFiniteType u) (_ : IsReduced U)
      (a b c : SchemeHomOver u f) (τ : T ⟶ U) (h : τ ≫ u = t), x = schemeHomOverComp τ h a ∧
      y = schemeHomOverComp τ h b ∧ z = schemeHomOverComp τ h c := by
  have := isReduced_pullback_of_locallyOfFiniteType (f := f) f
  refine ⟨pullback (pullback.fst f f ≫ f) f, pullback.snd _ _ ≫ f, inferInstance, isReduced_pullback_of_locallyOfFiniteType _,
    ⟨pullback.fst _ _ ≫ pullback.fst _ _, (Category.assoc ..).trans pullback.condition⟩,
    ⟨pullback.fst _ _ ≫ pullback.snd _ _, by
      rw [Category.assoc]; exact (congrArg (_ ≫ ·) pullback.condition.symm).trans pullback.condition⟩,
    ⟨pullback.snd _ _, rfl⟩, pullback.lift (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) z.1
      (by simp [x.2, z.2]), by simp [z.2], ?_, ?_, ?_⟩ <;> apply Subtype.ext <;> simp

theorem exists_law [IsProper f] [IsReduced A] {G : Type} [AddCommGroup G] (e : Pt f ≃ G)
    (h1 : ∀ P Q, e (pointMul μ hμ (𝟙 S) P Q) = e P + e Q) (h2 : ∀ P, e (ginv ν hν (𝟙 S) P) = -e P) :
    ∃ L : RelativeGroupLaw ℂ f, L.IsCommutative ∧ ∀ P Q, e (L.mul (𝟙 S) P Q) = e P + e Q := by
  refine ⟨⟨pointMul μ hμ, constPointOver (e.symm 0), ginv ν hν, fun t x y z => ?_, fun t x => ?_, fun t x => ?_,
    fun t x => ?_, fun t t' ψ hψ => gmul_naturality μ hμ ψ hψ⟩, fun t x y => ?_, h1⟩
  · obtain ⟨U, u, _, _, a, b, c, τ, h, rfl, rfl, rfl⟩ := exists_universal_triple_schemeHomOver x y z
    simp only [← gmul_naturality]
    congr 1
    exact over_ext e fun P => by simp only [gmul_naturality, h1, add_assoc]
  · obtain ⟨U, u, _, _, a, b, c, τ, h, rfl, -, -⟩ := exists_universal_triple_schemeHomOver x x x
    rw [← constPointOver_nat τ h, ← gmul_naturality]
    congr 1
    exact over_ext e fun P => by simp [gmul_naturality, h1, constPointOver_nat, constPointOver_id]
  · obtain ⟨U, u, _, _, a, b, c, τ, h, rfl, -, -⟩ := exists_universal_triple_schemeHomOver x x x
    rw [← constPointOver_nat τ h, ← gmul_naturality]
    congr 1
    exact over_ext e fun P => by simp [gmul_naturality, h1, constPointOver_nat, constPointOver_id]
  · obtain ⟨U, u, _, _, a, b, c, τ, h, rfl, -, -⟩ := exists_universal_triple_schemeHomOver x x x
    rw [← constPointOver_nat τ h, ← schemeHomOverComp_groupInv, ← gmul_naturality]
    congr 1
    exact over_ext e fun P => by simp [gmul_naturality, schemeHomOverComp_groupInv, h1, h2, constPointOver_nat, constPointOver_id]
  · obtain ⟨U, u, _, _, a, b, c, τ, h, rfl, rfl, -⟩ := exists_universal_triple_schemeHomOver x y y
    change pointMul μ hμ t _ _ = pointMul μ hμ t _ _
    simp only [← gmul_naturality]
    congr 1
    exact over_ext e fun P => by simp only [gmul_naturality, h1, add_comm]
end Abs

namespace ProjectiveThetaModel
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} {m M : ℕ}
variable {θ : Fin (M + 1) → (Fin g → ℂ) → ℂ} (D : ProjectiveThetaModel θ) (h : ThetaEmb Λ E m M θ)

def e : Pt D.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup) :=
  (Equiv.ofBijective (Quotient.lift D.p fun v w hvw => (D.p_eq_iff h v w).2 (by
      have := Λ.neg_mem (QuotientAddGroup.leftRel_apply.1 hvw)
      rwa [neg_add_rev, neg_neg, neg_add_eq_sub] at this))
    ⟨by
      rintro ⟨v⟩ ⟨w⟩ hvw
      exact (QuotientAddGroup.eq_iff_sub_mem).2 ((D.p_eq_iff h v w).1 hvw),
    fun P => ⟨Quotient.mk _ (D.rep P), D.p_rep P⟩⟩).symm

theorem e_symm (v : Fin g → ℂ) : (D.e h).symm v = D.p v := rfl
theorem e_p (v : Fin g → ℂ) : D.e h (D.p v) = v := by rw [← D.e_symm h, Equiv.apply_symm_apply]
theorem e_rep (P) : D.e h P = D.rep P := by rw [← D.e_p h, p_rep]

include h in
theorem exists_inv : ∃ (ν : D.A ⟶ D.A) (hν : ν ≫ D.f = D.f), ∀ P, mapPt ν hν P = D.p (-D.rep P) :=
  D.hom _ fun P₀ => by
    obtain ⟨i, hi⟩ := D.thetaBasePointFree₂ (D.rep P₀)
    refine ⟨fun P => (θ i (D.rep P))⁻¹, inv_ne_zero hi, fun l => ?_⟩
    have := D.reg_th h hi (j := 1) (η := fun v => θ l (-v)) (by simpa using th_neg (h.th l))
    simpa only [pow_one, div_eq_inv_mul] using this

include h in
theorem exists_add : ∃ (μ : pullback D.f D.f ⟶ D.A) (hμ : μ ≫ D.f = pullback.fst D.f D.f ≫ D.f),
    ∀ P, mapPt μ hμ P = D.p (D.rep (mapPt (pullback.fst D.f D.f) rfl P) +
      D.rep (mapPt (pullback.snd D.f D.f) pullback.condition.symm P)) := by
  have := isReduced_pullback_of_locallyOfFiniteType (f := D.f) D.f
  refine D.hom _ fun P₀ => ?_
  generalize ha : (fun P : Pt (pullback.fst D.f D.f ≫ D.f) => mapPt (pullback.fst D.f D.f) rfl P) = a
  generalize hb : (fun P : Pt (pullback.fst D.f D.f ≫ D.f) =>
    mapPt (pullback.snd D.f D.f) pullback.condition.symm P) = b
  have ha' : ∀ {F}, F ∈ regAt D.f (a P₀) → (fun P => F (a P)) ∈ regAt _ P₀ := by
    subst ha; exact reg_comp _ _
  have hb' : ∀ {F}, F ∈ regAt D.f (b P₀) → (fun P => F (b P)) ∈ regAt _ P₀ := by
    subst hb; exact reg_comp _ _
  simp only [congrFun ha, congrFun hb]
  obtain ⟨i, hi⟩ := D.thetaBasePointFree₂ (D.rep (a P₀))
  obtain ⟨j, hj⟩ := D.thetaBasePointFree₂ (D.rep (b P₀))
  obtain ⟨k, hk⟩ := D.thetaBasePointFree₂ (D.rep (a P₀) - D.rep (b P₀))
  refine ⟨fun P => θ k (D.rep (a P) - D.rep (b P)) / (θ i (D.rep (a P)) ^ 2 * θ j (D.rep (b P)) ^ 2),
    by simp [hi, hj, hk], fun l => ?_⟩
  have := th_fd h 2
  obtain ⟨n, α, β, hα, hβ, hs⟩ := bi_decomp (Th Λ E (2 * m)) (Th Λ E (2 * m))
    (fun v w => θ l (v + w) * θ k (v - w)) (isTheta_mul_add_sub_left (h.th l) (h.th k)) (isTheta_mul_add_sub_right (h.th l) (h.th k))
  convert sum_mem (S := regAt _ P₀) (t := Finset.univ) fun r _ =>
    mul_mem (ha' (D.reg_th h hi (hα r))) (hb' (D.reg_th h hj (hβ r))) using 1
  funext P
  rw [div_mul_eq_mul_div, mul_comm, hs, Finset.sum_div, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ => mul_div_mul_comm ..

theorem exists_law : ∃ L : RelativeGroupLaw ℂ D.f, L.IsCommutative ∧
    ∀ P Q, D.e h (L.mul (𝟙 S) P Q) = D.e h P + D.e h Q := by
  obtain ⟨μ, hμ, h1⟩ := D.exists_add h
  obtain ⟨ν, hν, h2⟩ := D.exists_inv h
  refine ComplexTorusAlgebraisation.exists_law μ hμ ν hν _ (fun P Q => ?_) fun P => ?_
  · have := h1 ⟨pullback.lift P.1 Q.1 (P.2.trans Q.2.symm), by simp [P.2]⟩
    refine (congrArg (D.e h) this).trans ?_
    rw [e_p, e_rep, e_rep, ← QuotientAddGroup.mk_add]
    congr 3 <;> exact Subtype.ext (by simp [mapPt])
  · refine (congrArg (D.e h) (h2 P)).trans ?_
    rw [e_p, e_rep]; rfl
end ProjectiveThetaModel
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian MvPolynomial Limits Topology Filter
open NeronModelInfra (SchemeHomOver)
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
theorem dAt_div {g : ℕ} {a b : (Fin g → ℂ) → ℂ} {x} (ha : DifferentiableAt ℂ a x)
    (hb : DifferentiableAt ℂ b x) (h : b x ≠ 0) (n : ℕ) :
    DifferentiableAt ℂ (fun v => a v / b v ^ n) x := by
  simp only [div_eq_mul_inv]
  exact ha.mul ((hb.pow n).inv (pow_ne_zero _ h))

namespace ProjectiveThetaModel
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} {m M : ℕ}
variable {θ : Fin (M + 1) → (Fin g → ℂ) → ℂ} (D : ProjectiveThetaModel θ) (h : ThetaEmb Λ E m M θ)
include h

omit D in
theorem ev_ne {i v₀} (hi : θ i v₀ ≠ 0) : ∀ᶠ v in 𝓝 v₀, θ i v ≠ 0 :=
  (h.th i).1.continuous.continuousAt.eventually_ne hi

theorem hol_chart {i v₀} (hi : θ i v₀ ≠ 0) (s : Γ(D.A, D.ι ⁻¹ᵁ DD i)) :
    DifferentiableAt ℂ (fun v => ev (D.p v).1 _ s) v₀ := by
  obtain ⟨s, rfl⟩ := D.ι.app_surjective (DD i) (isAffineOpen_DD₂ i) s
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway (HomogeneousGrading M) (X i) (ProjSpace.X_mem_one ℂ M i) one_pos).hom).2 s
  obtain ⟨d, F, hF, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (HomogeneousGrading M) (ProjSpace.X_mem_one ℂ M i) z
  have h1 : Differentiable ℂ fun v => aeval (fun l => θ l v) F := by
    clear hF
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p l hp => simp only [map_mul, aeval_X]; exact hp.mul (h.th l).1
  refine (dAt_div (h1 v₀) ((h.th i).1 v₀) hi d).congr_of_eventuallyEq ?_
  filter_upwards [ev_ne h hi] with v hv
  rw [← ev_comp, D.hp]
  refine (ev_projPoint_awayToSection (x := fun l => θ l v) hv _).trans ?_
  exact eq_div_of_mul_eq (pow_ne_zero _ hv) (awayEval_mk (fun l => θ l v) i hv.isUnit d F hF)

theorem hol {U : D.A.Opens} {v₀} (h0 : pt (D.p v₀).1 ∈ U) (s : Γ(D.A, U)) :
    (∀ᶠ v in 𝓝 v₀, pt (D.p v).1 ∈ U) ∧ DifferentiableAt ℂ (fun v => ev (D.p v).1 U s) v₀ := by
  obtain ⟨i, hi⟩ := D.thetaBasePointFree₂ v₀
  have hW : IsAffineOpen (D.ι ⁻¹ᵁ DD i) := (isAffineOpen_DD₂ i).preimage _
  have hm := (D.mem_chart v₀ i).2 hi
  obtain ⟨r, hr, hx⟩ := hW.exists_basicOpen_le ⟨_, h0⟩ hm
  have hr0 := (mem_basicOpen hm r).1 hx
  have hev : ∀ᶠ v in 𝓝 v₀, pt (D.p v).1 ∈ D.A.basicOpen r := by
    filter_upwards [ev_ne h hi, (D.hol_chart h hi r).continuousAt.eventually_ne hr0] with v h1 h2
    exact (mem_basicOpen ((D.mem_chart v i).2 h1) r).2 h2
  refine ⟨hev.mono fun v hv => hr hv, ?_⟩
  have := hW.isLocalization_basicOpen r
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r (D.A.presheaf.map (homOfLE hr).op s)
  refine (dAt_div (D.hol_chart h hi a) (D.hol_chart h hi r) hr0 n).congr_of_eventuallyEq ?_
  filter_upwards [hev] with v hv
  have hle := D.A.basicOpen_le r
  have h1 := congrArg (sectionValueHom _ _ hv) ha
  rw [map_mul, map_pow, ← ev_eq hv, ← ev_eq hv, ← ev_eq hv, ev_res hr hv] at h1
  have h2 : ∀ t, ev (D.p v).1 (D.A.basicOpen r) (algebraMap _ Γ(D.A, D.A.basicOpen r) t) =
    ev (D.p v).1 _ t := fun t => ev_res hle hv t
  rw [h2, h2] at h1
  exact eq_div_of_mul_eq (pow_ne_zero _ ((mem_basicOpen (hle hv) r).1 hv)) h1

theorem open_pre (U : D.A.Opens) : IsOpen {v | pt (D.p v).1 ∈ U} :=
  isOpen_iff_mem_nhds.2 fun _ hv => (D.hol h hv 0).1

theorem hol_reg {v₀ F} (hF : F ∈ regAt D.f (D.p v₀)) : DifferentiableAt ℂ (fun v => F (D.p v)) v₀ := by
  obtain ⟨U, s, h0, hs⟩ := hF
  obtain ⟨h1, h2⟩ := D.hol h h0 s
  exact h2.congr_of_eventuallyEq (h1.mono fun v hv => hs _ hv)

theorem connected : _root_.IsConnected (Set.univ : Set D.A) := by
  have hc : Continuous fun v => pt (D.p v).1 := continuous_def.2 fun U hU => D.open_pre h ⟨U, hU⟩
  have := (isConnected_range hc).closure
  convert this
  symm; rw [Set.eq_univ_iff_forall]
  intro x
  by_contra hx
  obtain ⟨P, hP⟩ := exists_pt_mem (f := D.f) isClosed_closure.isOpen_compl.isLocallyClosed ⟨x, hx⟩
  exact hP (subset_closure ⟨D.rep P, by simp only [p_rep]⟩)

variable (L : RelativeGroupLaw ℂ D.f) (hL : ∀ P Q, D.e h (L.mul (𝟙 S) P Q) = D.e h P + D.e h Q)
include hL
theorem mul_p (v w) : L.mul (𝟙 S) (D.p v) (D.p w) = D.p (v + w) :=
  (D.e h).injective (by rw [hL, e_p, e_p, e_p]; rfl)

theorem trans_p (v w) : mapPt (RiemannForm.translation D.f L (RiemannForm.ofUnitPt D.f (D.p w)))
    (RiemannForm.translation_over ..) (D.p v) = D.p (v + w) := by
  rw [← D.mul_p h L hL]
  refine (L.mul_natural D.f (𝟙 S) (D.p v).1 (D.p v).2 _ _).trans ?_
  congr 1
  · apply Subtype.ext
    change (D.p v).1 ≫ D.f ≫ (D.p w).1 = _
    rw [← Category.assoc, (D.p v).2, Category.id_comp]

theorem ker_zero (hΛ : IsLat Λ) (v₀ u : Fin g → ℂ)
    (hu : ∀ F ∈ regAt D.f (D.p v₀), fderiv ℂ (fun v => F (D.p v)) v₀ u = 0) : u = 0 := by
  have h1 : ∀ w, ∀ F ∈ regAt D.f (D.p (v₀ + w)), fderiv ℂ (fun v => F (D.p v)) (v₀ + w) u = 0 := by
    intro w F hF
    rw [← D.trans_p h L hL] at hF
    have := hu _ (reg_comp _ _ hF)
    simp only [D.trans_p h L hL] at this
    rwa [fderiv_comp_add_right (f := fun v => F (D.p v))] at this
  obtain ⟨i, hi⟩ := D.thetaBasePointFree₂ v₀
  have hc : ∀ᶠ t : ℂ in 𝓝 0, θ i (v₀ + t • u) ≠ 0 :=
    (((h.th i).1.continuous.comp (by fun_prop : Continuous fun t : ℂ => v₀ + t • u)).continuousAt
      (x := 0)).eventually_ne (by simpa using hi)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hc
  have h2 : ∀ t ∈ Metric.ball (0 : ℂ) δ, t • u ∈ Λ := by
    intro t ht
    have h3 : ∀ l, θ l (v₀ + t • u) / θ i (v₀ + t • u) = θ l v₀ / θ i v₀ := by
      intro l
      let F : Pt D.f → ℂ := fun P => ev P.1 _ (D.ι.app _ (rat i l))
      have h4 : ∀ s ∈ Metric.ball (0 : ℂ) δ, HasDerivAt (fun s : ℂ => F (D.p (v₀ + s • u))) 0 s := by
        intro s hs
        have hF : F ∈ regAt D.f (D.p (v₀ + s • u)) := reg_ev _ ((D.mem_chart _ _).2 (hb s hs))
        have := (D.hol_reg h hF).hasFDerivAt.comp_hasDerivAt s
          (((hasDerivAt_id s).smul_const u).const_add v₀)
        rwa [one_smul, h1 _ F hF] at this
      have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected
        (fun s hs => (h4 s hs).differentiableAt.differentiableWithinAt) (fun s hs => (h4 s hs).deriv)
        ht (Metric.mem_ball_self hδ)
      simp only [zero_smul, add_zero, F] at this
      rwa [D.ev_chart (hb t ht), D.ev_chart hi] at this
    have := h.sep (v₀ + t • u) v₀ (θ i (v₀ + t • u) / θ i v₀) fun l => by
      have := h3 l; have := hb t ht; field_simp at *; linear_combination this
    simpa using this
  obtain ⟨b, rfl⟩ := hΛ
  rw [← b.repr.map_eq_zero_iff]
  ext j
  by_contra hj
  have hpos : 0 < |b.repr u j| := abs_pos.2 hj
  let t : ℝ := min (δ / 2) (1 / (2 * |b.repr u j|))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have h5 := h2 t (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (min_le_left _ _).trans_lt (by linarith))
  rw [Complex.coe_smul] at h5
  obtain ⟨k, hk⟩ := (b.mem_span_iff_repr_mem ℤ _).1 h5 j
  have h6 : |(k : ℝ)| = t * |b.repr u j| := by
    rw [show (k : ℝ) = b.repr (t • u) j from hk]; simp [abs_mul, abs_of_pos ht]
  have h7 : t * |b.repr u j| < 1 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (δ / 2) (1 / (2 * |b.repr u j|)))
    nlinarith
  have h8 : |k| < 1 := by exact_mod_cast h6.trans_lt h7
  rw [Int.abs_lt_one_iff.1 h8] at h6
  simp only [Int.cast_zero, abs_zero] at h6
  nlinarith

theorem coords (hΛ : IsLat Λ) (v₀ : Fin g → ℂ) : ∃ F : Fin g → Pt D.f → ℂ,
    (∀ i, F i ∈ regAt D.f (D.p v₀)) ∧
      HasFDerivAt (fun v i => F i (D.p v)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) v₀ := by
  let T : Submodule ℂ (Module.Dual ℂ (Fin g → ℂ)) :=
    { carrier := {l | ∃ F ∈ regAt D.f (D.p v₀),
        HasFDerivAt (fun v => F (D.p v)) (LinearMap.toContinuousLinearMap l) v₀}
      add_mem' := by
        rintro _ _ ⟨F, hF, a⟩ ⟨G, hG, b⟩
        exact ⟨F + G, add_mem hF hG, by rw [map_add]; exact a.add b⟩
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero]; exact hasFDerivAt_const 0 _⟩
      smul_mem' := by
        rintro c _ ⟨F, hF, a⟩
        exact ⟨c • F, Subalgebra.smul_mem _ hF c, by rw [map_smul]; exact a.const_smul c⟩ }
  have hT : T = ⊤ := by
    rw [← T.span_eq]
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra! hc
    exact hz (D.ker_zero h L hL hΛ v₀ z fun F hF =>
      hc (fderiv ℂ (fun v => F (D.p v)) v₀).toLinearMap ⟨F, hF, (D.hol_reg h hF).hasFDerivAt⟩)
  have : ∀ i, LinearMap.proj i ∈ T := fun i => hT ▸ Submodule.mem_top
  choose F hF hd using this
  exact ⟨F, hF, hasFDerivAt_pi'.2 hd⟩
end ProjectiveThetaModel
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian MvPolynomial Limits Topology Filter
open NeronModelInfra (SchemeHomOver)
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} {m M : ℕ}

theorem card_two (hΛ : IsLat Λ) :
    Nat.card {x : (Fin g → ℂ) ⧸ Λ.toAddSubgroup // 2 • x = 0} = 2 ^ (2 * g) := by
  have hr : Module.Free ℤ Λ ∧ Module.Finite ℤ Λ ∧ Module.finrank ℤ Λ = 2 * g := by
    obtain ⟨b, rfl⟩ := hΛ
    let c := b.restrictScalars ℤ
    exact ⟨.of_basis c, .of_basis c, by simpa using Module.finrank_eq_card_basis c⟩
  obtain ⟨_, _, hr⟩ := hr
  let φ : Λ →+ (Fin g → ℂ) ⧸ Λ.toAddSubgroup := (QuotientAddGroup.mk' _).comp
    ((DistribSMul.toAddMonoidHom _ (2⁻¹ : ℂ)).comp Λ.subtype.toAddMonoidHom)
  have hφ : ∀ a : Λ, φ a = ((2⁻¹ : ℂ) • a.1 : Fin g → ℂ) := fun _ => rfl
  have h2 : ∀ v : Fin g → ℂ, (2⁻¹ : ℂ) • (2 • v) = v := fun v => by ext; simp
  have h3 : ∀ v : Fin g → ℂ, 2 • ((2⁻¹ : ℂ) • v) = v := fun v => by ext; simp
  have hk : φ.ker = (nsmulAddMonoidHom (α := Λ) 2).range := by
    ext a
    rw [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff]
    constructor
    · intro h; exact ⟨⟨_, h⟩, Subtype.ext (h3 _)⟩
    · rintro ⟨b, rfl⟩
      change (2⁻¹ : ℂ) • (2 • b.1) ∈ _
      rw [h2]; exact b.2
  rw [← hr, ← AddSubgroup.index_range_nsmul, ← hk, AddSubgroup.index_ker]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h; exact ⟨⟨_, h⟩, by rw [hφ, h2]⟩
  · rintro ⟨a, ha⟩
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← ha, hφ, ← QuotientAddGroup.mk_nsmul,
      h3, QuotientAddGroup.eq_zero_iff]
    exact a.2

namespace ProjectiveThetaModel
variable {θ : Fin (M + 1) → (Fin g → ℂ) → ℂ} (D : ProjectiveThetaModel θ) (h : ThetaEmb Λ E m M θ)
variable (L : RelativeGroupLaw ℂ D.f) (hL : ∀ P Q, D.e h (L.mul (𝟙 S) P Q) = D.e h P + D.e h Q)
include hL

theorem e_one : D.e h (L.one (𝟙 S)) = 0 := by
  have := hL (L.one _) (L.one _)
  rw [L.one_mul] at this
  exact left_eq_add.1 this

theorem e_nsmul (n : ℕ) (P) : D.e h (L.nsmul (𝟙 S) n P) = n • D.e h P := by
  induction n with
  | zero => rw [L.nsmul_zero, D.e_one h L hL, zero_smul]
  | succ n ih => rw [L.nsmul_succ, hL, ih, succ_nsmul]

theorem nsmul_p (n : ℕ) (v) : mapPt (L.schemeNsmul n) (L.schemeNsmul_over n) (D.p v) = D.p ((n : ℂ) • v) := by
  refine (L.nsmul_natural D.f (𝟙 S) (D.p v).1 (D.p v).2 n _).trans ((D.e h).injective ?_)
  rw [D.e_nsmul h L hL, e_p, Nat.cast_smul_eq_nsmul, QuotientAddGroup.mk_nsmul, ← D.e_p h]
  congr 2

theorem bundle : AbelianSchemePropertyBundle ℂ D.f := by
  have := GeometricallyReduced.of_isReduced_of_perfectField D.f
  refine ⟨L.smooth_of_geometricallyReduced_of_locallyOfFiniteType, inferInstance, fun s => ?_, ⟨L⟩⟩
  convert D.connected h
  exact Set.eq_univ_of_forall fun x => Subsingleton.elim (α := PrimeSpectrum ℂ) _ _

theorem unif (hc : L.IsCommutative) (hΛ : IsLat Λ) : Unif D.f L g Λ (D.e h) where
  comm := hc
  ab := D.bundle h L hL
  dim s := by
    have := (D.bundle h L hL).smooth
    obtain ⟨d, hd⟩ := L.exists_smoothOfRelativeDimension_of_smooth
    have h1 := RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero ℂ D.f L hc
      (D.bundle h L hL) d 2 (by norm_num)
    rw [Nat.card_congr ((D.e h).subtypeEquiv (q := fun x => 2 • x = 0) fun P => by
      rw [← D.e_nsmul h L hL, ← D.e_one h L hL, (D.e h).apply_eq_iff_eq]; rfl), card_two hΛ] at h1
    have h2 : g = d := by have := Nat.pow_right_injective le_rfl h1; omega
    rw [congrArg (Nat.cast (R := WithBot ℕ∞)) h2]
    exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq D.f d s
      ⟨pt (D.p 0).1, Subsingleton.elim (α := PrimeSpectrum ℂ) _ _⟩
  lat := hΛ
  add := hL
  an U φ := by
    refine ⟨?_, fun v => ev (D.p v).1 U φ,
      fun v hv => (D.hol h ((mem_iff _ _).1 hv) φ).2.differentiableWithinAt, fun v hv => ev_eq' hv φ⟩
    simp only [e_symm, mem_iff]
    exact D.open_pre h U
  cov v₀ := by
    obtain ⟨F, hF, hd⟩ := D.coords h L hL hΛ v₀
    obtain ⟨U, s, -, -, h0, hs⟩ := reg_fin hF ⊤ trivial
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (D.hol h h0 0).1
    refine ⟨U, s, ε, .refl ℂ _, fun v i => F i (D.p v), hε, fun v hv => (mem_iff _ _).2 (hb v hv),
      fun v hv hv' => funext fun i => ?_, hd⟩
    exact (hs _ (hb v hv') i).trans (ev_eq' hv _)
end ProjectiveThetaModel
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian MvPolynomial Limits Scheme.Modules Complex
open NeronModelInfra (SchemeHomOver)
open scoped Real
namespace UnitarySimilitudeShimura.ComplexTorusAlgebraisation
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

theorem iso_conj_app_eq_app_pullbackLocalSection {X : Scheme.{0}} (T : X ⟶ X) {N N' : X.Modules} (β : N' ≅ N)
    (t' : (Scheme.Modules.pullback T).obj N' ≅ N') (t : (Scheme.Modules.pullback T).obj N ≅ N)
    {b : Γ(N', ⊤)} {s : Γ(N, ⊤)} (h1 : β.hom.app ⊤ b = s)
    (h2 : t'.hom.app ⊤ (pullbackLocalSection T b) = b) :
    (β.symm ≪≫ t'.symm ≪≫ (Scheme.Modules.pullback T).mapIso β ≪≫ t).hom.app ⊤ s =
      t.hom.app ⊤ (pullbackLocalSection T s) := by
  change t.hom.app ⊤ (((Scheme.Modules.pullback T).map β.hom).app ⊤ (t'.inv.app ⊤ (β.inv.app ⊤ s))) = _
  rw [inv_app β h1, inv_app t' h2, ← h1]
  exact congrArg (t.hom.app ⊤) (pullbackLocalSection_app T β.hom b).symm

theorem level_of {A : Scheme.{0}} {f : A ⟶ S} (L : RelativeGroupLaw ℂ f) (hA : AbelianSchemePropertyBundle ℂ f)
    (𝓛 : A.Modules) (h𝓛 : IsInvertible 𝓛) (n : ℕ) (x y : RiemannForm.Pt f)
    (hx : RiemannForm.translation f L x ≫ L.schemeNsmul n = L.schemeNsmul n)
    {N : A.Modules} {M' : ℕ} (𝔓 : N.ProjPresentation f M') (i k : Fin (M' + 1))
    (α : N ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓛)
    (α' : N ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj
      ((Scheme.Modules.pullback (RiemannForm.translation f L y)).obj 𝓛))
    (σ : Γ(𝓛, ⊤)) (σ' : Γ((Scheme.Modules.pullback (RiemannForm.translation f L y)).obj 𝓛, ⊤))
    (h1 : α.hom.app ⊤ (𝔓.σ i) = pullbackLocalSection (L.schemeNsmul n) σ)
    (h2 : α'.hom.app ⊤ (𝔓.σ k) = pullbackLocalSection (L.schemeNsmul n) σ')
    (P : Pt f) (u u' : Fin (M' + 1) → ℂ) (hu : P.1 ≫ 𝔓.toProj = ppt u)
    (hu' : (P.1 ≫ RiemannForm.translation f L x) ≫ 𝔓.toProj = ppt u') (hi : u i ≠ 0) (hk : u k ≠ 0)
    (hi' : u' i ≠ 0) (c : ℂ) (hc : u' k / u' i = c * (u k / u i)) :
    RiemannForm.IsLevelPairingValue f L 𝓛 n x y c := by
  refine ⟨hx, α'.symm ≪≫ α, ?_⟩
  generalize hC : ((α'.symm ≪≫ α).symm ≪≫ (RiemannForm.transportIso hx _).symm ≪≫
    (Scheme.Modules.pullback (RiemannForm.translation f L x)).mapIso (α'.symm ≪≫ α) ≪≫
      RiemannForm.transportIso hx 𝓛).hom = C
  obtain ⟨c', hc', -⟩ := RiemannForm.existsUnique_isConstScalar ℂ f hA _ (h𝓛.pullback _) C
  suffices c' = c from this ▸ hc'
  set T := RiemannForm.translation f L x
  have hβ : (α'.symm ≪≫ α).hom.app ⊤ (pullbackLocalSection (L.schemeNsmul n) σ') = α.hom.app ⊤ (𝔓.σ k) :=
    congrArg (α.hom.app ⊤) (inv_app α' h2)
  have e1 : (RiemannForm.transportIso hx 𝓛).hom.app ⊤ (pullbackLocalSection T (α.hom.app ⊤ (𝔓.σ k))) =
      cst f ⊤ c' • α.hom.app ⊤ (𝔓.σ k) := by
    refine Eq.trans ?_ (hc' ⊤ _)
    rw [← hC]
    exact (iso_conj_app_eq_app_pullbackLocalSection T _ _ _ hβ (transport_app hx _ σ')).symm
  have m1 : pt P.1 ∈ 𝔓.toProj ⁻¹ᵁ DD i := by
    rw [Scheme.Hom.mem_preimage, ← pt_comp, hu]; exact (pt_ppt_mem_DD_iff hi i).2 hi
  have m2 : pt (P.1 ≫ T) ∈ 𝔓.toProj ⁻¹ᵁ DD i := by
    rw [Scheme.Hom.mem_preimage, ← pt_comp, hu']; exact (pt_ppt_mem_DD_iff hi' i).2 hi'
  have := scalar_val T (RiemannForm.transportIso hx 𝓛).hom (α.hom.app ⊤ (𝔓.σ i)) _ _
    (by rw [h1]; exact transport_app hx 𝓛 σ) e1 _ (𝔓.toProj.appLE (DD i) _ le_rfl (rat i k))
    (by rw [← app_restrictGlobalSection, ← app_restrictGlobalSection, ← Scheme.Modules.Hom.app_smul, ratio_smul_restrictGlobalSection])
    (fun V hV a b e => (𝔓.frame i V hV).1 (by
      simp only [← app_restrictGlobalSection, ← Scheme.Modules.Hom.app_smul] at e
      exact (inv_app α e).symm.trans (inv_app α rfl))) P.1 m1 m2
  rw [← ev_comp_appLE _ _ _ _ _ m1, ← ev_comp_appLE _ _ _ _ _ m2, hu, hu', ev_rat hi, ev_rat hi',
    ev_cst P (U := ⊤) trivial, hc] at this
  exact (mul_right_cancel₀ (div_ne_zero hk hi) this).symm

namespace ProjectiveThetaModel
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} {m M : ℕ}
variable {θ : Fin (M + 1) → (Fin g → ℂ) → ℂ} (D : ProjectiveThetaModel θ) (h : ThetaEmb Λ E m M θ)

include h in
theorem th_hom {M' j : ℕ} (Y : Fin (M' + 1) → (Fin g → ℂ) → ℂ) (hY : ∀ l, IsTheta Λ E (j * m) (Y l))
    (h0 : ∀ v, ∃ l, Y l v ≠ 0) : ∃ Φ : D.A ⟶ PS M', Φ ≫ ProjSpace.π ℂ M' = D.f ∧
      ∀ v, (D.p v).1 ≫ Φ = ppt fun l => Y l v := by
  obtain ⟨Φ, h1, h2⟩ := proj_hom (f := D.f) (fun P => ppt fun l => Y l (D.rep P)) fun P₀ => by
    obtain ⟨i, hi⟩ := D.thetaBasePointFree₂ (D.rep P₀)
    obtain ⟨k, hk⟩ := h0 (D.rep P₀)
    refine ⟨_, k, _, fun l => D.reg_th h hi (hY l), div_ne_zero hk (pow_ne_zero _ hi), D.ne_rep.1 hi,
      fun P hP => ?_⟩
    obtain ⟨r, hr⟩ := h0 (D.rep P)
    simp only [div_eq_inv_mul]
    exact (projPoint_const_mul (x := fun l => Y l (D.rep P)) hr (inv_ne_zero (pow_ne_zero _ (D.ne_rep.2 hP)))).symm
  refine ⟨Φ, h1, fun v => ?_⟩
  obtain ⟨r, hr⟩ := h0 v
  have e := (D.p_eq_iff h _ _).1 (D.p_rep (D.p v))
  rw [h2, ← projPoint_const_mul (x := fun l => Y l v) hr (exp_ne_zero _)]
  congr 1; funext l
  rw [← (hY l).2 _ e v, add_sub_cancel]

theorem point_comp_embedding_eq_projPoint_twist (n : ℕ) (b v) : (D.p ((n : ℂ) • v + (n : ℂ)⁻¹ • b)).1 ≫ D.ι =
    ppt fun l => tw E m n b (θ l) v := by
  obtain ⟨r, hr⟩ := D.thetaBasePointFree₂ ((n : ℂ) • v + (n : ℂ)⁻¹ • b)
  rw [D.hp]
  exact (projPoint_const_mul (x := fun l => θ l ((n : ℂ) • v + (n : ℂ)⁻¹ • b)) hr (exp_ne_zero _)).symm

include D in
theorem tw_ne (n : ℕ) (b v) : ∃ l, tw E m n b (θ l) v ≠ 0 :=
  (D.thetaBasePointFree₂ ((n : ℂ) • v + (n : ℂ)⁻¹ • b)).imp fun _ hr => mul_ne_zero (exp_ne_zero _) hr

theorem pairing_of_projPresentation (hE : NSForm Λ E) (L : RelativeGroupLaw ℂ D.f)
    (hL : ∀ P Q, D.e h (L.mul (𝟙 S) P Q) = D.e h P + D.e h Q) (𝓛 : D.A.Modules) (h𝓛 : IsInvertible 𝓛)
    (𝔔 : 𝓛.ProjPresentation D.f M) (h𝔔 : 𝔔.toProj = D.ι) :
    HasWeilPairingOfForm (-1) D.f L Λ (D.e h) 𝓛 (((2 * m : ℕ) : ℝ) • E) := by
  intro n hn a ha b hb
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [e_symm]
  have tp := fun v w => congrArg Subtype.val (D.trans_p h L hL v w)
  have np := fun v => congrArg Subtype.val (D.nsmul_p h L hL n v)
  simp only [mapPt] at tp np
  let Y : Fin (M + 1 + M + 1) → (Fin g → ℂ) → ℂ :=
    Fin.append (m := M + 1) (n := M + 1) (fun l : Fin (M + 1) => tw E m n 0 (θ l)) (fun l : Fin (M + 1) => tw E m n b (θ l))
  let κ : Fin (M + 1) → Fin (M + 1 + M + 1) := Fin.castAdd (M + 1)
  let κ' : Fin (M + 1) → Fin (M + 1 + M + 1) := Fin.natAdd (M + 1)
  have hκ : ∀ l, Y (κ l) = tw E m n 0 (θ l) := Fin.append_left _ _
  have hκ' : ∀ l, Y (κ' l) = tw E m n b (θ l) := Fin.append_right _ _
  obtain ⟨Φ, hΦ, hp⟩ := D.th_hom h (j := n * n) Y
    (Fin.addCases (m := M + 1) (n := M + 1) (fun l => hκ l ▸ th_tw hE (h.th l) hn Λ.zero_mem)
      fun l => hκ' l ▸ th_tw hE (h.th l) hn hb)
    fun v => by obtain ⟨l, hl⟩ := D.tw_ne (E := E) (m := m) n 0 v; exact ⟨κ l, by rwa [hκ]⟩
  clear_value Y κ κ'
  obtain ⟨N, 𝔓, rfl, -⟩ := exists_pres Φ hΦ
  obtain ⟨𝔔₁, s₁, t₁⟩ := pull_pres 𝔔 _ (L.schemeNsmul_over n)
  obtain ⟨𝔔₂, s₂, t₂⟩ := pull_pres 𝔔 _
    (RiemannForm.translation_over D.f L (RiemannForm.ofUnitPt D.f (D.p ((n : ℂ)⁻¹ • b))))
  obtain ⟨𝔔₃, s₃, t₃⟩ := pull_pres 𝔔₂ _ (L.schemeNsmul_over n)
  obtain ⟨α, hα⟩ := sub_pres 𝔓 𝔔₁ κ fun P => by
    obtain ⟨v, rfl⟩ := D.surj P
    refine ⟨_, ?_, hp v, ?_⟩
    · simpa only [hκ] using D.tw_ne n 0 v
    · simp only [hκ]
      rw [← D.point_comp_embedding_eq_projPoint_twist, t₁, h𝔔, ← Category.assoc, np, smul_zero, add_zero]
  obtain ⟨α', hα'⟩ := sub_pres 𝔓 𝔔₃ κ' fun P => by
    obtain ⟨v, rfl⟩ := D.surj P
    refine ⟨_, ?_, hp v, ?_⟩
    · simpa only [hκ'] using D.tw_ne n b v
    · simp only [hκ']
      rw [← D.point_comp_embedding_eq_projPoint_twist, t₃, t₂, h𝔔, ← Category.assoc, np, ← Category.assoc, tp]
  obtain ⟨i, hi⟩ := D.tw_ne (E := E) (m := m) n 0 0
  obtain ⟨k, hk⟩ := D.tw_ne (E := E) (m := m) n b 0
  have hi' := tw_shift hE (h.th i) hn ha 0 0
  refine level_of L (D.bundle h L hL) 𝓛 h𝓛 n _ _ ?_ 𝔓 (κ i) (κ' k) α α' _ _ ((hα i).trans (s₁ i))
    ((hα' k).trans (s₃ k)) (D.p 0) _ _ (hp 0) (by rw [tp]; exact hp _) (by rwa [hκ]) (by rwa [hκ'])
    (by rw [hκ, hi']; simp [hi]) _ ?_
  · refine hom_ext D.f (by rw [Category.assoc, L.schemeNsmul_over, RiemannForm.translation_over])
      (L.schemeNsmul_over n) fun P => ?_
    obtain ⟨v, rfl⟩ := D.surj P
    rw [← Category.assoc, tp, np, np, (D.p_eq_iff h _ _).2]
    rwa [smul_add, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hn', one_smul]
  · rw [hκ, hκ', hi', tw_shift hE (h.th k) hn ha]
    have : (2 * π * I * ((-1 * ((((2 * m : ℕ) : ℝ) • E) a) b / n : ℝ) : ℂ)) =
        -(4 * m * π * I * E a b / n) := by simp; ring
    rw [this]
    simp only [map_zero, ofReal_zero, mul_zero, zero_div, neg_zero, exp_zero, one_mul]
    field_simp
end ProjectiveThetaModel
end
end UnitarySimilitudeShimura.ComplexTorusAlgebraisation

theorem UnitarySimilitudeShimura.un2 (H : UnitarySimilitudeShimura.ThetaAlg) : UnitarySimilitudeShimura.RiemannFormAlgebraisation (-1) := by
  intro g Λ E hΛ hE
  obtain ⟨m, hm, H⟩ := H g Λ E hΛ hE
  obtain ⟨M, θ, h⟩ := H 1 one_pos
  obtain ⟨D⟩ := UnitarySimilitudeShimura.ComplexTorusAlgebraisation.nonempty_Mdl_of_thetaEmb h
  obtain ⟨L, hc, hL⟩ := D.exists_law h
  obtain ⟨𝓛, 𝔔, h𝔔, h𝓛⟩ := UnitarySimilitudeShimura.ComplexTorusAlgebraisation.exists_pres D.ι D.hf
  exact ⟨D.A, D.f, L, D.e h, 2 * (1 * m), 𝓛, D.unif h L hL hc hΛ, by omega, h𝓛,
    ⟨M, 𝔔, h𝔔 ▸ D.cl⟩, D.pairing_of_projPresentation h hE.1 L hL 𝓛 h𝓛 𝔔 h𝔔⟩
end
