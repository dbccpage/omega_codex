import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.SmoothnessDefect
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.SmoothnessDefectZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.SmoothnessDefectDecrease
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.SmoothLocusFlatBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.ExtensionFromLocalExtensions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianDiagonalDifferenceOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianExtensionOfDiagonalDifference
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.GenericFibreRestrictionInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.MappingPropertyQuasiCompact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.GroupModelHenselian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianCommutativeOfGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianProperIntegralCommutative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
section
namespace FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.AlgebraicGeometry Filter"

universe u v

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.map_appLE Scheme.basicOpen_res Surjective Spec.map_inj isAffineOpen_opensRange Spec.map_comp_assoc IsProper Scheme.Hom Scheme.Hom.appLE_comp_appLE IsAffineOpen.fromSpec_top IsProper.eq_valuativeCriterion basicOpen_eq_of_affine' ValuativeCommSq QuasiCompact Scheme.preimage_basicOpen IsAffineOpen.SpecMap_appLE_fromSpec IsAffineOpen.fromSpec_preimage_self Spec Spec.map Scheme QuasiCompact.compactSpace_of_compactSpace Scheme.isoSpec_Spec_inv Scheme.Hom.preimage_mono isAffineOpen_top Spec.map_id IsAffineOpen ValuativeCriterion.Existence ValuativeCriterion Scheme.ΓSpecIso_naturality Scheme.Hom.appLE Scheme.ΓSpecIso Scheme.Hom.appLE_eq_app"
namespace ProperBounded
p2m_open "AlgebraicGeometry"

section Eval

variable {X : Scheme.{u}}

def evalHom {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ X) (V : X.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    Γ(X, V) →+* L :=
  (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp (a.appLE V ⊤ h).hom

theorem ofHom_evalHom {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ X) (V : X.Opens)
    (h : ⊤ ≤ a ⁻¹ᵁ V) :
    CommRingCat.ofHom (evalHom a V h) = a.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom :=
  rfl

theorem evalHom_apply {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ X) (V : X.Opens)
    (h : ⊤ ≤ a ⁻¹ᵁ V) (g : Γ(X, V)) :
    evalHom a V h g = (Scheme.ΓSpecIso (CommRingCat.of L)).hom (a.appLE V ⊤ h g) :=
  rfl

theorem evalHom_map {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ X) {V V' : X.Opens}
    (h : ⊤ ≤ a ⁻¹ᵁ V) (h' : ⊤ ≤ a ⁻¹ᵁ V') (i : V' ≤ V) (g : Γ(X, V)) :
    evalHom a V' h' (X.presheaf.map (homOfLE i).op g) = evalHom a V h g := by
  change (Scheme.ΓSpecIso (CommRingCat.of L)).hom ((X.presheaf.map (homOfLE i).op ≫ a.appLE V' ⊤ h') g) = _
  rw [Scheme.Hom.map_appLE]
  rfl

theorem evalHom_specMap_comp {L L' : Type u} [CommRing L] [CommRing L'] (φ : L →+* L')
    (b : Spec (CommRingCat.of L) ⟶ X) (V : X.Opens) (hb : ⊤ ≤ b ⁻¹ᵁ V)
    (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ b) ⁻¹ᵁ V) :
    evalHom (Spec.map (CommRingCat.ofHom φ) ≫ b) V h = φ.comp (evalHom b V hb) := by
  have h1 : b.appLE V ⊤ hb ≫ (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom φ) ≫ b).appLE V ⊤ h :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have h2 : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top = (Spec.map (CommRingCat.ofHom φ)).appTop :=
    Scheme.Hom.appLE_eq_app _
  have h3 : CommRingCat.ofHom (evalHom (Spec.map (CommRingCat.ofHom φ) ≫ b) V h) =
      CommRingCat.ofHom (φ.comp (evalHom b V hb)) := by
    rw [ofHom_evalHom, ← h1, h2, Category.assoc, Scheme.ΓSpecIso_naturality, CommRingCat.ofHom_comp,
      ofHom_evalHom, Category.assoc]
  exact congrArg CommRingCat.Hom.hom h3

theorem top_le_preimage_iff {L : Type u} [Field L] (a : Spec (CommRingCat.of L) ⟶ X) (V : X.Opens) :
    ⊤ ≤ a ⁻¹ᵁ V ↔ a.base default ∈ V := by
  constructor
  · intro h; exact h (Set.mem_univ (default : ↥(Spec (CommRingCat.of L))))
  · rintro h x -
    rw [Subsingleton.elim x default]
    exact h

theorem primeSpectrum_basicOpen_eq_top_iff {L : Type u} [Field L] (r : L) :
    PrimeSpectrum.basicOpen r = ⊤ ↔ r ≠ 0 := by
  constructor
  · intro h
    have hm : (default : PrimeSpectrum L) ∈ PrimeSpectrum.basicOpen r := by rw [h]; trivial
    rw [PrimeSpectrum.mem_basicOpen] at hm
    intro hr
    exact hm (hr ▸ Ideal.zero_mem _)
  · intro hr
    refine le_antisymm le_top ?_
    rw [← PrimeSpectrum.basicOpen_one, ← mul_inv_cancel₀ hr, PrimeSpectrum.basicOpen_mul]
    exact inf_le_left

theorem top_le_preimage_basicOpen_iff {L : Type u} [Field L] (a : Spec (CommRingCat.of L) ⟶ X) {V : X.Opens}
    (h : ⊤ ≤ a ⁻¹ᵁ V) (e : Γ(X, V)) :
    ⊤ ≤ a ⁻¹ᵁ X.basicOpen e ↔ evalHom a V h e ≠ 0 := by
  have h1 : (Spec (CommRingCat.of L)).basicOpen (a.appLE V ⊤ h e) = a ⁻¹ᵁ X.basicOpen e := by
    rw [Scheme.preimage_basicOpen, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res]
    exact top_inf_eq _
  rw [← h1, basicOpen_eq_of_affine', top_le_iff]
  exact primeSpectrum_basicOpen_eq_top_iff _

theorem exists_eval_mul_pow_eq {V V' : X.Opens} (hV : IsAffineOpen V) (e : Γ(X, V)) (he : X.basicOpen e ≤ V')
    (g : Γ(X, V')) :
    ∃ (p : Γ(X, V)) (n : ℕ), ∀ {L : Type u} [Field L] (a : Spec (CommRingCat.of L) ⟶ X)
      (h : ⊤ ≤ a ⁻¹ᵁ V), evalHom a V h e ≠ 0 →
      ∃ h' : ⊤ ≤ a ⁻¹ᵁ V', evalHom a V' h' g * (evalHom a V h e) ^ n = evalHom a V h p := by
  have := hV.isLocalization_basicOpen e
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hp⟩ :=
    IsLocalization.surj (Submonoid.powers e) (X.presheaf.map (homOfLE he).op g)
  refine ⟨p, n, fun {L} _ a h hne => ?_⟩
  have hD : ⊤ ≤ a ⁻¹ᵁ X.basicOpen e := (top_le_preimage_basicOpen_iff a h e).mpr hne
  refine ⟨hD.trans (Scheme.Hom.preimage_mono a he), ?_⟩
  have hp' := congrArg (evalHom a (X.basicOpen e) hD) hp
  rw [map_mul, evalHom_map a _ hD he] at hp'
  change _ * evalHom a (X.basicOpen e) hD (X.presheaf.map (homOfLE (X.basicOpen_le e)).op (e ^ n)) =
    evalHom a (X.basicOpen e) hD (X.presheaf.map (homOfLE (X.basicOpen_le e)).op p) at hp'
  rwa [evalHom_map a h hD, evalHom_map a h hD, map_pow] at hp'

theorem evalHom_congr {L : Type u} [CommRing L] {a b : Spec (CommRingCat.of L) ⟶ X} (hab : a = b) (V : X.Opens)
    (ha : ⊤ ≤ a ⁻¹ᵁ V) (hb : ⊤ ≤ b ⁻¹ᵁ V) : evalHom a V ha = evalHom b V hb := by
  subst hab; rfl

theorem eq_specMap_evalHom_comp_fromSpec {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ X)
    {V : X.Opens} (hV : IsAffineOpen V) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    a = Spec.map (CommRingCat.ofHom (evalHom a V h)) ≫ hV.fromSpec := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec a hV (isAffineOpen_top (Spec (CommRingCat.of L))) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
  rw [ofHom_evalHom, Spec.map_comp, Category.assoc, h1, ← Spec.map_comp_assoc, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem evalHom_specMap_comp_fromSpec {L : Type u} [CommRing L] {V : X.Opens} (hV : IsAffineOpen V)
    (Φ : Γ(X, V) →+* L) (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom Φ) ≫ hV.fromSpec) ⁻¹ᵁ V) :
    evalHom (Spec.map (CommRingCat.ofHom Φ) ≫ hV.fromSpec) V h = Φ := by
  have h1 := eq_specMap_evalHom_comp_fromSpec (Spec.map (CommRingCat.ofHom Φ) ≫ hV.fromSpec) hV h
  rw [cancel_mono, Spec.map_inj] at h1
  exact (congrArg CommRingCat.Hom.hom h1).symm

theorem top_le_preimage_of_mem {L : Type u} [CommRing L] [IsLocalRing L] (a : Spec (CommRingCat.of L) ⟶ X)
    {V : X.Opens} (h : a.base (IsLocalRing.closedPoint L) ∈ V) : ⊤ ≤ a ⁻¹ᵁ V := by
  rintro x -
  change a.base x ∈ V
  exact ((IsLocalRing.specializes_closedPoint x).map a.base.hom.continuous).mem_open V.2 h

variable {K : Type u} [Field K] (f : X ⟶ Spec (CommRingCat.of K))

private def _root_.AlgebraicGeometry.ProperBounded.algK (V : X.Opens) : K →+* Γ(X, V) :=
  (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

p2m_export "AlgebraicGeometry.ProperBounded" "algK"
theorem ofHom_algK (V : X.Opens) :
    CommRingCat.ofHom (algK f V) = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V le_top :=
  rfl

theorem fromSpec_comp_eq {V : X.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algK f V)) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of K))) hV
    (le_top : V ≤ f ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  rw [← h, ofHom_algK]

theorem evalHom_comp_algK {L : Type u} [CommRing L] (φ : K →+* L) (a : Spec (CommRingCat.of L) ⟶ X)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom φ)) (V : X.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    (evalHom a V h).comp (algK f V) = φ := by
  have h1 : f.appLE ⊤ V le_top ≫ a.appLE V ⊤ h = (Spec.map (CommRingCat.ofHom φ)).appTop := by
    rw [Scheme.Hom.appLE_comp_appLE, ← ha]
    exact Scheme.Hom.appLE_eq_app _
  have h2 : CommRingCat.ofHom ((evalHom a V h).comp (algK f V)) = CommRingCat.ofHom φ := by
    rw [CommRingCat.ofHom_comp, ofHom_evalHom, ofHom_algK, Category.assoc,
      reassoc_of% h1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg CommRingCat.Hom.hom h2

end Eval

section Ultra

variable {J : Type u} (L : J → Type u) [∀ j, Field (L j)] (𝔘 : Ultrafilter J)

def nullIdeal : Ideal (Π j, L j) where
  carrier := {x | ∀ᶠ j in 𝔘, x j = 0}
  add_mem' {x y} hx hy := by
    filter_upwards [hx, hy] with j hxj hyj
    simp [hxj, hyj]
  zero_mem' := by simp
  smul_mem' r {x} hx := by
    filter_upwards [hx] with j hxj
    simp [hxj]

def UProd : Type u := (Π j, L j) ⧸ nullIdeal L 𝔘

scoped instance : CommRing (UProd L 𝔘) := inferInstanceAs (CommRing ((Π j, L j) ⧸ nullIdeal L 𝔘))

def cls : (Π j, L j) →+* UProd L 𝔘 := Ideal.Quotient.mk (nullIdeal L 𝔘)

variable {L 𝔘}

theorem cls_surjective : Function.Surjective (cls L 𝔘) := Ideal.Quotient.mk_surjective

theorem cls_eq_cls_iff {x y : Π j, L j} : cls L 𝔘 x = cls L 𝔘 y ↔ ∀ᶠ j in 𝔘, x j = y j := by
  change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ y ↔ _
  rw [Ideal.Quotient.eq]
  change (∀ᶠ j in 𝔘, (x - y) j = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

theorem cls_eq_zero_iff {x : Π j, L j} : cls L 𝔘 x = 0 ↔ ∀ᶠ j in 𝔘, x j = 0 := by
  rw [← map_zero (cls L 𝔘), cls_eq_cls_iff]; rfl

theorem cls_ne_zero_iff {x : Π j, L j} : cls L 𝔘 x ≠ 0 ↔ ∀ᶠ j in 𝔘, x j ≠ 0 := by
  rw [Ne, cls_eq_zero_iff, Ultrafilter.eventually_not]

variable (L 𝔘) in
theorem isField_uProd : IsField (UProd L 𝔘) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h' : cls L 𝔘 0 = cls L 𝔘 1 := by simpa using h
    rw [cls_eq_cls_iff] at h'
    obtain ⟨j, hj⟩ := h'.exists
    exact zero_ne_one hj⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    obtain ⟨x, rfl⟩ := cls_surjective x
    refine ⟨cls L 𝔘 (fun j => (x j)⁻¹), ?_⟩
    rw [← map_mul, ← map_one (cls L 𝔘), cls_eq_cls_iff]
    filter_upwards [cls_ne_zero_iff.mp hx] with j hj
    simp [hj]

scoped instance : Field (UProd L 𝔘) := (isField_uProd L 𝔘).toField

theorem cls_inv (x : Π j, L j) : cls L 𝔘 (fun j => (x j)⁻¹) = (cls L 𝔘 x)⁻¹ := by
  by_cases hx : cls L 𝔘 x = 0
  · rw [hx, inv_zero, cls_eq_zero_iff]
    filter_upwards [cls_eq_zero_iff.mp hx] with j hj
    simp [hj]
  · symm
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← map_one (cls L 𝔘), cls_eq_cls_iff]
    filter_upwards [cls_ne_zero_iff.mp hx] with j hj
    simp [hj]

def uSubring (S : ∀ j, Subring (L j)) : Subring (UProd L 𝔘) :=
  Subring.map (cls L 𝔘)
    { carrier := {x | ∀ᶠ j in 𝔘, x j ∈ S j}
      mul_mem' := fun {x y} hx hy => by filter_upwards [hx, hy] with j hxj hyj; exact mul_mem hxj hyj
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => by filter_upwards [hx, hy] with j hxj hyj; exact add_mem hxj hyj
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by filter_upwards [hx] with j hxj; exact neg_mem hxj }

theorem cls_mem_uSubring_iff {S : ∀ j, Subring (L j)} {x : Π j, L j} :
    cls L 𝔘 x ∈ uSubring S ↔ ∀ᶠ j in 𝔘, x j ∈ S j := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    filter_upwards [hy, cls_eq_cls_iff.mp hxy] with j hyj hxyj
    rwa [← hxyj]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem mem_uSubring_or_inv_mem (S : ∀ j, ValuationSubring (L j)) (x : UProd L 𝔘) :
    x ∈ uSubring (fun j => (S j).toSubring) ∨ x⁻¹ ∈ uSubring (fun j => (S j).toSubring) := by
  obtain ⟨x, rfl⟩ := cls_surjective x
  rcases 𝔘.em (fun j => x j ∈ (S j).toSubring) with h | h
  · exact Or.inl (cls_mem_uSubring_iff.mpr h)
  · right
    rw [← cls_inv, cls_mem_uSubring_iff]
    filter_upwards [h] with j hj
    exact ((S j).mem_or_inv_mem (x j)).resolve_left hj

def saturation {R M : Type*} [CommRing R] [IsDomain R] [Field M] (φ : R →+* M) (V : Subring M)
    (hV : ∀ x : M, x ∈ V ∨ x⁻¹ ∈ V) (hR : ∀ r, φ r ∈ V) : ValuationSubring M where
  carrier := {x | ∃ r : R, r ≠ 0 ∧ φ r * x ∈ V}
  mul_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨t, ht, hy⟩
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : φ (r * t) * (x * y) = (φ r * x) * (φ t * y) := by rw [map_mul]; ring
    rw [this]; exact mul_mem hx hy
  one_mem' := ⟨1, one_ne_zero, by simpa only [map_one, one_mul] using hR 1⟩
  add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨t, ht, hy⟩
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : φ (r * t) * (x + y) = φ t * (φ r * x) + φ r * (φ t * y) := by rw [map_mul]; ring
    rw [this]; exact add_mem (mul_mem (hR t) hx) (mul_mem (hR r) hy)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨r, hr, hx⟩
    exact ⟨r, hr, by rw [mul_neg]; exact neg_mem hx⟩
  mem_or_inv_mem' x := by
    rcases hV x with h | h
    · exact Or.inl ⟨1, one_ne_zero, by simpa using h⟩
    · exact Or.inr ⟨1, one_ne_zero, by simpa using h⟩

end Ultra

section Main

variable {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {ι : Type v} (U : ι → X.Opens) (s : ∀ i, Finset Γ(X, U i))

structure BadDatum (c : R) where

  L : Type u
  [fld : Field L]
  [algR : Algebra R L]
  [algK : Algebra K L]
  [tow : IsScalarTower R K L]

  V : ValuationSubring L
  hRV : ∀ r : R, algebraMap R L r ∈ V

  a : Spec (CommRingCat.of L) ⟶ X
  ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L))
  bad : ∀ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i), ∃ g ∈ s i, algebraMap R L c * evalHom a (U i) h g ∉ V

attribute [scoped instance] BadDatum.fld BadDatum.algR BadDatum.algK BadDatum.tow

variable {K f U s}

theorem false_of_badDatum [IsProper f] (hcov : ⨆ i, U i = ⊤)
    (d : ∀ c : {c : R // c ≠ 0}, BadDatum K f U s c.1) : False := by
  classical

  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒲 := X.affineCover.finiteSubcover
  let W : 𝒲.I₀ → X.Opens := fun j => (𝒲.f j).opensRange
  have hWaff : ∀ j, IsAffineOpen (W j) := fun j => isAffineOpen_opensRange (𝒲.f j)
  have hWcov : ⨆ j, W j = ⊤ := 𝒲.iSup_opensRange

  haveI : Nonempty {c : R // c ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let F : Filter {c : R // c ≠ 0} := ⨅ c₀ : {c : R // c ≠ 0}, 𝓟 {c | c₀.1 ∣ c.1}
  haveI hF : F.NeBot := by
    refine Filter.iInf_neBot_of_directed' ?_ (fun c₀ => Filter.principal_neBot_iff.mpr ⟨c₀, dvd_rfl⟩)
    intro c₁ c₂
    refine ⟨⟨c₁.1 * c₂.1, mul_ne_zero c₁.2 c₂.2⟩, ?_, ?_⟩
    · exact Filter.principal_mono.mpr fun c (hc : c₁.1 * c₂.1 ∣ c.1) => (dvd_mul_right c₁.1 c₂.1).trans hc
    · exact Filter.principal_mono.mpr fun c (hc : c₁.1 * c₂.1 ∣ c.1) => (dvd_mul_left c₂.1 c₁.1).trans hc
  let 𝔘 : Ultrafilter {c : R // c ≠ 0} := Ultrafilter.of F
  have hdvd : ∀ c₀ : {c : R // c ≠ 0}, ∀ᶠ c in (𝔘 : Filter {c : R // c ≠ 0}), c₀.1 ∣ c.1 := fun c₀ =>
    Ultrafilter.of_le F (Filter.mem_iInf_of_mem c₀ (Filter.mem_principal_self _))

  let Lc : {c : R // c ≠ 0} → Type u := fun c => (d c).L
  let Lu : Type u := UProd Lc 𝔘
  let Vu : Subring Lu := uSubring (fun c => ((d c).V).toSubring)
  let φR : R →+* Lu := (cls Lc 𝔘).comp (RingHom.pi fun c => algebraMap R (d c).L)
  let φK : K →+* Lu := (cls Lc 𝔘).comp (RingHom.pi fun c => algebraMap K (d c).L)
  have hφ : φK.comp (algebraMap R K) = φR := by
    ext r
    change cls Lc 𝔘 _ = cls Lc 𝔘 _
    congr 1
    funext c
    exact (IsScalarTower.algebraMap_apply R K (d c).L r).symm
  have hRV : ∀ r, φR r ∈ Vu := fun r =>
    cls_mem_uSubring_iff.mpr (Filter.Eventually.of_forall fun c => (d c).hRV r)
  let W' : ValuationSubring Lu :=
    saturation φR Vu (mem_uSubring_or_inv_mem (fun c => (d c).V)) hRV
  have hKW : ∀ k, φK k ∈ W' := by
    intro k
    obtain ⟨n, m, hm, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    show ∃ r : R, r ≠ 0 ∧ φR r * φK _ ∈ Vu
    refine ⟨m, nonZeroDivisors.ne_zero hm, ?_⟩
    have hm' : algebraMap R K m ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hm
    have : φR m * φK (algebraMap R K n / algebraMap R K m) = φR n := by
      rw [← hφ]
      change φK (algebraMap R K m) * φK _ = φK (algebraMap R K n)
      rw [← map_mul, mul_div_cancel₀ _ hm']
    rw [this]
    exact hRV n
  let φKW : K →+* W' := φK.codRestrict W'.toSubring hKW

  have hall : ∀ c : {c : R // c ≠ 0}, ∃ j, ⊤ ≤ (d c).a ⁻¹ᵁ W j := fun c => by
    have hx : (d c).a.base default ∈ (⊤ : X.Opens) := trivial
    rw [← hWcov, TopologicalSpace.Opens.mem_iSup] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, (top_le_preimage_iff _ _).mpr hj⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, ∀ᶠ c in (𝔘 : Filter {c : R // c ≠ 0}), ⊤ ≤ (d c).a ⁻¹ᵁ W j :=
    Ultrafilter.eventually_exists_iff.mp (Filter.Eventually.of_forall hall)

  let ev : Γ(X, W j₀) → Π c : {c : R // c ≠ 0}, Lc c := fun g c =>
    if h : ⊤ ≤ (d c).a ⁻¹ᵁ W j₀ then evalHom (d c).a (W j₀) h g else 0
  have hev : ∀ (g) (c : {c : R // c ≠ 0}) (h : ⊤ ≤ (d c).a ⁻¹ᵁ W j₀), ev g c = evalHom (d c).a (W j₀) h g :=
    fun g c h => dif_pos h
  let Φ : Γ(X, W j₀) →+* Lu :=
    { toFun := fun g => cls Lc 𝔘 (ev g)
      map_one' := by
        rw [← map_one (cls Lc 𝔘), cls_eq_cls_iff]
        filter_upwards [hj₀] with c hc
        rw [hev _ c hc, map_one]; rfl
      map_mul' := fun x y => by
        rw [← map_mul, cls_eq_cls_iff]
        filter_upwards [hj₀] with c hc
        rw [Pi.mul_apply, hev _ c hc, hev _ c hc, hev _ c hc, map_mul]
      map_zero' := by
        rw [← map_zero (cls Lc 𝔘), cls_eq_cls_iff]
        filter_upwards [hj₀] with c hc
        rw [hev _ c hc, map_zero]; rfl
      map_add' := fun x y => by
        rw [← map_add, cls_eq_cls_iff]
        filter_upwards [hj₀] with c hc
        rw [Pi.add_apply, hev _ c hc, hev _ c hc, hev _ c hc, map_add] }
  have hΦ_apply : ∀ g, Φ g = cls Lc 𝔘 (ev g) := fun g => rfl
  have hΦK : Φ.comp (algK f (W j₀)) = φK := by
    ext k
    change cls Lc 𝔘 _ = cls Lc 𝔘 _
    rw [cls_eq_cls_iff]
    filter_upwards [hj₀] with c hc
    rw [hev _ c hc, ← RingHom.comp_apply, evalHom_comp_algK f (algebraMap K (d c).L) (d c).a (d c).ha]
    rfl
  obtain ⟨a, ha_def⟩ :
      ∃ a : Spec (CommRingCat.of Lu) ⟶ X, a = Spec.map (CommRingCat.ofHom Φ) ≫ (hWaff j₀).fromSpec :=
    ⟨_, rfl⟩
  have ha : a ≫ f = Spec.map (CommRingCat.ofHom φK) := by
    rw [ha_def, Category.assoc, fromSpec_comp_eq f (hWaff j₀), ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      hΦK]
  have ha₀ : ⊤ ≤ a ⁻¹ᵁ W j₀ := by
    rw [ha_def, top_le_iff]
    change Spec.map (CommRingCat.ofHom Φ) ⁻¹ᵁ ((hWaff j₀).fromSpec ⁻¹ᵁ W j₀) = ⊤
    rw [IsAffineOpen.fromSpec_preimage_self]
    rfl
  have hΦ : evalHom a (W j₀) ha₀ = Φ := by
    subst ha_def
    exact evalHom_specMap_comp_fromSpec (hWaff j₀) Φ ha₀

  have hVC : ValuativeCriterion.Existence f := by
    have hp : IsProper f := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1.existence
  have sq : CommSq a (Spec.map (CommRingCat.ofHom (algebraMap W' Lu))) f (Spec.map (CommRingCat.ofHom φKW)) := by
    constructor
    rw [ha, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let S : ValuativeCommSq f :=
    { R := W', K := Lu, i₁ := a, i₂ := Spec.map (CommRingCat.ofHom φKW), commSq := sq }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hVC S).exists_lift
  change Spec.map (CommRingCat.ofHom (algebraMap W' Lu)) ≫ l = a at hl₁

  obtain ⟨i₁, hi₁⟩ : ∃ i, l.base (IsLocalRing.closedPoint W') ∈ U i := by
    have hx : l.base (IsLocalRing.closedPoint W') ∈ (⊤ : X.Opens) := trivial
    rwa [← hcov, TopologicalSpace.Opens.mem_iSup] at hx
  have hl₁' : ⊤ ≤ l ⁻¹ᵁ U i₁ := top_le_preimage_of_mem l hi₁
  have ha₁ : ⊤ ≤ a ⁻¹ᵁ U i₁ := by
    rw [← hl₁]; exact fun x _ => hl₁' (Set.mem_univ _)
  have hW : ∀ g : Γ(X, U i₁), ∃ r : R, r ≠ 0 ∧ φR r * evalHom a (U i₁) ha₁ g ∈ Vu := by
    intro g
    have hmem : evalHom a (U i₁) ha₁ g ∈ W' := by
      rw [evalHom_congr hl₁.symm (U i₁) ha₁ (by rw [hl₁]; exact ha₁),
        evalHom_specMap_comp (algebraMap W' Lu) l (U i₁) hl₁']
      exact (evalHom l (U i₁) hl₁' g).2
    exact hmem

  obtain ⟨e, he, hxe⟩ := (hWaff j₀).exists_basicOpen_le
    ⟨a.base default, (top_le_preimage_iff a _).mp ha₁⟩ ((top_le_preimage_iff a _).mp ha₀)
  have hea : evalHom a (W j₀) ha₀ e ≠ 0 :=
    (top_le_preimage_basicOpen_iff a ha₀ e).mp ((top_le_preimage_iff a _).mpr hxe)
  have he𝔘 : ∀ᶠ c in (𝔘 : Filter {c : R // c ≠ 0}),
      ∃ h : ⊤ ≤ (d c).a ⁻¹ᵁ W j₀, evalHom (d c).a (W j₀) h e ≠ 0 := by
    have hne : Φ e ≠ 0 := by rwa [← hΦ]
    rw [hΦ_apply, cls_ne_zero_iff] at hne
    filter_upwards [hne, hj₀] with c hc hc₀
    exact ⟨hc₀, by rwa [← hev e c hc₀]⟩

  have key : ∀ g : Γ(X, U i₁), ∃ r : R, r ≠ 0 ∧ ∀ᶠ c in (𝔘 : Filter {c : R // c ≠ 0}),
      ∃ h : ⊤ ≤ (d c).a ⁻¹ᵁ U i₁, algebraMap R (d c).L r * evalHom (d c).a (U i₁) h g ∈ (d c).V := by
    intro g
    obtain ⟨r, hr, hrg⟩ := hW g
    obtain ⟨p, n, hp⟩ := exists_eval_mul_pow_eq (hWaff j₀) e he g
    obtain ⟨h₁', hpa⟩ := hp a ha₀ hea
    obtain ⟨q, hq⟩ := cls_surjective (evalHom a (U i₁) ha₁ g)
    refine ⟨r, hr, ?_⟩
    have h1 : ∀ᶠ c in (𝔘 : Filter {c : R // c ≠ 0}), algebraMap R (d c).L r * q c ∈ (d c).V := by
      have : φR r * evalHom a (U i₁) ha₁ g = cls Lc 𝔘 (fun c => algebraMap R (d c).L r * q c) := by
        rw [← hq]; rfl
      rw [this] at hrg
      exact cls_mem_uSubring_iff.mp hrg
    have h2 : ∀ᶠ c in (𝔘 : Filter {c : R // c ≠ 0}), q c * (ev e c) ^ n = ev p c := by
      have : cls Lc 𝔘 (fun c => q c * (ev e c) ^ n) = cls Lc 𝔘 (ev p) := by
        rw [← hΦ_apply p, ← hΦ, ← hpa, show evalHom a (U i₁) h₁' g = evalHom a (U i₁) ha₁ g from rfl, ← hq,
          hΦ, hΦ_apply, ← map_pow, ← map_mul]
        rfl
      exact cls_eq_cls_iff.mp this
    filter_upwards [h1, h2, he𝔘] with c hc1 hc2 hce
    obtain ⟨hc₀, hce⟩ := hce
    obtain ⟨hc₁, hcomp⟩ := hp (d c).a hc₀ hce
    refine ⟨hc₁, ?_⟩
    rw [hev e c hc₀, hev p c hc₀, ← hcomp] at hc2
    rwa [mul_right_cancel₀ (pow_ne_zero n hce) hc2] at hc1

  choose r hr hkey using key
  have hfin : ∀ᶠ c in (𝔘 : Filter {c : R // c ≠ 0}), ∀ g ∈ s i₁, r g ∣ c.1 ∧
      ∃ h : ⊤ ≤ (d c).a ⁻¹ᵁ U i₁, algebraMap R (d c).L (r g) * evalHom (d c).a (U i₁) h g ∈ (d c).V :=
    (Filter.eventually_all_finset (s i₁)).mpr fun g _ => (hdvd ⟨r g, hr g⟩).and (hkey g)
  obtain ⟨c, hcfin, hc₀, hce⟩ := (hfin.and he𝔘).exists
  have hc₁ : ⊤ ≤ (d c).a ⁻¹ᵁ U i₁ :=
    ((top_le_preimage_basicOpen_iff (d c).a hc₀ e).mpr hce).trans (Scheme.Hom.preimage_mono (d c).a he)
  obtain ⟨g, hgs, hbad⟩ := (d c).bad i₁ hc₁
  obtain ⟨⟨t, ht⟩, ⟨h', hmem⟩⟩ := hcfin g hgs
  apply hbad
  have : algebraMap R (d c).L c.1 * evalHom (d c).a (U i₁) hc₁ g =
      algebraMap R (d c).L t * (algebraMap R (d c).L (r g) * evalHom (d c).a (U i₁) h' g) := by
    have h1 : algebraMap R (d c).L c.1 = algebraMap R (d c).L (r g) * algebraMap R (d c).L t := by
      rw [← map_mul]; exact congrArg _ ht
    rw [h1]; ring
  rw [this]
  exact mul_mem ((d c).hRV t) hmem

def valuationSubringOf (V L : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [Algebra V L]
    [IsFractionRing V L] : ValuationSubring L :=
  { (algebraMap V L).range with
    mem_or_inv_mem' := fun x => by
      rcases ValuationRing.isInteger_or_isInteger V x with h | h
      · exact Or.inl h
      · exact Or.inr h }

theorem mem_valuationSubringOf_iff {V L : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Field L]
    [Algebra V L] [IsFractionRing V L] (x : L) :
    x ∈ valuationSubringOf V L ↔ x ∈ Set.range (algebraMap V L) :=
  Iff.rfl

end Main

end AlgebraicGeometry.ProperBounded
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.AlgebraicGeometry.ProperBounded"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.AlgebraicGeometry"

open AlgebraicGeometry.ProperBounded in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    {ι : Type v} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤) (s : ∀ i, Finset Γ(X, U i)) :
    ∃ c : R, c ≠ 0 ∧
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R V]
        (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L] [Algebra R L] [IsScalarTower R V L]
        [Algebra K L] [IsScalarTower R K L]
        (a : Spec (CommRingCat.of L) ⟶ X), a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i), ∀ g ∈ s i,
          algebraMap R L c * (Scheme.ΓSpecIso (CommRingCat.of L)).hom (a.appLE (U i) ⊤ h g) ∈
            Set.range (algebraMap V L) := by
  by_contra H
  have hbad : ∀ c : {c : R // c ≠ 0}, Nonempty (BadDatum K f U s c.1) := by
    intro c
    by_contra hne
    apply H
    refine ⟨c.1, c.2, ?_⟩
    intro V _ _ _ _ L _ _ _ _ _ _ _ a ha
    by_contra hP
    push Not at hP
    apply hne
    exact ⟨{ L := L
             V := valuationSubringOf V L
             hRV := fun r => ⟨algebraMap R V r, (IsScalarTower.algebraMap_apply R V L r).symm⟩
             a := a
             ha := ha
             bad := fun i h => hP i h }⟩
  exact false_of_badDatum hcov fun c => (hbad c).some

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.AlgebraicGeometry.ProperBounded"
end S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

theorem AlgebraicGeometry.exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper
    {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    {ι : Type v} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤) (s : ∀ i, Finset Γ(X, U i)) :
    ∃ c : R, c ≠ 0 ∧
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R V]
        (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L] [Algebra R L] [IsScalarTower R V L]
        [Algebra K L] [IsScalarTower R K L]
        (a : Spec (CommRingCat.of L) ⟶ X), a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i), ∀ g ∈ s i,
          algebraMap R L c * (Scheme.ΓSpecIso (CommRingCat.of L)).hom (a.appLE (U i) ⊤ h g) ∈
            Set.range (algebraMap V L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.solution
end
section
namespace FermatProofs.NeronFiniteModelFamily

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra FermatProofs.NeronFiniteModelFamily.NeronModelInfra"

universe u

namespace NeronModelInfra
p2m_export "NeronModelInfra" "pointGenericFibre pointGenericFibre_coe_comp_fst ModelFamily specGenericFibreInclusion SchemeHomOver"
namespace BoundedModels
p2m_open "NeronModelInfra"

open scoped nonZeroDivisors

section Algebra

variable {R : Type u} [CommRing R] [IsDomain R]
variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
variable {A : Type u} [CommRing A] [Algebra K A] [Algebra R A] [IsScalarTower R K A]

def model (s : Set A) (c : R) : Subalgebra R A :=
  Algebra.adjoin R ((fun g => algebraMap R A c * g) '' s)

omit [IsDomain R] in
theorem model_fg {s : Set A} (hs : s.Finite) (c : R) : (model s c).FG :=
  Subalgebra.fg_def.mpr ⟨_, hs.image _, rfl⟩

omit [IsDomain R] in
theorem finiteType_model {s : Set A} (hs : s.Finite) (c : R) : Algebra.FiniteType R (model s c) :=
  (Subalgebra.fg_iff_finiteType _).mp (model_fg hs c)

omit [IsDomain R] in
theorem mul_mem_model {s : Set A} (c : R) {g : A} (hg : g ∈ s) : algebraMap R A c * g ∈ model s c :=
  Algebra.subset_adjoin ⟨g, hg, rfl⟩

omit [IsDomain R] [IsFractionRing R K] in
theorem algebraMap_isUnit_of_ne_zero [FaithfulSMul R K] {r : R} (hr : r ≠ 0) : IsUnit (algebraMap R A r) := by
  rw [IsScalarTower.algebraMap_apply R K A]
  exact ((FaithfulSMul.algebraMap_injective R K).ne_iff' (map_zero _) |>.mpr hr).isUnit.map _

theorem exists_mul_mem_model {s : Set A} (hs : Algebra.adjoin K s = ⊤) {c : R} (hc : c ≠ 0) (z : A) :
    ∃ r : R, r ≠ 0 ∧ algebraMap R A r * z ∈ model s c := by
  have hz : z ∈ Algebra.adjoin K s := by rw [hs]; exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨c, hc, mul_mem_model c hx⟩
  | algebraMap k =>
    obtain ⟨n, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨d, nonZeroDivisors.ne_zero hd0, ?_⟩
    by_cases hd : algebraMap R K d = 0
    · exact absurd hd (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0)
    · have : algebraMap R A d * algebraMap K A (algebraMap R K n / algebraMap R K d) = algebraMap R A n := by
        rw [IsScalarTower.algebraMap_apply R K A, IsScalarTower.algebraMap_apply R K A, ← map_mul,
          mul_div_cancel₀ _ hd]
      rw [this]
      exact Subalgebra.algebraMap_mem _ n
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : algebraMap R A (r * t) * (x + y) =
        algebraMap R A t * (algebraMap R A r * x) + algebraMap R A r * (algebraMap R A t * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) hx)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : algebraMap R A (r * t) * (x * y) = (algebraMap R A r * x) * (algebraMap R A t * y) := by
      rw [map_mul]; ring
    rw [this]
    exact Subalgebra.mul_mem _ hx hy

theorem isLocalization_model {s : Set A} (hs : Algebra.adjoin K s = ⊤) {c : R} (hc : c ≠ 0) :
    IsLocalization ((nonZeroDivisors R).map (algebraMap R (model s c))) A where
  map_units := by
    rintro ⟨_, r, hr, rfl⟩
    change IsUnit (algebraMap (model s c) A (algebraMap R (model s c) r))
    rw [← IsScalarTower.algebraMap_apply]
    exact algebraMap_isUnit_of_ne_zero (K := K) (nonZeroDivisors.ne_zero hr)
  surj := by
    intro z
    obtain ⟨r, hr, hz⟩ := exists_mul_mem_model (K := K) hs hc z
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap R (model s c) r, r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩⟩, ?_⟩
    change z * algebraMap (model s c) A (algebraMap R (model s c) r) = algebraMap R A r * z
    rw [← IsScalarTower.algebraMap_apply, mul_comm]
  exists_of_eq := by
    intro x y h
    exact ⟨1, by rw [Subtype.ext (show (x : A) = y from h)]⟩

include K in

theorem isTorsionFree_model (s : Set A) (c : R) : Module.IsTorsionFree R (model s c) := by
  have hA : Module.IsTorsionFree R A := by
    refine ⟨fun r hr => ?_⟩
    have hr0 : r ≠ 0 := by rintro rfl; exact not_isRegular_zero hr
    intro x y hxy
    have hu := algebraMap_isUnit_of_ne_zero (K := K) (A := A) hr0
    have : algebraMap R A r * x = algebraMap R A r * y := by simpa [Algebra.smul_def] using hxy
    exact hu.mul_left_cancel this
  exact Function.Injective.moduleIsTorsionFree (model s c).val Subtype.val_injective (fun _ _ => rfl)

include K in

theorem flat_model [IsDedekindDomain R] (s : Set A) (c : R) : Module.Flat R (model s c) := by
  have := isTorsionFree_model (K := K) s c
  infer_instance

omit [IsDomain R] in

theorem exists_lift_model {s : Set A} (c : R)
    {R' K' : Type u} [CommRing R'] [CommRing K'] [Algebra R R'] [Algebra R' K'] [Algebra R K']
    [IsScalarTower R R' K'] (hinj : Function.Injective (algebraMap R' K'))
    (ψ : A →ₐ[R] K') (hψ : ∀ g ∈ s, ψ (algebraMap R A c * g) ∈ Set.range (algebraMap R' K')) :
    ∃ χ : model s c →ₐ[R] R', ∀ b : model s c, algebraMap R' K' (χ b) = ψ b := by
  let T : Subalgebra R K' := (IsScalarTower.toAlgHom R R' K').range
  have hle : (model s c).map ψ ≤ T := by
    rw [model, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hψ g hg
    exact ⟨y, hy⟩
  have hmem : ∀ b : model s c, ψ b ∈ Set.range (algebraMap R' K') := by
    intro b
    obtain ⟨y, hy⟩ := hle ⟨b, b.2, rfl⟩
    exact ⟨y, hy⟩
  choose χ hχ using hmem
  refine ⟨{ toFun := χ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
    fun b => hχ b⟩
  · apply hinj; rw [hχ]; simp
  · intro x y; apply hinj; rw [hχ, map_mul, hχ, hχ]; simp
  · apply hinj; rw [hχ]; simp
  · intro x y; apply hinj; rw [hχ, map_add, hχ, hχ]; simp
  · intro r; apply hinj; rw [hχ, ← IsScalarTower.algebraMap_apply]; simp

end Algebra

section Coordinates

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K))

def algK (V : AK.Opens) : K →+* Γ(AK, V) :=
  (gK.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

theorem ofHom_algK (V : AK.Opens) :
    CommRingCat.ofHom (algK K gK V) = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ gK.appLE ⊤ V le_top :=
  rfl

@[nolint unusedArguments]
def Coord (_R K : Type u) [Field K] {AK : Scheme.{u}} (_gK : AK ⟶ Spec (CommRingCat.of K)) (V : AK.Opens) : Type u :=
  Γ(AK, V)

variable (V : AK.Opens)

scoped instance : CommRing (Coord R K gK V) := inferInstanceAs (CommRing Γ(AK, V))

scoped instance : Algebra K (Coord R K gK V) := (algK K gK V).toAlgebra

scoped instance : Algebra R (Coord R K gK V) := ((algK K gK V).comp (algebraMap R K)).toAlgebra

scoped instance : IsScalarTower R K (Coord R K gK V) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem fromSpec_comp_eq {V : AK.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec ≫ gK = Spec.map (CommRingCat.ofHom (algK K gK V)) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec gK (isAffineOpen_top (Spec (CommRingCat.of K))) hV
    (le_top : V ≤ gK ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  rw [← h, ofHom_algK]

theorem finiteType_algK [LocallyOfFiniteType gK] {V : AK.Opens} (hV : IsAffineOpen V) :
    (algK K gK V).FiniteType := by
  have h1 : (gK.appLE ⊤ V le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType gK inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  exact h1.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective)

variable {K gK}

def evalHom {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ AK) (V : AK.Opens)
    (h : ⊤ ≤ a ⁻¹ᵁ V) : Γ(AK, V) →+* L :=
  (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp (a.appLE V ⊤ h).hom

theorem ofHom_evalHom {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ AK) (V : AK.Opens)
    (h : ⊤ ≤ a ⁻¹ᵁ V) :
    CommRingCat.ofHom (evalHom a V h) = a.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom :=
  rfl

theorem evalHom_apply {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ AK) (V : AK.Opens)
    (h : ⊤ ≤ a ⁻¹ᵁ V) (g : Γ(AK, V)) :
    evalHom a V h g = (Scheme.ΓSpecIso (CommRingCat.of L)).hom (a.appLE V ⊤ h g) :=
  rfl

theorem evalHom_comp_algK {L : Type u} [CommRing L] [Algebra K L] (a : Spec (CommRingCat.of L) ⟶ AK)
    (ha : a ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap K L))) (V : AK.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    (evalHom a V h).comp (algK K gK V) = algebraMap K L := by
  have h1 : gK.appLE ⊤ V le_top ≫ a.appLE V ⊤ h = (Spec.map (CommRingCat.ofHom (algebraMap K L))).appTop := by
    rw [Scheme.Hom.appLE_comp_appLE, ← ha]
    exact Scheme.Hom.appLE_eq_app _
  have h2 : CommRingCat.ofHom ((evalHom a V h).comp (algK K gK V)) = CommRingCat.ofHom (algebraMap K L) := by
    rw [CommRingCat.ofHom_comp, ofHom_evalHom, ofHom_algK, Category.assoc,
      reassoc_of% h1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg CommRingCat.Hom.hom h2

theorem eq_specMap_evalHom_comp_fromSpec {L : Type u} [CommRing L] (a : Spec (CommRingCat.of L) ⟶ AK)
    {V : AK.Opens} (hV : IsAffineOpen V) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    a = Spec.map (CommRingCat.ofHom (evalHom a V h)) ≫ hV.fromSpec := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec a hV (isAffineOpen_top (Spec (CommRingCat.of L))) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
  rw [ofHom_evalHom, Spec.map_comp, Category.assoc, h1, ← Spec.map_comp_assoc, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem top_le_preimage_of_mem {L : Type u} [CommRing L] [IsLocalRing L] (a : Spec (CommRingCat.of L) ⟶ AK)
    {V : AK.Opens} (h : a.base (IsLocalRing.closedPoint L) ∈ V) : ⊤ ≤ a ⁻¹ᵁ V := by
  rintro x -
  change a.base x ∈ V
  exact ((IsLocalRing.specializes_closedPoint x).map a.base.hom.continuous).mem_open V.2 h

end Coordinates

section Family

variable {R : Type u} [CommRing R] [IsDomain R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K))
variable {ι : Type u} (U : ι → AK.Opens) (s : ∀ i, Finset Γ(AK, U i)) (c : R)

variable (R) in

def gens (i : ι) : Set (Coord R K gK (U i)) := ((s i : Set Γ(AK, U i)) : Set Γ(AK, U i))

omit [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] in
variable (R) in
theorem mem_gens_iff (i : ι) (g : Γ(AK, U i)) : (g : Coord R K gK (U i)) ∈ gens R K gK U s i ↔ g ∈ s i :=
  Finset.mem_coe

def modelRing (i : ι) : Subalgebra R (Coord R K gK (U i)) :=
  model (A := Coord R K gK (U i)) (gens R K gK U s i) c

def memberX (i : ι) : Scheme.{u} := Spec (CommRingCat.of (modelRing K gK U s c i))

def memberStr (i : ι) : memberX K gK U s c i ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (modelRing K gK U s c i)))

def coordToMember (i : ι) : Spec Γ(AK, U i) ⟶ memberX K gK U s c i :=
  Spec.map (CommRingCat.ofHom (algebraMap (modelRing K gK U s c i) (Coord R K gK (U i))))

def coordStr (i : ι) : Spec Γ(AK, U i) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algK K gK (U i)))

variable {K gK U s c}

theorem isPullback_member (hs : ∀ i, Algebra.adjoin K (gens R K gK U s i) = ⊤)
    (hc : c ≠ 0) (i : ι) :
    IsPullback (coordToMember K gK U s c i) (coordStr K gK U i)
      (memberStr K gK U s c i) (specGenericFibreInclusion R K) := by
  have : IsLocalization ((nonZeroDivisors R).map (algebraMap R (modelRing K gK U s c i)))
      (Coord R K gK (U i)) := isLocalization_model (K := K) (hs i) hc
  have H : (algebraMap K (Coord R K gK (U i))).comp (algebraMap R K) =
      (algebraMap (modelRing K gK U s c i) (Coord R K gK (U i))).comp
        (algebraMap R (modelRing K gK U s c i)) := by
    ext r
    exact (IsScalarTower.algebraMap_apply R (modelRing K gK U s c i) (Coord R K gK (U i)) r)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (algebraMap R (modelRing K gK U s c i))
      (algebraMap K (Coord R K gK (U i))) H (nonZeroDivisors R))

theorem mono_coordToMember (hs : ∀ i, Algebra.adjoin K (gens R K gK U s i) = ⊤)
    (hc : c ≠ 0) (i : ι) : Mono (coordToMember K gK U s c i) := by
  have : IsLocalization ((nonZeroDivisors R).map (algebraMap R (modelRing K gK U s c i)))
      (Coord R K gK (U i)) := isLocalization_model (K := K) (hs i) hc
  have : IsPreimmersion (coordToMember K gK U s c i) :=
    IsPreimmersion.of_isLocalization (S := Coord R K gK (U i))
      ((nonZeroDivisors R).map (algebraMap R (modelRing K gK U s c i)))
  infer_instance

variable (hU : ∀ i, IsAffineOpen (U i))
variable (hs : ∀ i, Algebra.adjoin K (gens R K gK U s i) = ⊤) (hc : c ≠ 0)

def memberChart (i : ι) :
    SchemeHomOver (pullback.snd (memberStr K gK U s c i) (specGenericFibreInclusion R K)) gK :=
  ⟨(isPullback_member hs hc i).isoPullback.inv ≫ (hU i).fromSpec, by
    rw [Category.assoc, fromSpec_comp_eq K gK (hU i)]
    exact (isPullback_member hs hc i).isoPullback_inv_snd⟩

omit [IsDomain R] [IsFractionRing R K] in
theorem coordStr_eq (i : ι) : Spec.map (CommRingCat.ofHom (algK K gK (U i))) = coordStr K gK U i := rfl

scoped instance isOpenImmersion_memberChart (i : ι) : IsOpenImmersion (memberChart hU hs hc i).1 := by
  change IsOpenImmersion ((isPullback_member hs hc i).isoPullback.inv ≫ (hU i).fromSpec)
  infer_instance

def family : ModelFamily R K gK where
  ι := ι
  X := memberX K gK U s c
  str := memberStr K gK U s c
  chart := memberChart hU hs hc
  isOpenImmersion_chart := isOpenImmersion_memberChart hU hs hc

omit [IsDomain R] [IsFractionRing R K] in
theorem isAffine_memberX (i : ι) : IsAffine (memberX K gK U s c i) := by
  delta memberX; infer_instance

theorem flat_memberStr [IsDedekindDomain R] (i : ι) : Flat (memberStr K gK U s c i) := by
  have := flat_model (K := K) (A := Coord R K gK (U i)) (gens R K gK U s i) c
  delta memberStr
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr this)

omit [IsDomain R] [IsFractionRing R K] in
theorem locallyOfFiniteType_memberStr (i : ι) : LocallyOfFiniteType (memberStr K gK U s c i) := by
  have := finiteType_model (A := Coord R K gK (U i)) (s := gens R K gK U s i) (s i).finite_toSet c
  delta memberStr
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr this)

theorem catchesIndexOnePoints_family [IsLocalRing R]
    (hbd : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R V]
        (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L] [Algebra R L] [IsScalarTower R V L]
        [Algebra K L] [IsScalarTower R K L]
        (a : Spec (CommRingCat.of L) ⟶ AK), a ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i), ∀ g ∈ s i,
          algebraMap R L c * (Scheme.ΓSpecIso (CommRingCat.of L)).hom (a.appLE (U i) ⊤ h g) ∈
            Set.range (algebraMap V L)) :
    (family hU hs hc).CatchesIndexOnePoints := by
  intro R' _ _ _ _ _ K' _ _ _ _ _ _ _ _ a
  obtain ⟨i, h, hg⟩ := hbd R' K' a.1 a.2

  let A := Coord R K gK (U i)
  let ψr : A →+* K' := evalHom a.1 (U i) h
  have hψK : ψr.comp (algK K gK (U i)) = algebraMap K K' := evalHom_comp_algK a.1 a.2 (U i) h
  have hψR : ∀ r : R, ψr (algebraMap R A r) = algebraMap R K' r := fun r =>
    calc ψr (algebraMap R A r) = (ψr.comp (algK K gK (U i))) (algebraMap R K r) := rfl
      _ = algebraMap K K' (algebraMap R K r) := by rw [hψK]
      _ = algebraMap R K' r := (IsScalarTower.algebraMap_apply R K K' r).symm
  let ψ : A →ₐ[R] K' := { ψr with commutes' := hψR }
  have hψ : ∀ g ∈ gens R K gK U s i, ψ (algebraMap R A c * g) ∈ Set.range (algebraMap R' K') := by
    intro g hgs
    have := hg g ((mem_gens_iff R K gK U s i g).mp hgs)
    rwa [map_mul, show ψ (algebraMap R A c) = algebraMap R K' c from hψR c]
  obtain ⟨χ, hχ⟩ := exists_lift_model c (IsFractionRing.injective R' K') ψ hψ

  have hχR : (χ.toRingHom : modelRing K gK U s c i →+* R').comp (algebraMap R (modelRing K gK U s c i)) =
      algebraMap R R' :=
    χ.comp_algebraMap
  refine ⟨i, ⟨Spec.map (CommRingCat.ofHom (χ.toRingHom : modelRing K gK U s c i →+* R')), ?_⟩, ?_⟩
  · change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ : R →+* R' => Spec.map (CommRingCat.ofHom φ)) hχR
  · apply Subtype.ext
    change (pointGenericFibre _).1 ≫ (isPullback_member hs hc i).isoPullback.inv ≫ (hU i).fromSpec = a.1
    rw [eq_specMap_evalHom_comp_fromSpec a.1 (hU i) h, ← Category.assoc]
    congr 1
    haveI := mono_coordToMember hs hc i
    rw [← cancel_mono (coordToMember K gK U s c i), Category.assoc,
      (isPullback_member hs hc i).isoPullback_inv_fst]
    rw [pointGenericFibre_coe_comp_fst]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext b
    exact hχ b

end Family

end NeronModelInfra.BoundedModels
p2m_reactivate "FermatProofs.NeronFiniteModelFamily.NeronModelInfra FermatProofs.NeronFiniteModelFamily.NeronModelInfra.BoundedModels"
p2m_reactivate "FermatProofs.NeronFiniteModelFamily.NeronModelInfra"

open NeronModelInfra.BoundedModels in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K)) [IsProper gK] :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, IsAffine (M.X i) ∧ IsSeparated (M.str i) ∧ Flat (M.str i) ∧
        LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by

  haveI : CompactSpace AK := QuasiCompact.compactSpace_of_compactSpace gK
  let 𝒱 := AK.affineCover.finiteSubcover
  let U : 𝒱.I₀ → AK.Opens := fun j => (𝒱.f j).opensRange
  have hU : ∀ j, IsAffineOpen (U j) := fun j => isAffineOpen_opensRange (𝒱.f j)
  have hcov : ⨆ j, U j = ⊤ := 𝒱.iSup_opensRange

  have hgen : ∀ j, ∃ t : Finset (Coord R K gK (U j)), Algebra.adjoin K (t : Set (Coord R K gK (U j))) = ⊤ := by
    intro j
    have hft : Algebra.FiniteType K (Coord R K gK (U j)) := finiteType_algK K gK (hU j)
    exact hft.out
  choose s hs using hgen

  obtain ⟨c, hc, hbd⟩ :=
    AlgebraicGeometry.exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper (R := R) K gK U
      hcov s

  have hs' : ∀ j, Algebra.adjoin K (gens R K gK U s j) = ⊤ := fun j => hs j
  refine ⟨family hU hs' hc, ?_, ?_, catchesIndexOnePoints_family hU hs' hc hbd⟩
  · change Finite 𝒱.I₀
    infer_instance
  · intro j
    refine ⟨isAffine_memberX j, ?_, flat_memberStr j, locallyOfFiniteType_memberStr j, ?_⟩
    · change IsSeparated (Spec.map _)
      infer_instance
    · change QuasiCompact (Spec.map _)
      infer_instance

end
p2m_reactivate "FermatProofs.NeronFiniteModelFamily.NeronModelInfra FermatProofs.NeronFiniteModelFamily.NeronModelInfra.BoundedModels"
end NeronFiniteModelFamily
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.exists_modelFamily_finite_catchesIndexOnePoints_of_isProper
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K)) [IsProper gK] :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, IsAffine (M.X i) ∧ IsSeparated (M.str i) ∧ Flat (M.str i) ∧
        LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by p2m_exact_reverting @_root_.FermatProofs.NeronFiniteModelFamily.solution
end
section
namespace FermatProofs.NeronSmoothnessDefectBound

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

universe v w

open TensorProduct IsLocalRing

noncomputable section

namespace NeronSmootheningBound

section TorsionExponent

variable {S : Type u} [CommRing S] [IsDomain S]
variable {F₁ : Type v} {F₀ : Type w} [AddCommGroup F₁] [Module S F₁] [AddCommGroup F₀] [Module S F₀]

theorem smul_eq_zero_of_mem_torsion_of_comp_comp_eq_smul [Module.IsTorsionFree S F₀]
    (N : F₁ →ₗ[S] F₀) (H : F₀ →ₗ[S] F₁) (r : S) (hH : N ∘ₗ H ∘ₗ N = r • N)
    (x : F₀ ⧸ LinearMap.range N) (hx : x ∈ Submodule.torsion S (F₀ ⧸ LinearMap.range N)) :
    r • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨s, hs⟩, hsx⟩ := (Submodule.mem_torsion_iff _).mp hx

  have hsx' : (s : S) • x ∈ LinearMap.range N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hsx
  obtain ⟨y, hy⟩ := hsx'

  have key : s • (r • x - N (H x)) = 0 := by
    have h1 : N (H (N y)) = r • N y := by
      have := congrArg (fun φ => φ y) hH
      simpa using this
    rw [smul_sub, smul_comm s r x, ← hy, ← h1, hy, LinearMap.map_smul, LinearMap.map_smul]
    exact sub_self _
  have hs0 : (s : S) ≠ 0 := nonZeroDivisors.ne_zero hs
  have : r • x - N (H x) = 0 := by
    rcases smul_eq_zero.mp key with h | h
    · exact absurd h hs0
    · exact h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨H x, (sub_eq_zero.mp this).symm⟩

end TorsionExponent

section LengthBound

variable {S : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

theorem length_quotient_span_pow (ϖ : S) (hϖ : Irreducible ϖ) (c : ℕ) :
    Module.length S (S ⧸ Ideal.span {ϖ ^ c}) = c := by
  have : Ideal.span {ϖ ^ c} = maximalIdeal S ^ c := by
    rw [← Ideal.span_singleton_pow, hϖ.maximalIdeal_eq]
  rw [this]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal S c

variable {C : Type v} [AddCommGroup C] [Module S C]

omit [IsDiscreteValuationRing S] in

theorem torsion_inf_pow_smul_eq_bot (ϖ : S) (c : ℕ)
    (hkill : ∀ x ∈ Submodule.torsion S C, ϖ ^ c • x = 0) :
    Submodule.torsion S C ⊓ (Ideal.span {ϖ ^ c} • ⊤ : Submodule S C) = ⊥ := by
  rw [eq_bot_iff]
  rintro t ⟨ht, ht'⟩
  rw [Submodule.mem_bot]
  rw [Submodule.ideal_span_singleton_smul, SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists] at ht'
  obtain ⟨y, -, rfl⟩ := ht'

  by_cases hc : ϖ ^ c = 0
  · simp [hc]
  have hy : y ∈ Submodule.torsion S C := by
    obtain ⟨⟨s, hs⟩, hsy⟩ := (Submodule.mem_torsion_iff _).mp ht
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨s * ϖ ^ c, ?_⟩, ?_⟩
    · exact mul_mem_nonZeroDivisors.mpr ⟨hs, mem_nonZeroDivisors_of_ne_zero hc⟩
    · change (s * ϖ ^ c) • y = 0
      rw [mul_smul]; exact hsy
  exact hkill y hy

theorem length_torsion_le (ϖ : S) (hϖ : Irreducible ϖ) (c n : ℕ)
    (g : (Fin n → S) →ₗ[S] C) (hg : Function.Surjective g)
    (hkill : ∀ x ∈ Submodule.torsion S C, ϖ ^ c • x = 0) :
    Module.length S (Submodule.torsion S C) ≤ (n * c : ℕ) := by
  classical
  set I : Ideal S := Ideal.span {ϖ ^ c} with hI

  have hinj : Function.Injective ((I • (⊤ : Submodule S C)).mkQ ∘ₗ (Submodule.torsion S C).subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro t ht
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ht
    have : (t : C) ∈ Submodule.torsion S C ⊓ (I • ⊤ : Submodule S C) := ⟨t.2, ht⟩
    rw [torsion_inf_pow_smul_eq_bot ϖ c hkill, Submodule.mem_bot] at this
    exact (Submodule.mem_bot S).mpr (Subtype.ext this)
  have h1 := Module.length_le_of_injective _ hinj

  let m : Fin n → C ⧸ (I • (⊤ : Submodule S C)) := fun i => Submodule.Quotient.mk (g (Pi.single i 1))
  have hm : ∀ i, I ≤ LinearMap.ker (LinearMap.toSpanSingleton S _ (m i)) := by
    intro i r hr
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    change r • Submodule.Quotient.mk _ = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let φ : Fin n → ((S ⧸ I) →ₗ[S] C ⧸ (I • (⊤ : Submodule S C))) := fun i => I.liftQ _ (hm i)
  let ψ : (Fin n → S ⧸ I) →ₗ[S] C ⧸ (I • (⊤ : Submodule S C)) := ∑ i, φ i ∘ₗ LinearMap.proj i
  have hφ : ∀ (i : Fin n) (s : S), φ i (Submodule.Quotient.mk s) = s • m i := by
    intro i s
    simp only [φ, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
  have hψv : ∀ v : Fin n → S, ψ (fun i => Submodule.Quotient.mk (v i)) = Submodule.Quotient.mk (g v) := by
    intro v
    have hv : v = ∑ i, v i • Pi.single i (1 : S) := by
      ext j; simp [Pi.single_apply, Finset.sum_apply]
    simp only [ψ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, hφ, m]
    conv_rhs => rw [hv, map_sum]
    rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨v, rfl⟩ := ((Submodule.mkQ_surjective _).comp hg) z
    exact ⟨fun i => Submodule.Quotient.mk (v i), by rw [hψv]; rfl⟩
  have h2 := Module.length_le_of_surjective _ hψ
  have h3 : Module.length S (Fin n → S ⧸ I) = (n * c : ℕ) := by
    rw [Module.length_pi_of_fintype]
    have : Module.length S (S ⧸ I) = c := length_quotient_span_pow ϖ hϖ c
    rw [this]
    simp
  calc Module.length S (Submodule.torsion S C)
      ≤ Module.length S (C ⧸ (I • (⊤ : Submodule S C))) := h1
    _ ≤ Module.length S (Fin n → S ⧸ I) := h2
    _ = (n * c : ℕ) := h3

end LengthBound

section GeneralizedInverse

open TensorProduct

variable {A : Type u} [CommRing A]

theorem exists_comp_comp_eq_self_of_projective_coker
    {F₁ : Type v} {F₀ : Type w} [AddCommGroup F₁] [Module A F₁] [AddCommGroup F₀] [Module A F₀]
    [Module.Projective A F₀] (N : F₁ →ₗ[A] F₀)
    [Module.Projective A (F₀ ⧸ LinearMap.range N)] :
    ∃ H : F₀ →ₗ[A] F₁, N ∘ₗ H ∘ₗ N = N := by
  set q : F₀ →ₗ[A] F₀ ⧸ LinearMap.range N := (LinearMap.range N).mkQ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q (LinearMap.id) (Submodule.mkQ_surjective _)

  set e : F₀ →ₗ[A] F₀ := LinearMap.id - s ∘ₗ q
  have he : ∀ y, e y ∈ LinearMap.range N := by
    intro y
    have : q (e y) = 0 := by
      simp only [e, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      have := congrArg (fun φ => φ (q y)) hs
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, sub_self]
    rwa [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  have heN : ∀ z, e (N z) = N z := by
    intro z
    simp only [e, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    have : q (N z) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨z, rfl⟩
    rw [this, map_zero, sub_zero]
  let e' : F₀ →ₗ[A] LinearMap.range N := LinearMap.codRestrict _ e he
  obtain ⟨H, hH⟩ := Module.projective_lifting_property N.rangeRestrict e' N.surjective_rangeRestrict
  refine ⟨H, ?_⟩
  ext z
  have := congrArg (fun φ => ((φ (N z) : LinearMap.range N) : F₀)) hH
  simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, e'] at this
  simp only [LinearMap.comp_apply]
  rw [this, heN]

variable (π : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away π B]

noncomputable def baseChangeCokerEquiv (Q : Type u) [CommRing Q] [Algebra A Q]
    {F₁ : Type v} {F₀ : Type w} [AddCommGroup F₁] [Module A F₁] [AddCommGroup F₀] [Module A F₀]
    (N : F₁ →ₗ[A] F₀) :
    ((Q ⊗[A] F₀) ⧸ LinearMap.range (N.baseChange Q)) ≃ₗ[Q] Q ⊗[A] (F₀ ⧸ LinearMap.range N) := by
  refine (LinearMap.range (N.baseChange Q)).quotEquivOfEq _ ?_ ≪≫ₗ
    ((LinearMap.range N).mkQ.baseChange Q).quotKerEquivOfSurjective ?_
  ·
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have : (LinearMap.range N).mkQ ∘ₗ N = 0 := by ext; simp
      rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
    · intro x hx
      have hx' : x ∈ LinearMap.ker (((LinearMap.range N).mkQ).lTensor Q) := hx
      rw [lTensor_mkQ] at hx'
      obtain ⟨y, rfl⟩ := hx'
      obtain ⟨w, rfl⟩ := (LinearMap.lTensor_surjective Q N.surjective_rangeRestrict) y
      refine ⟨w, ?_⟩
      change (N.lTensor Q) w = _
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl
  · exact LinearMap.lTensor_surjective Q (Submodule.mkQ_surjective _)

end GeneralizedInverse

section ClearDenominators

open TensorProduct

variable {A : Type u} [CommRing A] (π : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away π B]

theorem exists_pow_smul_eq_zero_of_baseChange_eq_zero {n m : ℕ}
    (D : (Fin m → A) →ₗ[A] (Fin n → A)) (hD : D.baseChange B = 0) :
    ∃ k : ℕ, (π ^ k) • D = 0 := by
  classical

  have hentry : ∀ i j, algebraMap A B (LinearMap.toMatrix (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n)) D i j)
      = 0 := by
    intro i j
    have h := LinearMap.toMatrix_baseChange (A := B) D (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n))
    have := congrArg (fun M => M i j) h
    simp only [hD, map_zero, Matrix.zero_apply, Matrix.map_apply] at this
    exact this.symm
  have hk : ∀ ij : Fin n × Fin m, ∃ k : ℕ, π ^ k *
      LinearMap.toMatrix (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n)) D ij.1 ij.2 = 0 := by
    intro ij
    obtain ⟨⟨b, hb⟩, hb'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers π) B _).mp (hentry ij.1 ij.2)
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hb
    exact ⟨k, hb'⟩
  choose k hk using hk
  refine ⟨∑ ij, k ij, ?_⟩
  apply (LinearMap.toMatrix (Pi.basisFun A (Fin m)) (Pi.basisFun A (Fin n))).injective
  rw [map_smul, map_zero]
  ext i j
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  have hle : k (i, j) ≤ ∑ ij, k ij := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, add_comm, pow_add, mul_assoc, hk (i, j), mul_zero]

theorem exists_pow_smul_eq_baseChange {n m : ℕ}
    (H : (B ⊗[A] (Fin n → A)) →ₗ[B] (B ⊗[A] (Fin m → A))) :
    ∃ (c : ℕ) (H₀ : (Fin n → A) →ₗ[A] (Fin m → A)), H₀.baseChange B = (algebraMap A B (π ^ c)) • H := by
  classical
  let bn := Algebra.TensorProduct.basis B (Pi.basisFun A (Fin n))
  let bm := Algebra.TensorProduct.basis B (Pi.basisFun A (Fin m))
  let M : Matrix (Fin m) (Fin n) B := LinearMap.toMatrix bn bm H
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers π)
    (fun ij : Fin m × Fin n => M ij.1 ij.2)
  obtain ⟨c, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hb
  choose a ha using fun ij : Fin m × Fin n => hint ij
  let M₀ : Matrix (Fin m) (Fin n) A := fun i j => a (i, j)
  refine ⟨c, Matrix.toLin (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin m)) M₀, ?_⟩
  apply (LinearMap.toMatrix bn bm).injective
  rw [LinearMap.toMatrix_baseChange, LinearMap.toMatrix_toLin, map_smul]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, M₀]
  rw [ha (i, j)]
  simp [M, Algebra.smul_def]

theorem exists_comp_comp_eq_pow_smul {n m : ℕ}
    (N : (Fin m → A) →ₗ[A] (Fin n → A))
    [Module.Projective B (B ⊗[A] ((Fin n → A) ⧸ LinearMap.range N))] :
    ∃ (c : ℕ) (H : (Fin n → A) →ₗ[A] (Fin m → A)), N ∘ₗ H ∘ₗ N = (π ^ c) • N := by
  classical
  haveI : Module.Projective B ((B ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange B)) :=
    Module.Projective.of_equiv (baseChangeCokerEquiv B N).symm
  obtain ⟨HB, hHB⟩ := exists_comp_comp_eq_self_of_projective_coker (A := B) (N.baseChange B)
  obtain ⟨c, H₀, hH₀⟩ := exists_pow_smul_eq_baseChange π B HB

  have hz : (N ∘ₗ H₀ ∘ₗ N - (π ^ c) • N).baseChange B = 0 := by
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_comp, hH₀,
      LinearMap.baseChange_smul, LinearMap.smul_comp, LinearMap.comp_smul, hHB, algebraMap_smul]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply]
    exact sub_self _
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_of_baseChange_eq_zero π B _ hz
  refine ⟨k + c, (π ^ k) • H₀, ?_⟩
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hk
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hk]

end ClearDenominators

section Core

open TensorProduct

theorem length_torsion_eq_of_equiv {S : Type u} [CommRing S] {M : Type v} {M' : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') :
    Module.length S (Submodule.torsion S M) = Module.length S (Submodule.torsion S M') := by
  have : (Submodule.torsion S M).map (e : M →ₗ[S] M') = Submodule.torsion S M' := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      refine ⟨a, ?_⟩
      change (a : S) • (e : M →ₗ[S] M') x = 0
      change (a : S) • x = 0 at ha
      rw [← map_smul, ha, map_zero]
    · rintro ⟨a, ha⟩
      refine ⟨e.symm y, ⟨a, ?_⟩, by simp⟩
      change (a : S) • e.symm y = 0
      change (a : S) • y = 0 at ha
      rw [← map_smul, ha, map_zero]
  rw [← this]
  exact (e.submoduleMap (Submodule.torsion S M)).length_eq

theorem exists_bound_length_torsion_baseChange_kaehlerDifferential
    {R : Type u} [CommRing R] [IsNoetherianRing R] (π : R)
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away (algebraMap R A π) B]
    [Module.Projective B (B ⊗[A] Ω[A⁄R])] :
    ∃ C : ℕ, ∀ (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra A S],
      Irreducible (algebraMap A S (algebraMap R A π)) →
      Module.length S (Submodule.torsion S (S ⊗[A] Ω[A⁄R])) ≤ C := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  haveI : Module.FinitePresentation A Ω[A⁄R] := Module.finitePresentation_of_finite A _
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin A Ω[A⁄R]
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  let N : (Fin m → A) →ₗ[A] (Fin n → A) := Fintype.linearCombination A s
  have hN : LinearMap.range N = K := by rw [Fintype.range_linearCombination, hs]

  let eN : ((Fin n → A) ⧸ LinearMap.range N) ≃ₗ[A] Ω[A⁄R] :=
    (Submodule.quotEquivOfEq _ _ hN).trans e.symm
  haveI : Module.Projective B (B ⊗[A] ((Fin n → A) ⧸ LinearMap.range N)) :=
    Module.Projective.of_equiv (eN.baseChange A B _ _ ).symm
  obtain ⟨c, H, hH⟩ := exists_comp_comp_eq_pow_smul (algebraMap R A π) B N
  refine ⟨n * c, fun S _ _ _ _ hπ => ?_⟩

  set ϖ : S := algebraMap A S (algebraMap R A π) with hϖ
  have hHS : N.baseChange S ∘ₗ H.baseChange S ∘ₗ N.baseChange S = (ϖ ^ c) • N.baseChange S := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hH, LinearMap.baseChange_smul]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hϖ, ← map_pow (algebraMap A S), algebraMap_smul (A := S)]
  have hkill : ∀ x ∈ Submodule.torsion S ((S ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange S)),
      ϖ ^ c • x = 0 :=
    fun x hx => smul_eq_zero_of_mem_torsion_of_comp_comp_eq_smul _ _ _ hHS x hx

  let g : (Fin n → S) →ₗ[S] (S ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange S) :=
    (LinearMap.range (N.baseChange S)).mkQ ∘ₗ (TensorProduct.piScalarRight A S S (Fin n)).symm.toLinearMap
  have hg : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp (TensorProduct.piScalarRight A S S (Fin n)).symm.surjective
  have hle := length_torsion_le ϖ hπ c n g hg hkill

  have eS : ((S ⊗[A] (Fin n → A)) ⧸ LinearMap.range (N.baseChange S)) ≃ₗ[S] S ⊗[A] Ω[A⁄R] :=
    (baseChangeCokerEquiv S N).trans (eN.baseChange A S _ _)
  rw [← length_torsion_eq_of_equiv eS]
  exact hle

end Core

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable {R' : Type u} [CommRing R'] [IsLocalRing R'] (a : Spec (CommRingCat.of R') ⟶ X)

abbrev globalAlgebra : Algebra R Γ(X, ⊤) :=
  (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra

abbrev globalPointAlgebra : Algebra Γ(X, ⊤) R' :=
  ((Scheme.stalkClosedPointTo a).hom.comp
    (X.presheaf.germ ⊤ (a (IsLocalRing.closedPoint R')) trivial).hom).toAlgebra

theorem smoothnessDefect_eq_length_torsion_global [IsAffine X] :
    smoothnessDefect f a =
      (letI : Algebra R Γ(X, ⊤) := globalAlgebra f
       letI : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
       Module.length R' (Submodule.torsion R' (R' ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R]))) := by
  rw [smoothnessDefect_def]

  set x : X := a (IsLocalRing.closedPoint R') with hx
  letI iRA : Algebra R Γ(X, ⊤) := globalAlgebra f
  letI iAR' : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
  letI iRO : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  letI iOR' : Algebra (X.presheaf.stalk x) R' := pointAlgebra a
  letI iAO : Algebra Γ(X, ⊤) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, trivial⟩ : (⊤ : X.Opens))
  haveI : IsScalarTower R Γ(X, ⊤) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower Γ(X, ⊤) (X.presheaf.stalk x) R' :=
    IsScalarTower.of_algebraMap_eq' rfl

  haveI : IsLocalization.AtPrime (X.presheaf.stalk x)
      ((isAffineOpen_top X).primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens))).asIdeal :=
    (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  haveI : Algebra.FormallyEtale Γ(X, ⊤) (X.presheaf.stalk x) :=
    Algebra.FormallyEtale.of_isLocalization
      (((isAffineOpen_top X).primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens))).asIdeal.primeCompl)

  let e₁ : (X.presheaf.stalk x) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R] ≃ₗ[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(X, ⊤) (X.presheaf.stalk x)
  let e₂ : R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R] ≃ₗ[R']
      R' ⊗[X.presheaf.stalk x] ((X.presheaf.stalk x) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R]) :=
    (e₁.symm.baseChange (X.presheaf.stalk x) R' _ _)
  let e₃ : R' ⊗[X.presheaf.stalk x] ((X.presheaf.stalk x) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R]) ≃ₗ[R']
      R' ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(X, ⊤) (X.presheaf.stalk x) R' R' Ω[Γ(X, ⊤)⁄R]
  exact length_torsion_eq_of_equiv' (e₂.trans e₃)
where

  length_torsion_eq_of_equiv' {S : Type u} [CommRing S] {M M' : Type u}
      [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') :
      Module.length S (Submodule.torsion S M) = Module.length S (Submodule.torsion S M') := by
    have : (Submodule.torsion S M).map (e : M →ₗ[S] M') = Submodule.torsion S M' := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
      constructor
      · rintro ⟨x, ⟨a, ha⟩, rfl⟩
        refine ⟨a, ?_⟩
        change (a : S) • (e : M →ₗ[S] M') x = 0
        change (a : S) • x = 0 at ha
        rw [← map_smul, ha, map_zero]
      · rintro ⟨a, ha⟩
        refine ⟨e.symm y, ⟨a, ?_⟩, by simp⟩
        change (a : S) • e.symm y = 0
        change (a : S) • y = 0 at ha
        rw [← map_smul, ha, map_zero]
    rw [← this]
    exact (e.submoduleMap (Submodule.torsion S M)).length_eq

theorem algebraMap_globalPointAlgebra_globalAlgebra [Algebra R R']
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R'))) (r : R) :
    (letI : Algebra R Γ(X, ⊤) := globalAlgebra f
     letI : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
     algebraMap Γ(X, ⊤) R' (algebraMap R Γ(X, ⊤) r)) = algebraMap R R' r := by
  letI iRA : Algebra R Γ(X, ⊤) := globalAlgebra f
  letI iAR' : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
  change (Scheme.stalkClosedPointTo a).hom ((X.presheaf.germ ⊤ (a (IsLocalRing.closedPoint R')) trivial).hom
    (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))) = algebraMap R R' r

  have h1 := Scheme.Hom.germ_stalkMap_apply f ⊤ (a (IsLocalRing.closedPoint R')) trivial
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)

  change (Scheme.stalkClosedPointTo a).hom ((X.presheaf.germ (f ⁻¹ᵁ ⊤) (a (IsLocalRing.closedPoint R')) trivial).hom
    ((f.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))) = algebraMap R R' r
  rw [← h1]

  rw [← CommRingCat.comp_apply, ← Scheme.stalkClosedPointTo_comp]
  have key : ∀ (g : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)),
      g = Spec.map (CommRingCat.ofHom (algebraMap R R')) → ∀ s,
      (Scheme.stalkClosedPointTo g).hom
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R')) trivial).hom s) =
        algebraMap R R' ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom s) := by
    rintro g rfl s
    have h3 := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom (algebraMap R R'))
    have := congrArg (fun φ : (Spec (CommRingCat.of R)).presheaf.obj (Opposite.op ⊤) ⟶ CommRingCat.of R' =>
      φ.hom s) h3
    simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at this
    exact this
  refine (key (a ≫ f) ha _).trans ?_
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

section Away

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem isLocalization_away_of_irreducible (π : R) (hπ : Irreducible π) : IsLocalization.Away π K where
  map_units := by
    rintro ⟨s, n, rfl⟩
    exact isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hπ.ne_zero)))
  surj := by
    intro z
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) z
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
    refine ⟨⟨a * (v⁻¹ : Rˣ), ⟨π ^ n, n, rfl⟩⟩, ?_⟩
    have hvinv : algebraMap R K (v⁻¹ : Rˣ) * algebraMap R K (v : Rˣ) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp only at hz ⊢
    calc z * algebraMap R K (π ^ n)
        = z * algebraMap R K (π ^ n) * (algebraMap R K (v⁻¹ : Rˣ) * algebraMap R K (v : Rˣ)) := by
          rw [hvinv, mul_one]
      _ = z * algebraMap R K (b : R) * algebraMap R K (v⁻¹ : Rˣ) := by rw [hv, map_mul]; ring
      _ = algebraMap R K (a * (v⁻¹ : Rˣ)) := by rw [hz, map_mul]
  exists_of_eq := by
    intro x y h
    exact ⟨1, by simpa using (IsFractionRing.injective R K) h⟩

end Away

section GenericFibreSmooth

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (K : Type u) [CommRing K] [Algebra R K]

abbrev globalAlgebra' : Algebra R Γ(X, ⊤) :=
  (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra

theorem eq_isoSpec_hom_comp_Spec_map [IsAffine X] :
    (letI : Algebra R Γ(X, ⊤) := globalAlgebra' f
     f = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤)))) := by
  letI : Algebra R Γ(X, ⊤) := globalAlgebra' f
  have h1 : CommRingCat.ofHom (algebraMap R Γ(X, ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop := rfl
  rw [h1, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Scheme.isoSpec_Spec_hom,
    Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

theorem projective_baseChange_kaehlerDifferential_of_smooth_genericFibre [IsAffine X]
    (hK : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    (letI : Algebra R Γ(X, ⊤) := globalAlgebra' f
     Module.Projective (Γ(X, ⊤) ⊗[R] K) ((Γ(X, ⊤) ⊗[R] K) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R])) := by
  letI : Algebra R Γ(X, ⊤) := globalAlgebra' f
  set A : Type u := Γ(X, ⊤) with hA
  letI : Algebra K (A ⊗[R] K) := Algebra.TensorProduct.rightAlgebra

  have hf := eq_isoSpec_hom_comp_Spec_map f
  have hf' : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ 𝟙 _ = X.isoSpec.inv ≫ f := by
    rw [Category.comp_id, hf, Iso.inv_hom_id_assoc]
  let m := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Spec.map (CommRingCat.ofHom (algebraMap R K))) f (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    X.isoSpec.inv (𝟙 _) (𝟙 _) hf' (by simp)
  have hm : pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      m ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rw [pullback.lift_snd, Category.comp_id]
  haveI := hK
  have h2 : Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := by
    rw [hm]; infer_instance

  have h3 : Smooth (Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K) : K →ₐ[R] A ⊗[R] K) : K →+* A ⊗[R] K))) := by
    have := pullbackSpecIso_hom_snd R A K
    have e : Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K) : K →ₐ[R] A ⊗[R] K) : K →+* A ⊗[R] K))
        = (pullbackSpecIso R A K).inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
      rw [← this, Iso.inv_hom_id_assoc]
    rw [e]; infer_instance

  have h4 : RingHom.Smooth ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K) : K →ₐ[R] A ⊗[R] K) : K →+* A ⊗[R] K) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h3
  have h5 : Algebra.Smooth K (A ⊗[R] K) := h4
  haveI : Algebra.FormallySmooth K (A ⊗[R] K) := h5.formallySmooth
  haveI : Module.Projective (A ⊗[R] K) Ω[A ⊗[R] K⁄K] := Algebra.FormallySmooth.projective_kaehlerDifferential
  haveI : Algebra.IsPushout R K A (A ⊗[R] K) := Algebra.IsPushout.symm inferInstance
  exact Module.Projective.of_equiv (KaehlerDifferential.tensorKaehlerEquiv R K A (A ⊗[R] K)).symm

end GenericFibreSmooth

theorem irreducible_algebraMap_of_isIndexOneExtension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] (h : IsIndexOneExtension R R') (π : R) (hπ : Irreducible π) :
    Irreducible (algebraMap R R' π) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hπ ⊢
  rw [← h.map_maximalIdeal, hπ, Ideal.map_span, Set.image_singleton]

theorem finiteType_appTop_comp {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] :
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).FiniteType := by
  have h : f.appTop.hom.FiniteType := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp ‹_›
  exact h.comp (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)

section Invariance

open TensorProduct

theorem smoothnessDefect_comp_eq {R : Type u} [CommRing R] {U X : Scheme.{u}} (g : U ⟶ X)
    (f : X ⟶ Spec (CommRingCat.of R)) {R' : Type u} [CommRing R'] [IsLocalRing R']
    (a : Spec (CommRingCat.of R') ⟶ U) [IsIso (g.stalkMap (a (IsLocalRing.closedPoint R')))] :
    smoothnessDefect (g ≫ f) a = smoothnessDefect f (a ≫ g) := by
  rw [smoothnessDefect_def, smoothnessDefect_def]
  set p : U := a (IsLocalRing.closedPoint R') with hp
  change _ = (letI : Algebra R (X.presheaf.stalk (g p)) := stalkAlgebra f (g p)
    letI : Algebra (X.presheaf.stalk (g p)) R' := pointAlgebra (a ≫ g)
    Module.length R' (Submodule.torsion R' (R' ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R])))
  letI iRO : Algebra R (X.presheaf.stalk (g p)) := stalkAlgebra f (g p)
  letI iOR' : Algebra (X.presheaf.stalk (g p)) R' := pointAlgebra (a ≫ g)
  letI iRO' : Algebra R (U.presheaf.stalk p) := stalkAlgebra (g ≫ f) p
  letI iO'R' : Algebra (U.presheaf.stalk p) R' := pointAlgebra a
  letI iOO' : Algebra (X.presheaf.stalk (g p)) (U.presheaf.stalk p) := (g.stalkMap p).hom.toAlgebra
  haveI : IsScalarTower R (X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro r
      change stalkAlgebraMap (g ≫ f) p r = (g.stalkMap p).hom (stalkAlgebraMap f (g p) r)
      rw [stalkAlgebraMap_apply, stalkAlgebraMap_apply, Scheme.Hom.germ_stalkMap_apply g ⊤ p trivial]
      rfl)
  haveI : IsScalarTower (X.presheaf.stalk (g p)) (U.presheaf.stalk p) R' :=
    IsScalarTower.of_algebraMap_eq' (by
      change (Scheme.stalkClosedPointTo (a ≫ g)).hom = (Scheme.stalkClosedPointTo a).hom.comp (g.stalkMap p).hom
      rw [Scheme.stalkClosedPointTo_comp]
      rfl)
  haveI : IsLocalization.Away (1 : X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (g.stalkMap p))
  haveI : Algebra.FormallyEtale (X.presheaf.stalk (g p)) (U.presheaf.stalk p) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : X.presheaf.stalk (g p)))
  let e₁ : (U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R] ≃ₗ[U.presheaf.stalk p]
      Ω[U.presheaf.stalk p⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (X.presheaf.stalk (g p)) (U.presheaf.stalk p)
  let e₂ : R' ⊗[U.presheaf.stalk p] Ω[U.presheaf.stalk p⁄R] ≃ₗ[R']
      R' ⊗[U.presheaf.stalk p] ((U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R]) :=
    (e₁.symm.baseChange (U.presheaf.stalk p) R' _ _)
  let e₃ : R' ⊗[U.presheaf.stalk p] ((U.presheaf.stalk p) ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R])
      ≃ₗ[R'] R' ⊗[X.presheaf.stalk (g p)] Ω[X.presheaf.stalk (g p)⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange (X.presheaf.stalk (g p)) (U.presheaf.stalk p) R' R'
      Ω[X.presheaf.stalk (g p)⁄R]
  exact length_torsion_eq_of_equiv (e₂.trans e₃)

end Invariance

section Affine

theorem bound_of_isAffine {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (hK : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    ∃ c : ℕ, ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
      ∀ a : Spec (CommRingCat.of R') ⟶ X, a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) →
        smoothnessDefect f a ≤ c := by
  letI iRA : Algebra R Γ(X, ⊤) := globalAlgebra f
  haveI : Algebra.FiniteType R Γ(X, ⊤) := finiteType_appTop_comp f
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI := isLocalization_away_of_irreducible K π hπ
  haveI : IsLocalization.Away (algebraMap R Γ(X, ⊤) π) (Γ(X, ⊤) ⊗[R] K) :=
    IsLocalization.Away.tensor (S := Γ(X, ⊤)) π K
  haveI : Module.Projective (Γ(X, ⊤) ⊗[R] K) ((Γ(X, ⊤) ⊗[R] K) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R]) :=
    projective_baseChange_kaehlerDifferential_of_smooth_genericFibre f K hK
  obtain ⟨C, hC⟩ := exists_bound_length_torsion_baseChange_kaehlerDifferential π (A := Γ(X, ⊤))
    (Γ(X, ⊤) ⊗[R] K)
  refine ⟨C, fun R' _ _ _ _ h a ha => ?_⟩
  rw [smoothnessDefect_eq_length_torsion_global f a]
  letI iAR' : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
  have hirr : Irreducible (algebraMap Γ(X, ⊤) R' (algebraMap R Γ(X, ⊤) π)) := by
    rw [algebraMap_globalPointAlgebra_globalAlgebra f a ha π,
      IsDiscreteValuationRing.irreducible_iff_uniformizer, ← h,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.map_span, Set.image_singleton]
  exact_mod_cast hC R' hirr

end Affine

end NeronSmootheningBound

open NeronSmootheningBound in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ c : ℕ, ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
      ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
        smoothnessDefect f x.1 ≤ c  := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  have hsm : ∀ i, Smooth (pullback.snd (𝒰.f i ≫ f) (specGenericFibreInclusion R K)) := by
    intro i
    rw [← pullbackRightPullbackFstIso_inv_snd_snd f (specGenericFibreInclusion R K) (𝒰.f i)]
    haveI := hK
    infer_instance
  have hb : ∀ i, ∃ c : ℕ, ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
      ∀ a : Spec (CommRingCat.of R') ⟶ 𝒰.X i, a ≫ (𝒰.f i ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap R R')) →
        smoothnessDefect (𝒰.f i ≫ f) a ≤ c := fun i =>
    bound_of_isAffine K (𝒰.f i ≫ f) (by simpa only [specGenericFibreInclusion_eq] using hsm i)
  choose c hc using hb
  refine ⟨∑ i, c i, fun R' _ _ _ _ h x => ?_⟩
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (x.1 (IsLocalRing.closedPoint R'))
  have hrange : Set.range x.1 ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨z, rfl⟩
    have hz : x.1 z ⤳ x.1 (IsLocalRing.closedPoint R') :=
      (IsLocalRing.specializes_closedPoint z).map x.1.continuous
    exact (𝒰.f i).isOpenEmbedding.isOpen_range.stableUnderGeneralization hz ⟨y, hy⟩
  let a' := IsOpenImmersion.lift (𝒰.f i) x.1 hrange
  have ha' : a' ≫ 𝒰.f i = x.1 := IsOpenImmersion.lift_fac _ _ _
  have h1 : smoothnessDefect f x.1 = smoothnessDefect (𝒰.f i ≫ f) a' := by
    rw [← ha', smoothnessDefect_comp_eq]
  have h2 := hc i R' h a' (by rw [← Category.assoc, ha']; exact x.2)
  rw [h1]
  refine h2.trans ?_
  exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)

end
end NeronSmoothnessDefectBound
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.exists_forall_smoothnessDefect_le_of_smooth_pullback_snd
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ c : ℕ, ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'],
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
      ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
        smoothnessDefect f x.1 ≤ c := by p2m_exact_reverting @_root_.FermatProofs.NeronSmoothnessDefectBound.solution
end
section
namespace FermatProofs.NeronSmoothLiftIndexOne
attribute [-simp] AffineDilatation.coe_divElem

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TopologicalSpace

universe u

namespace NeronSmoothening

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

noncomputable def genericFibreMap {X' X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    pullback (u ≫ f) (specGenericFibreInclusion R K) ⟶ pullback f (specGenericFibreInclusion R K) :=
  pullback.map (u ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) u
    (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc (attr := simp)]
theorem genericFibreMap_fst {X' X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    genericFibreMap K f u ≫ pullback.fst f (specGenericFibreInclusion R K) =
      pullback.fst (u ≫ f) (specGenericFibreInclusion R K) ≫ u :=
  pullback.lift_fst _ _ _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc (attr := simp)]
theorem genericFibreMap_snd {X' X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    genericFibreMap K f u ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd (u ≫ f) (specGenericFibreInclusion R K) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in

theorem isIso_genericFibreMap_comp {X'' X' X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X)
    (w : X'' ⟶ X') [IsIso (genericFibreMap K f u)] [IsIso (genericFibreMap K (u ≫ f) w)] : IsIso (genericFibreMap K f (w ≫ u)) := by
  have h : genericFibreMap K f (w ≫ u) =
      (pullback.congrHom (Category.assoc w u f) rfl).hom ≫ genericFibreMap K (u ≫ f) w ≫ genericFibreMap K f u := by
    apply pullback.hom_ext
    · simp only [genericFibreMap, pullback.congrHom_hom, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id]
    · simp only [genericFibreMap, pullback.congrHom_hom, Category.assoc, pullback.lift_snd, Category.comp_id]
  rw [h]
  infer_instance

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in

theorem smooth_snd_of_isIso_genericFibreMap {X' X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X)
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) [IsIso (genericFibreMap K f u)] :
    Smooth (pullback.snd (u ≫ f) (specGenericFibreInclusion R K)) := by
  rw [← genericFibreMap_snd K f u]
  infer_instance

theorem mem_smoothLocus_of_apply_eq_bot {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K)))
    (y : X) (hy : f y = (⊥ : PrimeSpectrum R)) : y ∈ f.smoothLocus := by
  haveI : IsNoetherianRing (CommRingCat.of R) := inferInstanceAs (IsNoetherianRing R)
  haveI : Flat (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq, HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap R K).Flat
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat K (nonZeroDivisors R)
  have hpt : f y = (specGenericFibreInclusion R K) (⊥ : PrimeSpectrum K) := by
    rw [hy, specGenericFibreInclusion_eq]
    change (⊥ : PrimeSpectrum R) = PrimeSpectrum.comap (algebraMap R K) ⊥
    ext1
    change (⊥ : Ideal R) = Ideal.comap (algebraMap R K) ⊥
    rw [Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := specGenericFibreInclusion R K) y (⊥ : PrimeSpectrum K) hpt
  have hle := AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_isPullback
    (IsPullback.of_hasPullback f (specGenericFibreInclusion R K))
  haveI := hK
  have hz' : z ∈ (pullback.snd f (specGenericFibreInclusion R K)).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  have := hle hz'
  rwa [Scheme.Hom.mem_preimage, hz] at this

omit [IsDomain R] [IsDiscreteValuationRing R] in

theorem algebraMap_injective_of_isIndexOneExtension [IsDomain R] [IsDiscreteValuationRing R]
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] (h1 : IsIndexOneExtension R R') :
    Function.Injective (algebraMap R R') := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hprime : (RingHom.ker (algebraMap R R')).IsPrime := RingHom.ker_isPrime _
  have hmax : (RingHom.ker (algebraMap R R')).IsMaximal := hprime.isMaximal hne
  have heq : RingHom.ker (algebraMap R R') = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal hmax
  have hbot : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = ⊥ := by
    rw [← heq, Ideal.map_eq_bot_iff_le_ker]
  rw [h1.map_maximalIdeal] at hbot
  exact IsDiscreteValuationRing.not_a_field R' hbot

theorem apply_bot_mem_smoothLocus {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K)))
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] (h1 : IsIndexOneExtension R R')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f) :
    x.1 (⊥ : PrimeSpectrum R') ∈ f.smoothLocus := by
  apply mem_smoothLocus_of_apply_eq_bot K f hK
  rw [← Scheme.Hom.comp_apply, x.2]
  change PrimeSpectrum.comap (algebraMap R R') ⊥ = ⊥
  ext1
  change Ideal.comap (algebraMap R R') ⊥ = ⊥
  exact Ideal.comap_bot_of_injective _ (algebraMap_injective_of_isIndexOneExtension R' h1)

theorem exists_smoothening_of_le (n : ℕ) :
    ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f],
      Smooth (pullback.snd f (specGenericFibreInclusion R K)) →
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          smoothnessDefect f x.1 ≤ n) →
      ∃ (X' : Scheme.{u}) (u : X' ⟶ X),
        IsSeparated u ∧ LocallyOfFiniteType (u ≫ f) ∧ QuasiCompact (u ≫ f) ∧
        IsIso (genericFibreMap K f u) ∧
        (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
          [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
          ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
            ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ f),
              x'.1 ≫ u = x.1) ∧
        (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
          [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
          ∀ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ f),
            smoothnessDefect (u ≫ f) x'.1 = 0) := by
  induction n with
  | zero =>
    intro X f _ _ hK hδ
    refine ⟨X, 𝟙 X, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.id_comp]; infer_instance
    · rw [Category.id_comp]; infer_instance
    · unfold genericFibreMap
      infer_instance
    · intro R' _ _ _ _ _ h1 x
      exact ⟨⟨x.1, by rw [Category.id_comp]; exact x.2⟩, Category.comp_id _⟩
    · intro R' _ _ _ _ _ h1 x'
      obtain ⟨a, ha⟩ := x'
      have hx : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
        rwa [Category.id_comp] at ha
      have h := hδ R' h1 ⟨a, hx⟩
      simp only [Nat.cast_zero, nonpos_iff_eq_zero] at h
      simpa only [Category.id_comp] using h
  | succ n ih =>
    intro X f _ _ hK hδ

    obtain ⟨X₁, v, hsep, hloft, hqc, hiso, -, hlift, hdrop⟩ :=
      NeronModelInfra.exists_hom_isIso_smoothnessDefect_add_one_le_of_smooth_pullback_snd K f hK
    haveI := hsep; haveI := hloft; haveI := hqc
    haveI : IsIso (genericFibreMap K f v) := hiso
    have hK₁ : Smooth (pullback.snd (v ≫ f) (specGenericFibreInclusion R K)) :=
      smooth_snd_of_isIso_genericFibreMap K f v hK
    have hδ₁ : ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
          smoothnessDefect (v ≫ f) x.1 ≤ n := by
      intro R' _ _ _ _ _ h1 x₁
      have h := hdrop R' h1 x₁
      have hb : smoothnessDefect f (x₁.1 ≫ v) ≤ (n : ℕ∞) + 1 := by
        have := hδ R' h1 ⟨x₁.1 ≫ v, by rw [Category.assoc, x₁.2]⟩
        simpa only [Nat.cast_succ] using this
      have h' : smoothnessDefect (v ≫ f) x₁.1 + 1 ≤ (n : ℕ∞) + 1 :=
        h.trans (max_le le_add_self hb)
      exact (WithTop.add_le_add_iff_right WithTop.one_ne_top).mp h'

    obtain ⟨X', u', hsep', hloft', hqc', hiso', hlift', hzero'⟩ := ih (v ≫ f) hK₁ hδ₁
    haveI := hsep'; haveI := hloft'; haveI := hqc'
    haveI : IsIso (genericFibreMap K (v ≫ f) u') := hiso'
    refine ⟨X', u' ≫ v, inferInstance, ?_, ?_, isIso_genericFibreMap_comp K f v u', ?_, ?_⟩
    · rw [Category.assoc]; exact hloft'
    · rw [Category.assoc]; exact hqc'
    · intro R' _ _ _ _ _ h1 x
      obtain ⟨x₁, hx₁⟩ := hlift R' h1 x
      obtain ⟨x', hx'⟩ := hlift' R' h1 x₁
      refine ⟨⟨x'.1, by rw [Category.assoc, x'.2]⟩, ?_⟩
      change x'.1 ≫ u' ≫ v = x.1
      rw [← Category.assoc, hx', hx₁]
    · intro R' _ _ _ _ _ h1 x'
      obtain ⟨a, ha⟩ := x'
      have h2 : a ≫ u' ≫ v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
        simpa only [Category.assoc] using ha
      have h := hzero' R' h1 ⟨a, h2⟩
      simpa only [Category.assoc] using h

theorem isIso_genericFibreMap_smoothLocus {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType g]
    (hK : Smooth (pullback.snd g (specGenericFibreInclusion R K))) :
    IsIso (genericFibreMap K g g.smoothLocus.ι) := by
  set W : X.Opens := g.smoothLocus with hW
  set P := pullback g (specGenericFibreInclusion R K)

  have hrange : Set.range (pullback.fst g (specGenericFibreInclusion R K)) ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply mem_smoothLocus_of_apply_eq_bot K g hK
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    change PrimeSpectrum.comap (algebraMap R K) _ = ⊥
    ext1
    rw [PrimeSpectrum.comap_asIdeal]
    have : ((pullback.snd g (specGenericFibreInclusion R K)) z).asIdeal = ⊥ := by
      have hsub : Subsingleton (PrimeSpectrum K) := inferInstance
      have := hsub.elim ((pullback.snd g (specGenericFibreInclusion R K)) z) ⊥
      rw [this]; rfl
    rw [this]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  let l : P ⟶ (W : Scheme.{u}) := IsOpenImmersion.lift W.ι (pullback.fst g (specGenericFibreInclusion R K)) hrange
  have hl : l ≫ W.ι = pullback.fst g (specGenericFibreInclusion R K) := IsOpenImmersion.lift_fac _ _ _
  let inv : P ⟶ pullback (W.ι ≫ g) (specGenericFibreInclusion R K) :=
    pullback.lift l (pullback.snd g (specGenericFibreInclusion R K))
      (by rw [← Category.assoc, hl, pullback.condition])
  refine ⟨inv, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [← cancel_mono W.ι]
      simp only [Category.assoc, Category.id_comp, inv, pullback.lift_fst, hl]
      exact genericFibreMap_fst K g W.ι
    · simp only [Category.assoc, Category.id_comp, inv, pullback.lift_snd]
      exact genericFibreMap_snd K g W.ι
  · apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, genericFibreMap_fst, inv, pullback.lift_fst_assoc, hl]
    · simp only [Category.assoc, Category.id_comp, genericFibreMap_snd, inv, pullback.lift_snd]

theorem main {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (X' : Scheme.{u}) (u : X' ⟶ X),
      Smooth (u ≫ f) ∧ QuasiCompact (u ≫ f) ∧ IsSeparated u ∧
      IsIso (genericFibreMap K f u) ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ f), x'.1 ≫ u = x.1 := by
  haveI : IsNoetherianRing (CommRingCat.of R) := inferInstanceAs (IsNoetherianRing R)

  obtain ⟨c, hc⟩ := NeronModelInfra.exists_forall_smoothnessDefect_le_of_smooth_pullback_snd K f hK
  have hδ : ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
      [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
      ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
        smoothnessDefect f x.1 ≤ c :=
    fun R' _ _ _ _ _ h1 x => hc R' h1.map_maximalIdeal x

  obtain ⟨X₁, u₁, hsep, hloft, hqc, hiso, hlift, hzero⟩ := exists_smoothening_of_le K c f hK hδ
  haveI := hsep; haveI := hloft; haveI := hqc
  haveI : IsIso (genericFibreMap K f u₁) := hiso
  set g : X₁ ⟶ Spec (CommRingCat.of R) := u₁ ≫ f with hg
  have hK₁ : Smooth (pullback.snd g (specGenericFibreInclusion R K)) := smooth_snd_of_isIso_genericFibreMap K f u₁ hK

  set W : X₁.Opens := g.smoothLocus with hW
  refine ⟨W, W.ι ≫ u₁, ?_, ?_, inferInstance, ?_, ?_⟩
  ·
    change Smooth (W.ι ≫ u₁ ≫ f)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self W
  ·
    change QuasiCompact (W.ι ≫ u₁ ≫ f)
    haveI : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian g
    haveI : CompactSpace X₁ := QuasiCompact.compactSpace_of_compactSpace g
    haveI : IsNoetherian X₁ := ⟨⟩
    haveI : NoetherianSpace X₁ := inferInstance
    haveI : CompactSpace (W : Scheme.{u}) := NoetherianSpace.compactSpace (W : Set X₁)
    exact (quasiCompact_iff_compactSpace (W.ι ≫ u₁ ≫ f)).mpr inferInstance
  ·
    haveI : IsIso (genericFibreMap K (u₁ ≫ f) W.ι) := isIso_genericFibreMap_smoothLocus K g hK₁
    exact isIso_genericFibreMap_comp K f u₁ W.ι
  ·
    intro R' _ _ _ _ _ h1 x
    obtain ⟨x₁, hx₁⟩ := hlift R' h1 x
    have h0 : smoothnessDefect g x₁.1 = 0 := hzero R' h1 x₁
    have hgen : x₁.1 (⊥ : PrimeSpectrum R') ∈ g.smoothLocus := apply_bot_mem_smoothLocus K g hK₁ R' h1 x₁
    have hcl : x₁.1 (IsLocalRing.closedPoint R') ∈ W :=
      (NeronModelInfra.smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus g x₁.1 hgen).mp h0
    have hrange : Set.range x₁.1 ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      have htop := Scheme.preimage_eq_top_of_closedPoint_mem x₁.1 hcl
      have : p ∈ x₁.1 ⁻¹ᵁ W := by rw [htop]; trivial
      exact this
    refine ⟨⟨IsOpenImmersion.lift W.ι x₁.1 hrange, ?_⟩, ?_⟩
    · change IsOpenImmersion.lift W.ι x₁.1 hrange ≫ (W.ι ≫ u₁) ≫ f = _
      rw [Category.assoc, ← Category.assoc (IsOpenImmersion.lift W.ι x₁.1 hrange), IsOpenImmersion.lift_fac,
        ← hg, x₁.2]
    · change IsOpenImmersion.lift W.ι x₁.1 hrange ≫ W.ι ≫ u₁ = x.1
      rw [← Category.assoc, IsOpenImmersion.lift_fac, hx₁]

end NeronSmoothening

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (X' : Scheme.{u}) (u : X' ⟶ X),
      Smooth (u ≫ f) ∧ QuasiCompact (u ≫ f) ∧ IsSeparated u ∧
      IsIso (pullback.map (u ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) u
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ f), x'.1 ≫ u = x.1 :=
  NeronSmoothening.main K f hK
end NeronSmoothLiftIndexOne
end FermatProofs
end
section
attribute [-simp] AffineDilatation.coe_divElem

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.exists_smooth_hom_isIso_genericFibre_lift_of_isIndexOneExtension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (X' : Scheme.{u}) (u : X' ⟶ X),
      Smooth (u ≫ f) ∧ QuasiCompact (u ≫ f) ∧ IsSeparated u ∧
      IsIso (pullback.map (u ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) u
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ f), x'.1 ≫ u = x.1 := by p2m_exact_reverting @_root_.FermatProofs.NeronSmoothLiftIndexOne.solution
end
section
namespace FermatProofs.NeronPropertyOfLocalExtension
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace NeronMappingProperty

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem base_ne_closedPoint {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of K)) (p : S) :
    (s ≫ specGenericFibreInclusion R K).base p ≠ IsLocalRing.closedPoint R := by
  intro h
  change (specGenericFibreInclusion R K).base (s.base p) = IsLocalRing.closedPoint R at h
  rw [specGenericFibreInclusion_eq] at h
  have h1 := congrArg PrimeSpectrum.asIdeal h
  change (PrimeSpectrum.comap (CommRingCat.ofHom (algebraMap R K)).hom (s.base p)).asIdeal =
    IsLocalRing.maximalIdeal R at h1
  rw [PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom] at h1
  have h2 : (s.base p).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [h2, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)] at h1
  exact IsDiscreteValuationRing.not_a_field' (R := R) h1.symm

variable {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in

theorem genericFibreRestrict_one (LB : RelativeGroupLaw R g) {Z : Scheme.{u}}
    (z : Z ⟶ Spec (CommRingCat.of R)) :
    genericFibreRestrict R K g z (LB.one z) =
      (LB.genericFibre K).one (pullback.snd z (specGenericFibreInclusion R K)) := by
  rw [RelativeGroupLaw.baseChange_one,
    ← LB.one_natural z _ (pullback.fst z (specGenericFibreInclusion R K)) pullback.condition]
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [genericFibreRestrict_coe_comp_fst, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst,
      GoodReductionJacobian.schemeHomOverComp_coe]
  · rw [genericFibreRestrict_coe_comp_snd, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_snd]

variable [Smooth g] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]

omit [LocallyOfFiniteType g] in

theorem exists_extension (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).1)
    {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
      (pullback.snd g (specGenericFibreInclusion R K))) :
    ∃ u : SchemeHomOver z g, genericFibreRestrict R K g z u = uK := by

  let ι := specGenericFibreInclusion R K
  let T' := pullback z g
  let t' : T' ⟶ Spec (CommRingCat.of R) := pullback.fst z g ≫ z
  haveI : Smooth t' := inferInstance
  haveI : QuasiCompact t' := inferInstance
  let p₁ : SchemeHomOver t' z := ⟨pullback.fst z g, rfl⟩
  let p₂ : SchemeHomOver t' g := ⟨pullback.snd z g, pullback.condition.symm⟩

  let twistK : SchemeHomOver (pullback.snd t' ι) (pullback.snd g ι) :=
    (LB.genericFibre K).mul (pullback.snd t' ι)
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K z t' p₁) uK)
      (genericFibreRestrict R K g t' p₂)

  obtain ⟨V, v, hVη, hVs, hvK⟩ :=
    NeronModelInfra.exists_opens_extension_of_forall_nhds_extension R K g t' twistK (htw Z z uK)

  obtain ⟨W, d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension R LB t' V hVη hVs v
  obtain ⟨Φ, hΦ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension R LB t' V hVη
      hVs v W d hd

  have hgen : ∀ q : ↑(pullback t' ι), (pullback.fst t' ι).base q ∈ V := fun q =>
    hVη _ (by
      show (pullback.fst t' ι ≫ t').base q ≠ _
      rw [pullback.condition]; exact base_ne_closedPoint K _ q)
  let ℓ : pullback t' ι ⟶ ↑V :=
    IsOpenImmersion.lift V.ι (pullback.fst t' ι) (by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hgen q)
  have hℓ : ℓ ≫ V.ι = pullback.fst t' ι := IsOpenImmersion.lift_fac _ _ _
  let κ : pullback t' ι ⟶ pullback (V.ι ≫ t') ι :=
    pullback.lift ℓ (pullback.snd t' ι) (by rw [← Category.assoc, hℓ, pullback.condition])
  have hκ1 : κ ≫ pullback.fst (V.ι ≫ t') ι = ℓ := pullback.lift_fst _ _ _
  have hκ2 : κ ≫ pullback.snd (V.ι ≫ t') ι = pullback.snd t' ι := pullback.lift_snd _ _ _
  have hκ : κ ≫ pullback.map (V.ι ≫ t') ι t' ι V.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.map, pullback.lift_fst, ← Category.assoc, hκ1, hℓ, Category.id_comp]
    · rw [Category.assoc, pullback.map, pullback.lift_snd, ← Category.assoc, hκ2, Category.id_comp,
        Category.comp_id]
  have hΦK : genericFibreRestrict R K g t' Φ = twistK := by
    have h1 : κ ≫ (genericFibreRestrict R K g (V.ι ≫ t') v).1 = (genericFibreRestrict R K g t' Φ).1 := by
      apply pullback.hom_ext
      · rw [Category.assoc, genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst,
          ← Category.assoc, hκ1, ← hΦ, ← Category.assoc, hℓ]
      · rw [Category.assoc, genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd, hκ2]
    apply Subtype.ext
    rw [← h1, hvK, ← Category.assoc, hκ, Category.id_comp]

  let sec : Z ⟶ T' := pullback.lift (𝟙 Z) (LB.one z).1 (by rw [Category.id_comp, (LB.one z).2])
  have iota_sec1_eq_coord : sec ≫ pullback.fst z g = 𝟙 Z := pullback.lift_fst _ _ _
  have iota_sec2_eq_coord_inv : sec ≫ pullback.snd z g = (LB.one z).1 := pullback.lift_snd _ _ _
  have hsec : sec ≫ t' = z := by
    change sec ≫ pullback.fst z g ≫ z = z
    rw [← Category.assoc, iota_sec1_eq_coord, Category.id_comp]
  let s : SchemeHomOver z t' := ⟨sec, hsec⟩
  refine ⟨NeronModelInfra.schemeHomOverComp s Φ, ?_⟩
  rw [genericFibreRestrict_schemeHomOverComp, hΦK]

  let sK := genericFibreRestrict R K t' z s
  have hs1 : NeronModelInfra.schemeHomOverComp s p₁ = schemeHomOverId z := Subtype.ext iota_sec1_eq_coord
  have hs2 : NeronModelInfra.schemeHomOverComp s p₂ = LB.one z := Subtype.ext iota_sec2_eq_coord_inv
  have hnat : NeronModelInfra.schemeHomOverComp sK twistK =
      GoodReductionJacobian.schemeHomOverComp sK.1 sK.2 twistK := Subtype.ext rfl
  rw [hnat]
  change GoodReductionJacobian.schemeHomOverComp sK.1 sK.2
      ((LB.genericFibre K).mul (pullback.snd t' ι)
        (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K z t' p₁) uK)
        (genericFibreRestrict R K g t' p₂)) = uK
  rw [(LB.genericFibre K).mul_natural]
  have e1 : GoodReductionJacobian.schemeHomOverComp sK.1 sK.2
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K z t' p₁) uK) = uK := by
    have : NeronModelInfra.schemeHomOverComp sK (genericFibreRestrict R K z t' p₁) =
        schemeHomOverId (pullback.snd z ι) := by
      rw [← genericFibreRestrict_schemeHomOverComp, hs1, genericFibreRestrict_schemeHomOverId]
    apply Subtype.ext
    change sK.1 ≫ (genericFibreRestrict R K z t' p₁).1 ≫ uK.1 = uK.1
    have h2 := congrArg Subtype.val this
    rw [NeronModelInfra.schemeHomOverComp_coe, schemeHomOverId_coe] at h2
    rw [← Category.assoc, h2, Category.id_comp]
  have e2 : GoodReductionJacobian.schemeHomOverComp sK.1 sK.2 (genericFibreRestrict R K g t' p₂) =
      (LB.genericFibre K).one (pullback.snd z ι) := by
    have : NeronModelInfra.schemeHomOverComp sK (genericFibreRestrict R K g t' p₂) =
        genericFibreRestrict R K g z (LB.one z) := by
      rw [← genericFibreRestrict_schemeHomOverComp, hs2]
    rw [genericFibreRestrict_one K LB z] at this
    rw [← this]
    exact Subtype.ext rfl
  rw [e1, e2, (LB.genericFibre K).mul_one]

theorem main (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).1) :
    NeronModelPropertyBundle R K g where
  smooth := inferInstance
  separated := inferInstance
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance
  neronMapping := by
    apply NeronModelInfra.neronUniqueExtension_of_forall_quasiCompact R K g
    intro T t ht hqc
    haveI := ht
    haveI := hqc
    refine ⟨NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K g t, fun uK => ?_⟩
    exact exists_extension K LB htw t uK

end NeronMappingProperty

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    [Smooth g] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).1) :
    NeronModelPropertyBundle R K g :=
  NeronMappingProperty.main K LB htw
end NeronPropertyOfLocalExtension
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.neronModelPropertyBundle_of_forall_nhds_twist_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    [Smooth g] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).1) :
    NeronModelPropertyBundle R K g := by p2m_exact_reverting @_root_.FermatProofs.NeronPropertyOfLocalExtension.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory NeronModelInfra.ComponentReading.isDomain NeronModelInfra.MinimalComponentData.finite NeronModelInfra.ComponentReading.isDiscreteValuationRing NeronModelInfra.ComponentReading.locallyOfFiniteType NeronModelInfra.ComponentReading.smooth NeronModelInfra.MinimalComponentData.nonempty NeronModelInfra.ComponentReading.isOpenImmersion PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
attribute [-instance] AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt instTopologicallyFGOfFiniteType
attribute [-simp] AffineDilatation.coe_divElem PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj NeronModelInfra.MinimalComponentData.mk.injEq NeronModelInfra.ComponentReading.mk.injEq NeronModelInfra.ComponentReading.mk.sizeOf_spec NeronModelInfra.MinimalComponentData.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq PresheafOfModules.pushforwardCongr_inv_app_app_apply PresheafOfModules.pushforwardNatTrans_app_app_apply PresheafOfModules.pushforwardCongr_hom_app_app_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.DescentAction.toTriple_fst_assoc AlgebraicGeometry.DescentAction.invol_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst AlgebraicGeometry.DescentAction.flipMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst_assoc AlgebraicGeometry.DescentAction.unitMap_snd AlgebraicGeometry.DescentAction.eRel_snd AlgebraicGeometry.DescentAction.toTriple_fst AlgebraicGeometry.DescentAction.invol_invol AlgebraicGeometry.DescentAction.proj₁₃_snd AlgebraicGeometry.DescentAction.eRel_snd_assoc AlgebraicGeometry.DescentAction.invol_invol_assoc AlgebraicGeometry.DescentAction.invol_act AlgebraicGeometry.DescentAction.actMap_fst_assoc AlgebraicGeometry.DescentAction.flipMap_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst AlgebraicGeometry.DescentAction.invol_act_assoc AlgebraicGeometry.DescentAction.invol_fst_assoc AlgebraicGeometry.DescentAction.proj₁₃_snd_assoc AlgebraicGeometry.DescentAction.mk.injEq AlgebraicGeometry.DescentAction.flipMap_fst AlgebraicGeometry.DescentAction.proj₁₃_fst AlgebraicGeometry.DescentAction.invol_fst AlgebraicGeometry.DescentAction.unitMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_fst AlgebraicGeometry.DescentAction.toTriple_snd_assoc AlgebraicGeometry.DescentAction.invol_snd AlgebraicGeometry.DescentAction.actMap_snd AlgebraicGeometry.DescentAction.flipMap_snd AlgebraicGeometry.DescentAction.proj₁₃_fst_assoc AlgebraicGeometry.DescentAction.mk.sizeOf_spec AlgebraicGeometry.DescentAction.toTriple_snd
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace HenselianNeronModelExistence

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)}

noncomputable abbrev genericFibreHom {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    pullback (u ≫ f) (specGenericFibreInclusion R K) ⟶ pullback f (specGenericFibreInclusion R K) :=
  pullback.map (u ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) u
    (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc]
theorem genericFibreHom_snd {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    genericFibreHom K f u ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd (u ≫ f) (specGenericFibreInclusion R K) := by
  rw [pullback.lift_snd, Category.comp_id]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc]
theorem genericFibreHom_fst {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    genericFibreHom K f u ≫ pullback.fst f (specGenericFibreInclusion R K) =
      pullback.fst (u ≫ f) (specGenericFibreInclusion R K) ≫ u :=
  pullback.lift_fst _ _ _

theorem exists_smooth_modelFamily [Smooth gK]
    (M₀ : ModelFamily R K gK) (hfin : Finite M₀.ι)
    (hM₀ : ∀ i, IsSeparated (M₀.str i) ∧ LocallyOfFiniteType (M₀.str i) ∧ QuasiCompact (M₀.str i))
    (hpts : M₀.CatchesIndexOnePoints) :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by
  classical

  have hK : ∀ i, Smooth (pullback.snd (M₀.str i) (specGenericFibreInclusion R K)) := fun i => by
    rw [← (M₀.chart i).2]
    infer_instance
  have H : ∀ i, ∃ (X' : Scheme.{u}) (u : X' ⟶ M₀.X i),
      Smooth (u ≫ M₀.str i) ∧ QuasiCompact (u ≫ M₀.str i) ∧ IsSeparated u ∧
      IsIso (genericFibreHom K (M₀.str i) u) ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (M₀.str i),
          ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ M₀.str i),
            x'.1 ≫ u = x.1 := fun i => by
    haveI := (hM₀ i).2.1; haveI := (hM₀ i).2.2
    exact NeronModelInfra.exists_smooth_hom_isIso_genericFibre_lift_of_isIndexOneExtension K (M₀.str i) (hK i)
  choose X' u hsm hqc hsep hiso hlift using H
  let M : ModelFamily R K gK :=
    { ι := M₀.ι
      X := X'
      str := fun i => u i ≫ M₀.str i
      chart := fun i => NeronModelInfra.schemeHomOverComp ⟨genericFibreHom K (M₀.str i) (u i), genericFibreHom_snd K (M₀.str i) (u i)⟩ (M₀.chart i)
      isOpenImmersion_chart := fun i => by
        haveI := hiso i
        show IsOpenImmersion (genericFibreHom K (M₀.str i) (u i) ≫ (M₀.chart i).1)
        infer_instance }
  refine ⟨M, hfin, fun i => ?_, ?_⟩
  · haveI := hsm i; haveI := hqc i; haveI := hsep i; haveI := (hM₀ i).1
    refine ⟨hsm i, ?_, ?_, hqc i⟩
    · show IsSeparated (u i ≫ M₀.str i); infer_instance
    · show LocallyOfFiniteType (u i ≫ M₀.str i); infer_instance
  · intro R' _ _ _ _ _ K' _ _ _ _ _ _ _ hidx a
    obtain ⟨i, x, hx⟩ := hpts R' K' hidx a
    obtain ⟨x', hx'⟩ := hlift i R' hidx x
    refine ⟨i, x', ?_⟩
    rw [← hx]
    apply Subtype.ext
    show (pointGenericFibre (K := K) (K' := K') x').1 ≫ genericFibreHom K (M₀.str i) (u i) ≫ (M₀.chart i).1 =
      (pointGenericFibre (K := K) (K' := K') x).1 ≫ (M₀.chart i).1
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, genericFibreHom_fst, ← Category.assoc, pointGenericFibre_coe_comp_fst, Category.assoc, hx',
        pointGenericFibre_coe_comp_fst]
    · rw [Category.assoc, genericFibreHom_snd, pointGenericFibre_coe_comp_snd, pointGenericFibre_coe_comp_snd]

theorem isCommutative_genericFibre
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g) (LAK : RelativeGroupLaw K gK)
    (hc : LAK.IsCommutative)
    (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (hemul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
      NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
        LAK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y e)) :
    (LB.genericFibre K).IsCommutative := by
  intro T t x y
  have h := hemul t x y
  rw [hc, ← hemul t y x] at h
  apply Subtype.ext
  rw [← cancel_mono e.1]
  exact congrArg (fun s => s.1) h

end HenselianNeronModelExistence

open HenselianNeronModelExistence in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} (LAK : RelativeGroupLaw K gK)
    (hAK : AbelianSchemePropertyBundle K gK) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      NeronModelPropertyBundle R K g ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
        LB.mul t x y = LB.mul t y x) ∧
      IsIso e.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
          LAK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y e)) := by
  haveI : IsProper gK := hAK.proper
  haveI : Smooth gK := hAK.smooth
  haveI : GeometricallyIntegral gK := hAK.geometricallyIntegral
  have hc : LAK.IsCommutative :=
    GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_isProper_of_geometricallyIntegral LAK
  obtain ⟨M₀, hfin₀, hM₀, hpts₀⟩ :=
    NeronModelInfra.exists_modelFamily_finite_catchesIndexOnePoints_of_isProper (R := R) K gK
  obtain ⟨M, hfin, hM, hpts⟩ := exists_smooth_modelFamily K M₀ hfin₀
    (fun i => ⟨(hM₀ i).2.1, (hM₀ i).2.2.2.1, (hM₀ i).2.2.2.2⟩) hpts₀
  obtain ⟨B, g, LB, e, hsm, hsep, hloft, hqc, he, hemul, htw⟩ :=
    NeronModelInfra.exists_relativeGroupLaw_genericFibre_iso_nhds_twist_extension_of_catchesIndexOnePoints_of_henselianLocalRing_of_isCommutative
      (R := R) K LAK hc M hfin hM hpts
  haveI := hsm; haveI := hsep; haveI := hloft; haveI := hqc; haveI := he
  refine ⟨B, g, LB, e, ?_, ?_, he, hemul⟩
  · exact NeronModelInfra.neronModelPropertyBundle_of_forall_nhds_twist_extension K LB htw
  · have hgen : (LB.genericFibre K).IsCommutative := isCommutative_genericFibre K LB LAK hc e hemul
    have hLB : LB.IsCommutative :=
      GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_isCommutative_genericFibre K LB hgen
    intro T t x y
    exact hLB t x y
end S_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.ModelFamily.isOpenImmersion_chart PresheafOfModules.ExteriorPower.instModulePresheafAb PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory NeronModelInfra.ComponentReading.isDomain NeronModelInfra.MinimalComponentData.finite NeronModelInfra.ComponentReading.isDiscreteValuationRing NeronModelInfra.ComponentReading.locallyOfFiniteType NeronModelInfra.ComponentReading.smooth NeronModelInfra.MinimalComponentData.nonempty NeronModelInfra.ComponentReading.isOpenImmersion PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt instTopologicallyFGOfFiniteType
attribute [-simp] NeronModelInfra.pointGenericFibre_coe_comp_fst NeronModelInfra.pointGenericFibre_coe_comp_snd NeronModelInfra.ModelFamily.mk.injEq NeronModelInfra.ModelFamily.mk.sizeOf_spec AffineDilatation.coe_divElem PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj NeronModelInfra.MinimalComponentData.mk.injEq NeronModelInfra.ComponentReading.mk.injEq NeronModelInfra.ComponentReading.mk.sizeOf_spec NeronModelInfra.MinimalComponentData.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq PresheafOfModules.pushforwardCongr_inv_app_app_apply PresheafOfModules.pushforwardNatTrans_app_app_apply PresheafOfModules.pushforwardCongr_hom_app_app_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.DescentAction.toTriple_fst_assoc AlgebraicGeometry.DescentAction.invol_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst AlgebraicGeometry.DescentAction.flipMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst_assoc AlgebraicGeometry.DescentAction.unitMap_snd AlgebraicGeometry.DescentAction.eRel_snd AlgebraicGeometry.DescentAction.toTriple_fst AlgebraicGeometry.DescentAction.invol_invol AlgebraicGeometry.DescentAction.proj₁₃_snd AlgebraicGeometry.DescentAction.eRel_snd_assoc AlgebraicGeometry.DescentAction.invol_invol_assoc AlgebraicGeometry.DescentAction.invol_act AlgebraicGeometry.DescentAction.actMap_fst_assoc AlgebraicGeometry.DescentAction.flipMap_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst AlgebraicGeometry.DescentAction.invol_act_assoc AlgebraicGeometry.DescentAction.invol_fst_assoc AlgebraicGeometry.DescentAction.proj₁₃_snd_assoc AlgebraicGeometry.DescentAction.mk.injEq AlgebraicGeometry.DescentAction.flipMap_fst AlgebraicGeometry.DescentAction.proj₁₃_fst AlgebraicGeometry.DescentAction.invol_fst AlgebraicGeometry.DescentAction.unitMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_fst AlgebraicGeometry.DescentAction.toTriple_snd_assoc AlgebraicGeometry.DescentAction.invol_snd AlgebraicGeometry.DescentAction.actMap_snd
attribute [-simp] AlgebraicGeometry.DescentAction.flipMap_snd AlgebraicGeometry.DescentAction.proj₁₃_fst_assoc AlgebraicGeometry.DescentAction.mk.sizeOf_spec AlgebraicGeometry.DescentAction.toTriple_snd GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} (LAK : RelativeGroupLaw K gK)
    (hAK : AbelianSchemePropertyBundle K gK) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      NeronModelPropertyBundle R K g ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
        LB.mul t x y = LB.mul t y x) ∧
      IsIso e.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
          LAK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y e)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing.solution
end
