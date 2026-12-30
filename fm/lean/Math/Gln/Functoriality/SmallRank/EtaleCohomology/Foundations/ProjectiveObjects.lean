import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.LocallyConstantFunctions
section
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
section proj
variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
open DerivedCategory

theorem single_isKProj_3a (P : A) [Projective P] :
    CochainComplex.IsKProjective ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj P) := by
  have : ∀ n, Projective (((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj P).X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P n hn).projective
  exact CochainComplex.isKProjective_of_projective _ 0

theorem proj_zero_3a (P : A) [Projective P] (K : DerivedCategory A) (m : ℤ) (hm : m < 0) [K.IsLE m]
    (f : (singleFunctor A 0).obj P ⟶ K) : f = 0 := by
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isLE m
  have := single_isKProj_3a P
  let S := (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj P
  let f₁ : (CochainComplex.singleFunctor A 0 ⋙ Q).obj P ⟶ Q.obj L := (singleFunctorIsoCompQ A 0).inv.app P ≫ f ≫ e.hom
  let f₂ : Q.obj S ⟶ Q.obj L := f₁
  let f' : Qh.obj ((HomotopyCategory.quotient _ _).obj S) ⟶ Qh.obj ((HomotopyCategory.quotient _ _).obj L) :=
    (quotientCompQhIso A).hom.app S ≫ f₂ ≫ (quotientCompQhIso A).inv.app L
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective S ((HomotopyCategory.quotient _ _).obj L)).surjective f'
  obtain ⟨h, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective g
  have h0 : h = 0 := HomologicalComplex.from_single_hom_ext (IsZero.eq_of_tgt (L.isZero_of_isStrictlyLE m 0) _ _)
  have : f' = 0 := by rw [← hg, h0, Functor.map_zero, Functor.map_zero]
  have h2 : f₂ = 0 := by
    simp only [f'] at this
    rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this
  have h3 : f₁ = 0 := h2
  simp only [f₁] at h3
  rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h3

set_option linter.unusedSectionVars false
variable (P : A) [Projective P] (hP : ∀ F : A, (∀ g : P ⟶ F, g = 0) → IsZero F)
include hP

theorem isZero_3a (X : DerivedCategory A) [X.IsLE 0] [X.IsGE 0]
    (h : ∀ g : (singleFunctor A 0).obj P ⟶ X, g = 0) : IsZero X := by
  obtain ⟨F, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  have hF : IsZero F := hP F (fun g => (singleFunctor A 0).map_injective (by
    rw [Functor.map_zero]
    have := h ((singleFunctor A 0).map g ≫ e.inv)
    rwa [Preadditive.IsIso.comp_right_eq_zero] at this))
  exact ((singleFunctor A 0).map_isZero hF).of_iso e

theorem ge_3a (M : DerivedCategory A) [M.IsGE 0] (h : ∀ g : (singleFunctor A 0).obj P ⟶ M, g = 0) :
    M.IsGE 1 := by
  obtain ⟨X, Y, hX, hY, f, g, k, mem⟩ := TStructure.t.exists_triangle M 0 1 rfl
  have : X.IsLE 0 := ⟨hX⟩
  have : Y.IsGE 1 := ⟨hY⟩
  have mem' := inv_rot_of_distTriang _ mem
  have hY2 : Y⟦(-1 : ℤ)⟧.IsGE 2 := TStructure.t.isGE_shift Y 1 (-1) 2
  have : X.IsGE 0 := TStructure.t.isGE₂ _ mem' 0 (TStructure.t.isGE_of_ge (Y⟦(-1 : ℤ)⟧) 0 2)
    (inferInstanceAs (M.IsGE 0))
  have hz : IsZero X := isZero_3a P hP X (fun u => by
    obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ _ mem' u (h _)
    obtain rfl : v = 0 := TStructure.t.zero_of_isLE_of_isGE v 0 2 (by norm_num) inferInstance hY2
    rw [hv, zero_comp]; rfl)
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ mem).1 hz
  exact TStructure.t.isGE_of_iso (asIso g).symm 1

theorem le_3a (M : DerivedCategory A) [M.IsLE 0] (h : ∀ g : (singleFunctor A 0).obj P ⟶ M, g = 0) :
    M.IsLE (-1) := by
  obtain ⟨X, Y, hX, hY, f, g, k, mem⟩ := TStructure.t.exists_triangle M (-1) 0 (by norm_num)
  have : X.IsLE (-1) := ⟨hX⟩
  have : Y.IsGE 0 := ⟨hY⟩
  have mem' := rot_of_distTriang _ mem
  have : X⟦(1 : ℤ)⟧.IsLE (-2) := TStructure.t.isLE_shift X (-1) 1 (-2)
  have : Y.IsLE 0 := TStructure.t.isLE₂ _ mem' 0 (inferInstanceAs (M.IsLE 0))
    (TStructure.t.isLE_of_le (X⟦(1 : ℤ)⟧) (-2) 0)
  have hz : IsZero Y := isZero_3a P hP Y (fun w => by
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ mem w (proj_zero_3a P (X⟦(1 : ℤ)⟧) (-2) (by norm_num) _)
    obtain rfl : u = 0 := h u
    rw [hu, zero_comp])
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ mem).1 hz
  exact TStructure.t.isLE_of_iso (asIso f) (-1)

omit hP in
theorem isZero_of_forall_isGE_3a (Y : DerivedCategory A) (h : ∀ c : ℤ, Y.IsGE c) : IsZero Y := by
  have : Y.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]; intro i _
    have := h (i + 1); exact DerivedCategory.isZero_of_isGE Y (i + 1) i (by omega)
  have := h 1
  exact TStructure.t.isZero Y 0 1

omit hP in
theorem isZero_of_forall_isLE_3a (Y : DerivedCategory A) (h : ∀ c : ℤ, Y.IsLE c) : IsZero Y := by
  have : Y.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]; intro i _
    have := h (i - 1); exact DerivedCategory.isZero_of_isLE Y (i - 1) i (by omega)
  have := h (-1)
  exact TStructure.t.isZero Y (-1) 0

theorem isLE_iff_3a (K : DerivedCategory A) (b : ℤ) :
    K.IsLE b ↔ ∀ n, b < n → ∀ g : (singleFunctor A 0).obj P ⟶ K⟦n⟧, g = 0 := by
  constructor
  · intro hK n hn g
    have : K⟦n⟧.IsLE (b - n) := TStructure.t.isLE_shift K b n (b - n)
    exact proj_zero_3a P _ (b - n) (by omega) g
  · intro H
    obtain ⟨X, Y, hX, hY, f, g, k, mem⟩ := TStructure.t.exists_triangle K b (b + 1) rfl
    have : X.IsLE b := ⟨hX⟩
    have hY0 : Y.IsGE (b + 1) := ⟨hY⟩
    have key : ∀ c, b < c → ∀ w : (singleFunctor A 0).obj P ⟶ Y⟦c⟧, w = 0 := by
      intro c hc w
      have mem' := Triangle.shift_distinguished _ mem c
      have h1 : X⟦c⟧.IsLE (b - c) := TStructure.t.isLE_shift X b c (b - c)
      have h2 : X⟦c⟧⟦(1 : ℤ)⟧.IsLE (b - c - 1) := TStructure.t.isLE_shift (X⟦c⟧) (b - c) 1 (b - c - 1)
      obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ mem' w
        (proj_zero_3a P (X⟦c⟧⟦(1 : ℤ)⟧) (b - c - 1) (by omega) _)
      obtain rfl : u = 0 := H c hc u
      rw [hu, zero_comp]; rfl
    have hall : ∀ j : ℕ, Y.IsGE (b + 1 + j) := by
      intro j
      induction j with
      | zero => simpa using hY0
      | succ j ih =>
        have : Y⟦(b + 1 + j : ℤ)⟧.IsGE 0 := TStructure.t.isGE_shift Y (b + 1 + j) (b + 1 + j) 0
        have := ge_3a P hP (Y⟦(b + 1 + j : ℤ)⟧) (key (b + 1 + j) (by omega))
        exact TStructure.t.isGE_of_shift Y (b + 1 + ↑(j + 1)) (b + 1 + j) 1 (by push_cast; ring)
    have hz : IsZero Y := isZero_of_forall_isGE_3a Y (fun c => by
      obtain ⟨j, hj⟩ : ∃ j : ℕ, c ≤ b + 1 + j := ⟨(c - b - 1).toNat, by omega⟩
      have := hall j
      exact TStructure.t.isGE_of_ge Y c (b + 1 + j) hj)
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ mem).1 hz
    exact TStructure.t.isLE_of_iso (asIso f) b

theorem isGE_iff_3a (K : DerivedCategory A) (b : ℤ) :
    K.IsGE b ↔ ∀ n, n < b → ∀ g : (singleFunctor A 0).obj P ⟶ K⟦n⟧, g = 0 := by
  constructor
  · intro hK n hn g
    have : K⟦n⟧.IsGE (b - n) := TStructure.t.isGE_shift K b n (b - n)
    exact TStructure.t.zero_of_isLE_of_isGE g 0 (b - n) (by omega) inferInstance this
  · intro H
    obtain ⟨X, Y, hX, hY, f, g, k, mem⟩ := TStructure.t.exists_triangle K (b - 1) b (by ring)
    have hX0 : X.IsLE (b - 1) := ⟨hX⟩
    have : Y.IsGE b := ⟨hY⟩
    have key : ∀ c, c < b → ∀ u : (singleFunctor A 0).obj P ⟶ X⟦c⟧, u = 0 := by
      intro c hc u
      have mem' := inv_rot_of_distTriang _ (Triangle.shift_distinguished _ mem c)
      have h1 : Y⟦c⟧.IsGE (b - c) := TStructure.t.isGE_shift Y b c (b - c)
      have h2 : Y⟦c⟧⟦(-1 : ℤ)⟧.IsGE (b - c + 1) := TStructure.t.isGE_shift (Y⟦c⟧) (b - c) (-1) (b - c + 1)
      obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ _ mem' u (H c hc _)
      obtain rfl : v = 0 := TStructure.t.zero_of_isLE_of_isGE v 0 (b - c + 1) (by omega) inferInstance h2
      rw [hv, zero_comp]; rfl
    have hall : ∀ j : ℕ, X.IsLE (b - 1 - j) := by
      intro j
      induction j with
      | zero => simpa using hX0
      | succ j ih =>
        have : X⟦(b - 1 - j : ℤ)⟧.IsLE 0 := TStructure.t.isLE_shift X (b - 1 - j) (b - 1 - j) 0
        have := le_3a P hP (X⟦(b - 1 - j : ℤ)⟧) (key (b - 1 - j) (by omega))
        exact TStructure.t.isLE_of_shift X (b - 1 - ↑(j + 1)) (b - 1 - j) (-1) (by push_cast; ring)
    have hz : IsZero X := isZero_of_forall_isLE_3a X (fun c => by
      obtain ⟨j, hj⟩ : ∃ j : ℕ, b - 1 - j ≤ c := ⟨(b - 1 - c).toNat, by omega⟩
      have := hall j
      exact TStructure.t.isLE_of_le X (b - 1 - j) c hj)
    have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ mem).1 hz
    exact TStructure.t.isGE_of_iso (asIso g).symm b
end proj

section exact
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
open DerivedCategory

def homologyMapComplexIso (K : CochainComplex A ℤ) (n : ℤ) :
    ((F.mapHomologicalComplex _).obj K).homology n ≅ F.obj (K.homology n) :=
  (K.sc n).mapHomologyIso F

def dHomIso_3a (K : DerivedCategory A) (n : ℤ) :
    (homologyFunctor B n).obj (F.mapDerivedCategory.obj K) ≅ F.obj ((homologyFunctor A n).obj K) :=
  (homologyFunctor B n).mapIso (F.mapDerivedCategory.mapIso (Q.objObjPreimageIso K).symm ≪≫
      F.mapDerivedCategoryFactors.app (Q.objPreimage K)) ≪≫
    (homologyFunctorFactors B n).app _ ≪≫ homologyMapComplexIso F (Q.objPreimage K) n ≪≫
    F.mapIso ((homologyFunctorFactors A n).app (Q.objPreimage K)).symm ≪≫
    F.mapIso ((homologyFunctor A n).mapIso (Q.objObjPreimageIso K))

omit [HasDerivedCategory B] in
theorem isZero_iff_homology_3a (K : DerivedCategory A) :
    IsZero K ↔ ∀ n, IsZero ((homologyFunctor A n).obj K) := by
  refine ⟨fun h n => (homologyFunctor A n).map_isZero h, fun h => ?_⟩
  have : K.IsLE 0 := by rw [isLE_iff]; exact fun i _ => h i
  have : K.IsGE 1 := by rw [isGE_iff]; exact fun i _ => h i
  exact TStructure.t.isZero K 0 1

theorem isZero_map_iff_3a (K : DerivedCategory A) :
    IsZero (F.mapDerivedCategory.obj K) ↔ ∀ n, IsZero (F.obj ((homologyFunctor A n).obj K)) := by
  rw [isZero_iff_homology_3a]
  exact forall_congr' fun n => (Iso.isZero_iff (dHomIso_3a F K n))

theorem isLE_map_iff_3a (K : DerivedCategory A) (b : ℤ) :
    (F.mapDerivedCategory.obj K).IsLE b ↔ ∀ n, b < n → IsZero (F.obj ((homologyFunctor A n).obj K)) := by
  rw [isLE_iff]
  exact forall_congr' fun n => imp_congr_right fun _ => (Iso.isZero_iff (dHomIso_3a F K n))

theorem isGE_map_iff_3a (K : DerivedCategory A) (b : ℤ) :
    (F.mapDerivedCategory.obj K).IsGE b ↔ ∀ n, n < b → IsZero (F.obj ((homologyFunctor A n).obj K)) := by
  rw [isGE_iff]
  exact forall_congr' fun n => imp_congr_right fun _ => (Iso.isZero_iff (dHomIso_3a F K n))
end exact

theorem isIso_of_family_3a {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {ι : Type*} {D : ι → Type*} [∀ i, Category* (D i)] [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)]
    [∀ i, HasShift (D i) ℤ] [∀ i, ∀ n : ℤ, (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
    (G : ∀ i, C ⥤ D i) [∀ i, (G i).CommShift ℤ] [∀ i, (G i).IsTriangulated]
    (hZ : ∀ Z, (∀ i, IsZero ((G i).obj Z)) → IsZero Z) {X Y : C} (g : X ⟶ Y)
    (h : ∀ i, IsIso ((G i).map g)) : IsIso g := by
  obtain ⟨Z, v, w, mem⟩ := distinguished_cocone_triangle g
  refine (Triangle.isZero₃_iff_isIso₁ _ mem).1 (hZ Z fun i => ?_)
  have := (G i).map_distinguished _ mem
  exact (Triangle.isZero₃_iff_isIso₁ _ this).2 (h i)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
set_option linter.unusedSectionVars false
section tri
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem bij_smul_3a {P X Y : C} (h : X ⟶ Y) (s : ℤˣ)
    (H : Function.Bijective fun y : P ⟶ X => y ≫ h) : Function.Bijective fun y : P ⟶ X => y ≫ (s • h) := by
  have e : (fun y : P ⟶ X => y ≫ (s • h)) = (fun y => s • y) ∘ (fun y => y ≫ h) := by
    funext y; simp [Function.comp, Units.smul_def, Preadditive.comp_zsmul]
  rw [e]
  refine Function.Bijective.comp ?_ H
  exact ⟨fun a b hab => by simpa using congrArg (fun t => s⁻¹ • t) hab,
    fun a => ⟨s⁻¹ • a, by simp [smul_smul]⟩⟩

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem bij_iso_3a {P X Y X' Y' : C} (h : X ⟶ Y) (h' : X' ⟶ Y') (eX : X ≅ X') (eY : Y ≅ Y')
    (w : h ≫ eY.hom = eX.hom ≫ h')
    (H : Function.Bijective fun y : P ⟶ X => y ≫ h) : Function.Bijective fun y : P ⟶ X' => y ≫ h' := by
  have e : (fun y : P ⟶ X' => y ≫ h') = (fun z => z ≫ eY.hom) ∘ (fun y => y ≫ h) ∘ (fun y => y ≫ eX.inv) := by
    funext y; simp [w]
  rw [e]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp H ?_)
  · exact ⟨fun a b hab => by simpa using congrArg (fun t => t ≫ eY.inv) hab, fun a => ⟨a ≫ eY.inv, by simp⟩⟩
  · exact ⟨fun a b hab => by simpa using congrArg (fun t => t ≫ eX.hom) hab, fun a => ⟨a ≫ eX.hom, by simp⟩⟩

theorem isIso_of_post_3a (P : C) (hP : ∀ Z : C, (∀ (j : ℤ) (z : P ⟶ Z⟦j⟧), z = 0) → IsZero Z)
    {A B : C} (g : A ⟶ B) (H : ∀ j : ℤ, Function.Bijective fun y : P ⟶ A⟦j⟧ => y ≫ g⟦j⟧') : IsIso g := by
  obtain ⟨Z, v, w, mem⟩ := distinguished_cocone_triangle g
  refine (Triangle.isZero₃_iff_isIso₁ _ mem).1 (hP Z fun j z => ?_)
  let T' := (Triangle.shiftFunctor C j).obj (Triangle.mk g v w)
  have mem' : T' ∈ distTriang C := Triangle.shift_distinguished _ mem j
  have H1 : Function.Bijective fun y : P ⟶ T'.obj₁ => y ≫ T'.mor₁ := bij_smul_3a _ _ (H j)
  have H2 : Function.Bijective fun y : P ⟶ T'.obj₁⟦(1 : ℤ)⟧ => y ≫ T'.mor₁⟦(1 : ℤ)⟧' := by
    have e : T'.mor₁⟦(1 : ℤ)⟧' = (j.negOnePow : ℤˣ) • (g⟦j⟧'⟦(1 : ℤ)⟧') := by
      simp only [T', Triangle.shiftFunctor, Units.smul_def, Triangle.mk_mor₁]
      exact Functor.map_zsmul _
    rw [e]
    refine bij_smul_3a _ _ (bij_iso_3a (g⟦j + 1⟧') _ ((shiftFunctorAdd' C j 1 (j + 1) rfl).app A)
      ((shiftFunctorAdd' C j 1 (j + 1) rfl).app B) ?_ (H (j + 1)))
    exact (shiftFunctorAdd' C j 1 (j + 1) rfl).hom.naturality g
  let z' : P ⟶ T'.obj₃ := z
  have h3 : z' ≫ T'.mor₃ = 0 := H2.1 (by
    show (z' ≫ T'.mor₃) ≫ T'.mor₁⟦(1 : ℤ)⟧' = 0 ≫ T'.mor₁⟦(1 : ℤ)⟧'
    rw [Category.assoc, comp_distTriang_mor_zero₃₁ _ mem', comp_zero, zero_comp])
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ mem' z' h3
  obtain ⟨y, rfl⟩ := H1.2 u
  simp only at hu
  show z' = 0
  rw [hu, Category.assoc, comp_distTriang_mor_zero₁₂ _ mem', comp_zero]
end tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject
noncomputable section
namespace EtaleCohomologyTheory
variable (Λ : Type) [CommRing Λ] {X : SmallScheme₂}

theorem isZero_of_family_3a {ι : Type*} {Ω : ι → Type} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Sp (Ω i) ⟶ X) (hs : ⋃ i, Set.range (s i) = Set.univ) (G : Sh Λ X)
    (h : ∀ i, IsZero ((stalk Λ (s i)).obj G)) : IsZero G := by
  have hP := Scheme.isConservative_pointSmallEtale s hs
  have J := hP.jointlyReflectIsomorphisms (ModuleCat.{0} Λ)
  have : IsIso (0 : G ⟶ 0) := by
    refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ J _ _ _ (fun Φ => ?_)
    obtain ⟨_, ⟨i⟩⟩ := Φ
    have h1 := h i
    have h2 : IsZero ((stalk Λ (s i)).obj 0) := (stalk Λ (s i)).map_isZero (isZero_zero _)
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
  exact (isZero_zero _).of_iso (asIso (0 : G ⟶ 0))

section pt
variable {C : Type*} [Category* C] {J : GrothendieckTopology C} (Φ : GrothendieckTopology.Point.{0} J)
  {A : Type*} [Category* A] [HasColimitsOfSize.{0, 0} A]

theorem toPresheafFiber_isIso_3a (T : C) (t : Φ.fiber.obj T)
    (hI : IsInitial (Φ.fiber.elementsMk T t)) (P : Cᵒᵖ ⥤ A) : IsIso (Φ.toPresheafFiber T t P) :=
  isIso_ι_of_isTerminal hI.op _
end pt

section field
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

lemma fiber_map_left_3a {V W : (Sp Ω).Etale} (a : V ⟶ W) (t : (Scheme.pointSmallEtale (𝟙 (Sp Ω))).fiber.obj V) :
    ((Scheme.pointSmallEtale (𝟙 (Sp Ω))).fiber.map a t).left = t.left ≫ a.left := rfl

def topInit_3a : IsInitial ((Scheme.pointSmallEtale (𝟙 (Sp Ω))).fiber.elementsMk (top (Sp Ω)) (𝟙 _)) :=
  IsInitial.ofUniqueHom (fun e => ⟨etaleHomMk e.2.left (Over.w e.2), by
      apply Over.OverMorphism.ext; rw [fiber_map_left_3a]; exact Category.id_comp _⟩)
    (fun e m => by
      apply Functor.Elements.hom_ext; apply e_ext
      have := congrArg (fun a => a.left) m.2
      exact (Category.id_comp _).symm.trans this)

variable (Ω) in
def gammaStalk_3a : Γ' Λ (Sp Ω) ≅ stalk Λ (𝟙 (Sp Ω)) :=
  NatIso.ofComponents (fun F => @asIso _ _ _ _
      ((Scheme.pointSmallEtale (𝟙 (Sp Ω))).toPresheafFiber (top (Sp Ω)) (𝟙 _) F.obj)
      (toPresheafFiber_isIso_3a _ _ _ topInit_3a _))
    (fun f => ((Scheme.pointSmallEtale _).toPresheafFiber_naturality f.hom _ _).symm)

omit [IsSepClosed Ω] in
theorem range_3a {Ω' : Type} [Field Ω'] (e : Sp Ω' ⟶ Sp Ω) : ⋃ _ : Unit, Set.range e = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  simp only [Set.iUnion_const, Set.mem_range]
  exact ⟨IsLocalRing.closedPoint Ω', Subsingleton.elim _ _⟩

theorem stalk_isZero_iff_3a {Ω' : Type} [Field Ω'] [IsSepClosed Ω'] (e : Sp Ω' ⟶ Sp Ω) (H : Sh Λ (Sp Ω)) :
    IsZero ((stalk Λ e).obj H) ↔ IsZero H :=
  ⟨fun h => isZero_of_family_3a Λ (fun _ : Unit => e) (range_3a e) H (fun _ => h),
    fun h => (stalk Λ e).map_isZero h⟩

theorem gamma_isZero_iff_3a (H : Sh Λ (Sp Ω)) : IsZero ((Γ' Λ (Sp Ω)).obj H) ↔ IsZero H := by
  rw [← stalk_isZero_iff_3a Λ (𝟙 (Sp Ω)) H]
  exact Iso.isZero_iff ((gammaStalk_3a Λ Ω).app H)
end field
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

def sPt_3a (p : X) : Sp (SeparableClosure (X.residueField p)) ⟶ X :=
  specMapOfRingHom₂ (algebraMap (X.residueField p) (SeparableClosure (X.residueField p))) ≫ X.fromSpecResidueField p

theorem fac_sPt_3a {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : X) (z : Sp Ω ⟶ X)
    (hz : z (IsLocalRing.closedPoint Ω) = p) :
    ∃ e : Sp Ω ⟶ Sp (SeparableClosure (X.residueField p)), e ≫ sPt_3a p = z := by
  subst hz
  let d := X.descResidueField (Scheme.stalkClosedPointTo z)
  letI : Algebra (X.residueField (z (IsLocalRing.closedPoint Ω))) Ω := d.hom.toAlgebra
  let φ : SeparableClosure (X.residueField (z (IsLocalRing.closedPoint Ω))) →ₐ[X.residueField (z (IsLocalRing.closedPoint Ω))] Ω :=
    IsSepClosed.lift
  refine ⟨specMapOfRingHom₂ φ.toRingHom, ?_⟩
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X z
  conv_rhs => rw [← h]
  rw [sPt_3a, ← Category.assoc]
  congr 1
  rw [specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp]
  congr 1
  ext a
  exact φ.commutes a

theorem isZero_pb_iff_isZero_stalk {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Sp Ω ⟶ X) (G : Sh Λ X) :
    IsZero ((pb Λ s).obj G) ↔ IsZero ((stalk Λ s).obj G) := by
  rw [← stalk_isZero_iff_3a Λ (𝟙 (Sp Ω)) ((pb Λ s).obj G)]
  have e := (stalkPullbackIso₂ Λ s (𝟙 _)).app G
  rw [Category.id_comp] at e
  exact e.isZero_iff

theorem stalk_isZero_fac_3a {Ω Ω₀ : Type} [Field Ω] [IsSepClosed Ω] [Field Ω₀] [IsSepClosed Ω₀]
    (s : Sp Ω₀ ⟶ X) (e : Sp Ω ⟶ Sp Ω₀) (G : Sh Λ X) :
    IsZero ((stalk Λ (e ≫ s)).obj G) ↔ IsZero ((pb Λ s).obj G) := by
  rw [← stalk_isZero_iff_3a Λ e ((pb Λ s).obj G)]
  exact ((stalkPullbackIso₂ Λ s e).app G).isZero_iff.symm

theorem stalk_isZero_of_pt_3a {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (x : Sp Ω ⟶ X) (y : Sp Ω' ⟶ X) (h : x (IsLocalRing.closedPoint Ω) = y (IsLocalRing.closedPoint Ω'))
    (G : Sh Λ X) (hx : IsZero ((stalk Λ x).obj G)) : IsZero ((stalk Λ y).obj G) := by
  obtain ⟨e, he⟩ := fac_sPt_3a _ x rfl
  obtain ⟨e', he'⟩ := fac_sPt_3a _ y h.symm
  rw [← he] at hx
  rw [← he']
  exact (stalk_isZero_fac_3a _ e' G).2 ((stalk_isZero_fac_3a _ e G).1 hx)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject
noncomputable section
namespace EtaleCohomologyTheory
variable (Λ : Type) [CommRing Λ] {X : SmallScheme₂}

theorem isIso_of_stalks_3a {ι : Type*} {Ω : ι → Type} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Sp (Ω i) ⟶ X) (hs : ⋃ i, Set.range (s i) = Set.univ) {F G : Sh Λ X} (f : F ⟶ G)
    (h : ∀ i, IsIso ((stalk Λ (s i)).map f)) : IsIso f := by
  have hP := Scheme.isConservative_pointSmallEtale s hs
  have J := hP.jointlyReflectIsomorphisms (ModuleCat.{0} Λ)
  refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ J _ _ _ (fun Φ => ?_)
  obtain ⟨_, ⟨i⟩⟩ := Φ
  exact h i

instance instGammaAdditive_3a (X : SmallScheme₂) : (Γ' Λ X).Additive := by
  have := (cstAdj Λ X).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

section field
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

theorem gamma_reflects_3a {F G : Sh Λ (Sp Ω)} (f : F ⟶ G) (h : IsIso ((Γ' Λ (Sp Ω)).map f)) : IsIso f := by
  refine isIso_of_stalks_3a Λ (fun _ : Unit => 𝟙 (Sp Ω)) (range_3a _) f (fun _ => ?_)
  exact (NatIso.isIso_map_iff (gammaStalk_3a Λ Ω) f).1 h

theorem cst_unit_isIso_3a (M : ModuleCat.{0} Λ) : IsIso ((cstAdj Λ (Sp Ω)).unit.app M) := by
  have h : (cstAdj Λ (Sp Ω)).unit.app M ≫ (gammaStalk_3a Λ Ω).hom.app ((cst Λ (Sp Ω)).obj M) =
      (constantPresheafAdj (ModuleCat.{0} Λ) (topTerm (Sp Ω))).unit.app M ≫
      (Scheme.pointSmallEtale (𝟙 (Sp Ω))).toPresheafFiber (top (Sp Ω)) (𝟙 _) ((Functor.const _).obj M) ≫
      (Scheme.pointSmallEtale (𝟙 (Sp Ω))).presheafFiber.map
        (toSheafify (Sp Ω).smallEtaleTopology ((Functor.const _).obj M)) := by
    simp [cstAdj, constantSheafAdj, gammaStalk_3a, Adjunction.comp_unit_app, cst, constantSheaf]
    exact ((Scheme.pointSmallEtale _).toPresheafFiber_naturality _ _ _).symm
  have h1 : IsIso ((constantPresheafAdj (ModuleCat.{0} Λ) (topTerm (Sp Ω))).unit.app M) := by
    rw [constantPresheafAdj_unit_app]; infer_instance
  have h2 := toPresheafFiber_isIso_3a _ _ _ topInit_3a ((Functor.const (Sp Ω).Etaleᵒᵖ).obj M)
  have : IsIso ((cstAdj Λ (Sp Ω)).unit.app M ≫ (gammaStalk_3a Λ Ω).hom.app ((cst Λ (Sp Ω)).obj M)) := by
    rw [h]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ h2
      ((Scheme.pointSmallEtale (𝟙 (Sp Ω))).W_isInvertedBy_presheafFiber _ (GrothendieckTopology.W_toSheafify _ _)))
  exact IsIso.of_isIso_comp_right _ ((gammaStalk_3a Λ Ω).hom.app ((cst Λ (Sp Ω)).obj M))

theorem cst_counit_isIso_3a (F : Sh Λ (Sp Ω)) : IsIso ((cstAdj Λ (Sp Ω)).counit.app F) := by
  refine gamma_reflects_3a Λ (Ω := Ω) _ ?_
  have := cst_unit_isIso_3a Λ (Ω := Ω) ((Γ' Λ (Sp Ω)).obj F)
  have h := (cstAdj Λ (Sp Ω)).right_triangle_components F
  have : IsIso ((cstAdj Λ (Sp Ω)).unit.app ((Γ' Λ (Sp Ω)).obj F) ≫
      (Γ' Λ (Sp Ω)).map ((cstAdj Λ (Sp Ω)).counit.app F)) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left ((cstAdj Λ (Sp Ω)).unit.app ((Γ' Λ (Sp Ω)).obj F)) _

theorem cst_isEquivalence_3a : (cst Λ (Sp Ω)).IsEquivalence := by
  have : ∀ M, IsIso ((cstAdj Λ (Sp Ω)).unit.app M) := cst_unit_isIso_3a Λ
  have : ∀ F, IsIso ((cstAdj Λ (Sp Ω)).counit.app F) := cst_counit_isIso_3a Λ
  exact (cstAdj Λ (Sp Ω)).toEquivalence.isEquivalence_functor

instance instGammaEpi_3a : (Γ' Λ (Sp Ω)).PreservesEpimorphisms := by
  have : (stalk Λ (𝟙 (Sp Ω))).PreservesEpimorphisms := inferInstance
  exact Functor.PreservesEpimorphisms.of_iso (gammaStalk_3a Λ Ω).symm

theorem one_projective_3a : Projective (one Λ (Sp Ω)) :=
  (cstAdj Λ (Sp Ω)).map_projective _ (ModuleCat.projective_of_free (Module.Basis.singleton Unit Λ))

theorem one_gen_3a (F : Sh Λ (Sp Ω)) (h : ∀ g : one Λ (Sp Ω) ⟶ F, g = 0) : IsZero F := by
  rw [← gamma_isZero_iff_3a]
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b => ?_⟩
  have key : ∀ m : (Γ' Λ (Sp Ω)).obj F, m = 0 := by
    intro m
    have h0 := h (((cstAdj Λ (Sp Ω)).homEquiv _ _).symm (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ m)))
    have h1 := ((Equiv.symm_apply_eq _).1 h0)
    rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero] at h1
    have := congrArg (fun f => f.hom (1 : Λ)) h1
    erw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at this
    exact this
  rw [key a, key b]
end field
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem small_aux_3a {Ω : Type} [Field Ω] (p : X) (z : Sp Ω ⟶ X) (hz : z (IsLocalRing.closedPoint Ω) = p)
    (a : X.residueField p ⟶ CommRingCat.of Ω) (hza : Spec.map a ≫ X.fromSpecResidueField p = z)
    (ha : IsIntegralHom (Spec.map a)) :
    IsIntegralHom (Spec.map (X.descResidueField (Scheme.stalkClosedPointTo z))) := by
  subst hz
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X z
  have : Spec.map (X.descResidueField (Scheme.stalkClosedPointTo z)) = Spec.map a := by
    rw [← cancel_mono (X.fromSpecResidueField _), h, hza]
  rwa [this]

theorem exists_small_3a (p : X) : ∃ y : GPt X, y.pt = p ∧ y.Small := by
  let K := X.residueField p
  let a : X.residueField p ⟶ CommRingCat.of (AlgebraicClosure K) :=
    CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  have hp : (Spec.map a ≫ X.fromSpecResidueField p) (IsLocalRing.closedPoint (AlgebraicClosure K)) = p :=
    Scheme.fromSpecResidueField_apply (X := X) p _
  refine ⟨⟨AlgebraicClosure K, Spec.map a ≫ X.fromSpecResidueField p⟩, hp, ?_⟩
  refine small_aux_3a p _ hp a rfl ?_
  rw [IsIntegralHom.SpecMap_iff]
  exact fun x => Algebra.IsIntegral.isIntegral (R := K) x

theorem small_cover_3a : ⋃ i : {y : GPt X // y.Small}, Set.range i.1.x = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨y, hy, hs⟩ := exists_small_3a p
  exact Set.mem_iUnion.2 ⟨⟨y, hs⟩, IsLocalRing.closedPoint _, hy⟩

variable (Λ) in
theorem sh_isZero_of_small_3a (G : Sh Λ X) (h : ∀ x : GPt X, x.Small → IsZero ((pb Λ x.x).obj G)) :
    IsZero G :=
  isZero_of_family_3a Λ (fun i : {y : GPt X // y.Small} => i.1.x) small_cover_3a G
    (fun i => (isZero_pb_iff_isZero_stalk i.1.x G).1 (h i.1 i.2))

theorem isZero_of_small_3a (K : D Λ X) (h : ∀ x : GPt X, x.Small → IsZero ((derivedEtalePullback Λ x.x).obj K)) :
    IsZero K := by
  rw [isZero_iff_homology_3a]
  intro n
  exact sh_isZero_of_small_3a Λ _ fun y hy => (isZero_map_iff_3a (pb Λ y.x) K).1 (h y hy) n

theorem isLE_of_small_3a (K : D Λ X) (b : ℤ) (h : ∀ x : GPt X, x.Small → ((derivedEtalePullback Λ x.x).obj K).IsLE b) :
    K.IsLE b := by
  rw [DerivedCategory.isLE_iff]
  intro n hn
  exact sh_isZero_of_small_3a Λ _ fun y hy => (isLE_map_iff_3a (pb Λ y.x) K b).1 (h y hy) n hn

theorem isGE_of_small_3a (K : D Λ X) (b : ℤ) (h : ∀ x : GPt X, x.Small → ((derivedEtalePullback Λ x.x).obj K).IsGE b) :
    K.IsGE b := by
  rw [DerivedCategory.isGE_iff]
  intro n hn
  exact sh_isZero_of_small_3a Λ _ fun y hy => (isGE_map_iff_3a (pb Λ y.x) K b).1 (h y hy) n hn

theorem isZero_of_pt_eq_3a (K : D Λ X) (x y : GPt X) (h : x.pt = y.pt) (hx : IsZero ((derivedEtalePullback Λ x.x).obj K)) :
    IsZero ((derivedEtalePullback Λ y.x).obj K) := by
  rw [isZero_map_iff_3a] at hx ⊢
  intro n
  exact (isZero_pb_iff_isZero_stalk y.x _).2 (stalk_isZero_of_pt_3a x.x y.x h _ ((isZero_pb_iff_isZero_stalk x.x _).1 (hx n)))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem mono_of_small_3a {F G : Sh Λ X} (a : F ⟶ G) (h : ∀ x : GPt X, x.Small → Mono ((pb Λ x.x).map a)) :
    Mono a :=
  Preadditive.mono_of_isZero_kernel a (sh_isZero_of_small_3a Λ _ fun x hx => by
    have := h x hx
    exact (isZero_kernel_of_mono ((pb Λ x.x).map a)).of_iso (PreservesKernel.iso (pb Λ x.x) a))

theorem epi_of_small_3a {F G : Sh Λ X} (a : F ⟶ G) (h : ∀ x : GPt X, x.Small → Epi ((pb Λ x.x).map a)) :
    Epi a :=
  Preadditive.epi_of_isZero_cokernel a (sh_isZero_of_small_3a Λ _ fun x hx => by
    have := h x hx
    exact (isZero_cokernel_of_epi ((pb Λ x.x).map a)).of_iso (PreservesCokernel.iso (pb Λ x.x) a))

theorem exact_of_small_3a (S : ShortComplex (Sh Λ X)) (h : ∀ x : GPt X, x.Small → (S.map (pb Λ x.x)).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  exact sh_isZero_of_small_3a Λ _ fun x hx => ((ShortComplex.exact_iff_isZero_homology _).1 (h x hx)).of_iso (S.mapHomologyIso (pb Λ x.x)).symm

theorem sh_ext_small_3a {F G : Sh Λ X} (a b : F ⟶ G) (h : ∀ x : GPt X, x.Small → (pb Λ x.x).map a = (pb Λ x.x).map b) :
    a = b := by
  rw [← sub_eq_zero]
  have hc : ∀ x : GPt X, x.Small → (pb Λ x.x).map (a - b) = 0 := fun x hx => by
    rw [Functor.map_sub, h x hx, sub_self]
  have : Epi (kernel.ι (a - b)) := epi_of_small_3a _ fun x hx => by
    have h1 : (pb Λ x.x).map (kernel.ι (a - b)) =
        (PreservesKernel.iso (pb Λ x.x) (a - b)).hom ≫ kernel.ι ((pb Λ x.x).map (a - b)) := by
      rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
    have key : ∀ {P Q : Sh Λ (Sp x.Ω)} (g : P ⟶ Q), g = 0 → IsIso (kernel.ι g) := by
      rintro _ _ g rfl; infer_instance
    have := key _ (hc x hx)
    rw [h1]; infer_instance
  rw [← cancel_epi (kernel.ι (a - b)), kernel.condition, comp_zero]

theorem cart_comp_isCartesianOfDegree_iff_isIso {W : SmallScheme₂} (x : W ⟶ X) {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y}
    (φ : DerivedArrowOver f n K L) : ((DerivedArrowOver.cartesianArrow x K).comp φ (x ≫ f) n).IsCartesianOfDegree ↔ IsIso ((derivedEtalePullback Λ x).map φ.hom) := by
  simp only [DerivedArrowOver.IsCartesianOfDegree, DerivedArrowOver.comp, DerivedArrowOver.mk, DerivedArrowOver.hom, DerivedArrowOver.cartesianArrow]
  rw [ShiftedHom.comp_mk₀_id, ShiftedHom.mk₀_comp]
  change IsIso (_ ≫ ((derivedEtalePullback Λ x).map φ.hom ≫ ((derivedEtalePullback Λ x).commShiftIso n).hom.app K)) ↔ _
  rw [isIso_comp_left_iff, isIso_comp_right_iff]; rfl


theorem isCartesianOfDegree_of_small_3a {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L)
    (h : ∀ x : GPt X, x.Small → ((DerivedArrowOver.cartesianArrow x.x K).comp φ (x.x ≫ f) n).IsCartesianOfDegree) : φ.IsCartesianOfDegree := by
  let G : (i : {y : GPt X // y.Small}) → D Λ X ⥤ D Λ (Sp i.1.Ω) := fun i => derivedEtalePullback Λ i.1.x
  have hZ : ∀ Z : D Λ X, (∀ i, IsZero ((G i).obj Z)) → IsZero Z :=
    fun Z hZ => isZero_of_small_3a Z fun y hy => hZ ⟨y, hy⟩
  exact isIso_of_family_3a G hZ (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) (fun i => (cart_comp_isCartesianOfDegree_iff_isIso i.1.x φ).1 (h i.1 i.2))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

variable {k : Type} [Field k] [IsAlgClosed k]

theorem closed_conservative_3a (f : X ⟶ Sp k) [LocallyOfFiniteType f] :
    (ObjectProperty.ofObj (fun i : {x : Sp k ⟶ X // x ≫ f = 𝟙 _} =>
      Scheme.pointSmallEtale i.1)).IsConservativeFamilyOfPoints := by
  refine .mk' (fun V R hR => ?_)
  obtain ⟨α, T, g, rfl⟩ := R.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  by_contra hne
  have hZo : IsOpen (⋃ a, Set.range (g a).left) :=
    isOpen_iUnion fun a => (g a).left.isOpenMap.isOpen_range
  have hZ : (⋃ a, Set.range (g a).left)ᶜ.Nonempty := Set.nonempty_compl.2 hne
  have : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace (eh V ≫ f)
  obtain ⟨v, hvZ, hvc⟩ := nonempty_inter_closedPoints hZ hZo.isClosed_compl.isLocallyClosed
  let t := pointOfClosedPoint (eh V ≫ f) v hvc
  have ht : t ≫ (eh V ≫ f) = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  let x : Sp k ⟶ X := t ≫ eh V
  have hx : x ≫ f = 𝟙 _ := by simpa [x] using ht
  obtain ⟨W, g', ⟨Z', p, _, ⟨a⟩, rfl⟩, y, hy⟩ := hR ⟨_, ⟨⟨x, hx⟩⟩⟩ (Over.homMk t rfl)
  apply hvZ
  refine Set.mem_iUnion.2 ⟨a, p.left (y.left (IsLocalRing.closedPoint k)), ?_⟩
  have h1 := congrArg (fun z => z.left (IsLocalRing.closedPoint k)) hy
  have h2 : t (IsLocalRing.closedPoint k) = v := pointOfClosedPoint_apply _ _ _ _
  exact h1.trans h2

variable (Λ) in
theorem sh_isZero_of_closed_3a (f : X ⟶ Sp k) [LocallyOfFiniteType f] (G : Sh Λ X)
    (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → IsZero ((pb Λ x).obj G)) : IsZero G := by
  have J := (closed_conservative_3a f).jointlyReflectIsomorphisms (ModuleCat.{0} Λ)
  have : IsIso (0 : G ⟶ 0) := by
    refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ J _ _ _ (fun Φ => ?_)
    obtain ⟨_, ⟨i⟩⟩ := Φ
    have h1 : IsZero ((stalk Λ i.1).obj G) := (isZero_pb_iff_isZero_stalk i.1 G).1 (h i.1 i.2)
    have h2 : IsZero ((stalk Λ i.1).obj 0) := (stalk Λ i.1).map_isZero (isZero_zero _)
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
  exact (isZero_zero _).of_iso (asIso (0 : G ⟶ 0))

theorem isZero_of_closed_3a (f : X ⟶ Sp k) [LocallyOfFiniteType f] (K : D Λ X)
    (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → IsZero ((derivedEtalePullback Λ x).obj K)) : IsZero K := by
  rw [isZero_iff_homology_3a]
  intro n
  exact sh_isZero_of_closed_3a Λ f _ fun x hx => (isZero_map_iff_3a (pb Λ x) K).1 (h x hx) n

theorem epi_of_closed_3a (f : X ⟶ Sp k) [LocallyOfFiniteType f] {F G : Sh Λ X} (a : F ⟶ G)
    (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → Epi ((pb Λ x).map a)) : Epi a :=
  Preadditive.epi_of_isZero_cokernel a (sh_isZero_of_closed_3a Λ f _ fun x hx => by
    have := h x hx
    exact (isZero_cokernel_of_epi ((pb Λ x).map a)).of_iso (PreservesCokernel.iso (pb Λ x) a))

theorem sh_ext_closed_3a (f : X ⟶ Sp k) [LocallyOfFiniteType f] {F G : Sh Λ X} (a b : F ⟶ G)
    (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → (pb Λ x).map a = (pb Λ x).map b) : a = b := by
  rw [← sub_eq_zero]
  have hc : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → (pb Λ x).map (a - b) = 0 := fun x hx => by
    rw [Functor.map_sub, h x hx, sub_self]
  have : Epi (kernel.ι (a - b)) := epi_of_closed_3a f _ fun x hx => by
    have h1 : (pb Λ x).map (kernel.ι (a - b)) =
        (PreservesKernel.iso (pb Λ x) (a - b)).hom ≫ kernel.ι ((pb Λ x).map (a - b)) := by
      rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
    have key : ∀ {P Q : Sh Λ (Sp k)} (g : P ⟶ Q), g = 0 → IsIso (kernel.ι g) := by
      rintro _ _ g rfl; infer_instance
    have := key _ (hc x hx)
    rw [h1]; infer_instance
  rw [← cancel_epi (kernel.ι (a - b)), kernel.condition, comp_zero]

theorem isCartesianOfDegree_of_closed_3a (s : X ⟶ Sp k) [LocallyOfFiniteType s]
    {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L)
    (h : ∀ x : Sp k ⟶ X, x ≫ s = 𝟙 _ → ((DerivedArrowOver.cartesianArrow x K).comp φ (x ≫ f) n).IsCartesianOfDegree) : φ.IsCartesianOfDegree := by
  let G : (i : {x : Sp k ⟶ X // x ≫ s = 𝟙 _}) → D Λ X ⥤ D Λ (Sp k) := fun i => derivedEtalePullback Λ i.1
  have hZ : ∀ Z : D Λ X, (∀ i, IsZero ((G i).obj Z)) → IsZero Z :=
    fun Z hZ => isZero_of_closed_3a s Z fun x hx => hZ ⟨x, hx⟩
  exact isIso_of_family_3a G hZ (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) (fun i => (cart_comp_isCartesianOfDegree_iff_isIso i.1 φ).1 (h i.1 i.2))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem sub_iff_3a (K : D Λ X) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) ↔
    ∀ g : (DerivedCategory.singleFunctor (Sh Λ X) 0).obj (one Λ X) ⟶ K⟦n⟧, g = 0 := by
  constructor
  · intro hs g
    have h1 : ((derivedPullbackIdIso Λ X).hom.app (done Λ X) ≫ g : (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X) ⟶ K⟦n⟧) = 0 :=
      Subsingleton.elim (α := EtaleHypercohomology K n) _ 0
    rwa [Preadditive.IsIso.comp_left_eq_zero] at h1
  · intro h
    have h0 : ∀ a : EtaleHypercohomology K n, a = 0 := fun a => by
      let a' : (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X) ⟶ K⟦n⟧ := a
      have h1 : ((derivedPullbackIdIso Λ X).inv.app (done Λ X) ≫ a' : (𝟭 (D Λ X)).obj (done Λ X) ⟶ K⟦n⟧) = 0 := h _
      rw [Preadditive.IsIso.comp_left_eq_zero] at h1
      exact h1
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

section field
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

theorem isLE_iff_subsingleton_HH (K : D Λ (Sp Ω)) (b : ℤ) : K.IsLE b ↔ ∀ n, b < n → Subsingleton (EtaleHypercohomology K n) := by
  have := one_projective_3a Λ (Ω := Ω)
  rw [isLE_iff_3a (one Λ (Sp Ω)) (one_gen_3a Λ (Ω := Ω)) K b]
  simp only [sub_iff_3a]

theorem isGE_iff_subsingleton_HH (K : D Λ (Sp Ω)) (b : ℤ) : K.IsGE b ↔ ∀ n, n < b → Subsingleton (EtaleHypercohomology K n) := by
  have := one_projective_3a Λ (Ω := Ω)
  rw [isGE_iff_3a (one Λ (Sp Ω)) (one_gen_3a Λ (Ω := Ω)) K b]
  simp only [sub_iff_3a]

theorem isZero_iff_subsingleton_HH (K : D Λ (Sp Ω)) : IsZero K ↔ ∀ n, Subsingleton (EtaleHypercohomology K n) := by
  constructor
  · intro hK n
    rw [sub_iff_3a]
    exact fun g => ((shiftFunctor _ n).map_isZero hK).eq_of_tgt _ _
  · intro h
    have : K.IsLE 0 := (isLE_iff_subsingleton_HH K 0).2 fun n _ => h n
    have : K.IsGE 1 := (isGE_iff_subsingleton_HH K 1).2 fun n _ => h n
    exact DerivedCategory.TStructure.t.isZero K 0 1
end field
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
section deq
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

def dIsoOfIso_3a {F F' : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] (e : F ≅ F') :
    F.mapDerivedCategory ≅ F'.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex _ ⋙ DerivedCategory.Q) (F'.mapHomologicalComplex _ ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _) _)

def dEq_3a (e : A ≌ B) [e.functor.Additive] [e.inverse.Additive] : DerivedCategory A ≌ DerivedCategory B :=
  CategoryTheory.Equivalence.mk e.functor.mapDerivedCategory e.inverse.mapDerivedCategory
    ((dId A).symm ≪≫ dIsoOfIso_3a e.unitIso ≪≫ (dComp e.functor e.inverse).symm)
    (dComp e.inverse e.functor ≪≫ dIsoOfIso_3a e.counitIso ≪≫ dId B)
end deq

variable {Λ : Type} [CommRing Λ]
section field
variable {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

theorem pullback_isEquivalence_geometric_points (f : Sp Ω' ⟶ Sp Ω) : (pb Λ f).IsEquivalence := by
  have := cst_isEquivalence_3a Λ (Ω := Ω)
  have := cst_isEquivalence_3a Λ (Ω := Ω')
  exact Functor.isEquivalence_of_iso (Functor.isoWhiskerLeft _ (constantSheafPullbackIso Λ f).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (cst Λ (Sp Ω)).asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _ : (cst Λ (Sp Ω)).inv ⋙ cst Λ (Sp Ω') ≅ pb Λ f)

def derivedPullbackFullyFaithful (f : Sp Ω' ⟶ Sp Ω) : (derivedEtalePullback Λ f).FullyFaithful := by
  have := pullback_isEquivalence_geometric_points (Λ := Λ) f
  let e := (pb Λ f).asEquivalence
  have : e.functor.Additive := inferInstanceAs (pb Λ f).Additive
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  exact (dEq_3a e).fullyFaithfulFunctor
end field

theorem act_eq_3a {X Y : SmallScheme₂} {f : X ⟶ Y} {n j k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) (c : EtaleHypercohomology L j)
    (h : n + j = k) :
    ((φ.act c k h).hom : (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X) ⟶ K⟦k⟧) =
      ((derivedPullbackIdIso Λ X).hom.app (done Λ X) ≫ (uIso Λ f).inv ≫
        (derivedPullbackCompIso Λ f (𝟙 Y) f (Category.comp_id f)).inv.app (done Λ Y)) ≫
      (((derivedEtalePullback Λ f).map c.hom ≫ ((derivedEtalePullback Λ f).commShiftIso j).hom.app L) ≫ φ.hom⟦j⟧') ≫
        (shiftFunctorAdd' (D Λ X) n j k h).inv.app K := by
  simp only [DerivedArrowOver.act, DerivedArrowOver.ofD, DerivedArrowOver.comp, DerivedArrowOver.mk, DerivedArrowOver.hom]
  simp only [ShiftedHom.mk₀_comp]
  simp only [ShiftedHom.comp, ShiftedHom.map, Category.assoc]

theorem bij_post_iso_3a {C : Type*} [Category* C] {P A B : C} (g : A ⟶ B) [IsIso g] :
    Function.Bijective fun y : P ⟶ A => y ≫ g :=
  ⟨fun a b hab => by simpa using congrArg (fun t => t ≫ inv g) hab, fun a => ⟨a ≫ inv g, by simp⟩⟩

section field
variable {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

theorem act_bij_iff_3a {f : Sp Ω' ⟶ Sp Ω} {n j k : ℤ} {K : D Λ (Sp Ω')} {L : D Λ (Sp Ω)} (φ : DerivedArrowOver f n K L)
    (h : n + j = k) :
    Function.Bijective (fun c : EtaleHypercohomology L j => φ.act c k h) ↔
      Function.Bijective fun y : (derivedEtalePullback Λ f).obj ((derivedEtalePullback Λ (𝟙 (Sp Ω))).obj (done Λ (Sp Ω))) ⟶ ((derivedEtalePullback Λ f).obj L)⟦j⟧ =>
        y ≫ φ.hom⟦j⟧' := by
  let ι := (derivedPullbackIdIso Λ (Sp Ω')).hom.app (done Λ (Sp Ω')) ≫ (uIso Λ f).inv ≫
    (derivedPullbackCompIso Λ f (𝟙 (Sp Ω)) f (Category.comp_id f)).inv.app (done Λ (Sp Ω))
  let α := (shiftFunctorAdd' (D Λ (Sp Ω')) n j k h).inv.app K
  let G : EtaleHypercohomology L j → ((derivedEtalePullback Λ f).obj ((derivedEtalePullback Λ (𝟙 (Sp Ω))).obj (done Λ (Sp Ω))) ⟶ ((derivedEtalePullback Λ f).obj L)⟦j⟧) :=
    fun c => (derivedEtalePullback Λ f).map c.hom ≫ ((derivedEtalePullback Λ f).commShiftIso j).hom.app L
  have hG : Function.Bijective G :=
    (bij_post_iso_3a _).comp ((derivedPullbackFullyFaithful f).map_bijective _ _)
  let O : ((derivedEtalePullback Λ f).obj ((derivedEtalePullback Λ (𝟙 (Sp Ω))).obj (done Λ (Sp Ω))) ⟶ (K⟦n⟧)⟦j⟧) → EtaleHypercohomology K k :=
    fun z => DerivedArrowOver.mk (ι ≫ z ≫ α)
  have : IsIso ι := by dsimp [ι]; infer_instance
  have hO : Function.Bijective O := by
    refine ⟨fun a b hab => ?_, fun w => ⟨inv ι ≫ DerivedArrowOver.hom w ≫ inv α, ?_⟩⟩
    · have h1 : ι ≫ a ≫ α = ι ≫ b ≫ α := hab
      rw [cancel_epi, cancel_mono] at h1
      exact h1
    · let w' : (derivedEtalePullback Λ (𝟙 (Sp Ω'))).obj (done Λ (Sp Ω')) ⟶ K⟦k⟧ := w
      change ι ≫ (inv ι ≫ w' ≫ inv α) ≫ α = w'
      simp only [IsIso.hom_inv_id_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have e : (fun c : EtaleHypercohomology L j => φ.act c k h) = O ∘ (fun y => y ≫ φ.hom⟦j⟧') ∘ G := by
    funext c
    exact act_eq_3a φ c h
  rw [e, Function.Bijective.of_comp_iff' hO, Function.Bijective.of_comp_iff _ hG]

theorem isCartesianOfDegree_iff_acyc_3a {f : Sp Ω' ⟶ Sp Ω} {n : ℤ} {K : D Λ (Sp Ω')} {L : D Λ (Sp Ω)} (φ : DerivedArrowOver f n K L) :
    φ.IsCartesianOfDegree ↔ φ.Acyc := by
  let E := (derivedEtalePullback Λ f).obj ((derivedEtalePullback Λ (𝟙 (Sp Ω))).obj (done Λ (Sp Ω)))
  constructor
  · intro hc j k h
    rw [act_bij_iff_3a φ h]
    have : IsIso φ.hom := hc
    exact bij_post_iso_3a _
  · intro ha
    have hE : ∀ Z : D Λ (Sp Ω'), (∀ (j : ℤ) (z : E ⟶ Z⟦j⟧), z = 0) → IsZero Z := by
      intro Z hZ
      refine (isZero_iff_subsingleton_HH Z).2 fun m => (sub_iff_3a Z m).2 fun g => ?_
      let ι' : done Λ (Sp Ω') ≅ E := (uIso Λ f).symm ≪≫
        ((derivedPullbackCompIso Λ f (𝟙 (Sp Ω)) f (Category.comp_id f)).app (done Λ (Sp Ω))).symm
      have h1 : ι'.inv ≫ g = 0 := hZ m (ι'.inv ≫ g)
      have h2 : g = ι'.hom ≫ ι'.inv ≫ g := by simp
      rw [h2, h1, comp_zero]
    exact isIso_of_post_3a E hE φ.hom fun j => (act_bij_iff_3a φ (rfl : n + j = n + j)).1 (ha j (n + j) rfl)
end field
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem exists_small (x : X) : ∃ y : GPt X, y.pt = x ∧ y.Small :=
  exists_small_3a x
theorem isZero_of_small (K : D Λ X) (h : ∀ x : GPt X, x.Small → IsZero ((derivedEtalePullback Λ x.x).obj K)) : IsZero K :=
  isZero_of_small_3a K h
theorem isZero_of_pt_eq (K : D Λ X) (x y : GPt X) (h : x.pt = y.pt) (hx : IsZero ((derivedEtalePullback Λ x.x).obj K)) :
    IsZero ((derivedEtalePullback Λ y.x).obj K) :=
  isZero_of_pt_eq_3a K x y h hx
theorem isZero_of_closed {k : Type} [Field k] [IsAlgClosed k] (f : X ⟶ Sp k) [LocallyOfFiniteType f] (K : D Λ X)
    (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → IsZero ((derivedEtalePullback Λ x).obj K)) : IsZero K :=
  isZero_of_closed_3a f K h
theorem sh_ext_small {F G : Sh Λ X} (a b : F ⟶ G) (h : ∀ x : GPt X, x.Small → (pb Λ x.x).map a = (pb Λ x.x).map b) :
    a = b :=
  sh_ext_small_3a a b h
theorem sh_ext_closed {k : Type} [Field k] [IsAlgClosed k] (f : X ⟶ Sp k) [LocallyOfFiniteType f] {F G : Sh Λ X}
    (a b : F ⟶ G) (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → (pb Λ x).map a = (pb Λ x).map b) : a = b :=
  sh_ext_closed_3a f a b h
theorem mono_of_small {F G : Sh Λ X} (a : F ⟶ G) (h : ∀ x : GPt X, x.Small → Mono ((pb Λ x.x).map a)) : Mono a :=
  mono_of_small_3a a h
theorem epi_of_small {F G : Sh Λ X} (a : F ⟶ G) (h : ∀ x : GPt X, x.Small → Epi ((pb Λ x.x).map a)) : Epi a :=
  epi_of_small_3a a h
theorem exact_of_small (S : ShortComplex (Sh Λ X)) (h : ∀ x : GPt X, x.Small → (S.map (pb Λ x.x)).Exact) :
    S.Exact :=
  exact_of_small_3a S h
theorem DerivedArrowOver.isCartesianOfDegree_of_small {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L)
    (h : ∀ x : GPt X, x.Small → ((DerivedArrowOver.cartesianArrow x.x K).comp φ (x.x ≫ f) n).IsCartesianOfDegree) : φ.IsCartesianOfDegree :=
  isCartesianOfDegree_of_small_3a φ h
theorem DerivedArrowOver.isCartesianOfDegree_of_closed {k : Type} [Field k] [IsAlgClosed k] (s : X ⟶ Sp k) [LocallyOfFiniteType s]
    {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L)
    (h : ∀ x : Sp k ⟶ X, x ≫ s = 𝟙 _ → ((DerivedArrowOver.cartesianArrow x K).comp φ (x ≫ f) n).IsCartesianOfDegree) : φ.IsCartesianOfDegree :=
  isCartesianOfDegree_of_closed_3a s φ h
section field
variable {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
theorem cst_isEquivalence : (cst Λ (Sp Ω)).IsEquivalence :=
  cst_isEquivalence_3a Λ
theorem DerivedArrowOver.isCartesianOfDegree_iff_acyc {f : Sp Ω' ⟶ Sp Ω} {n : ℤ} {K : D Λ (Sp Ω')} {L : D Λ (Sp Ω)} (φ : DerivedArrowOver f n K L) :
    φ.IsCartesianOfDegree ↔ φ.Acyc :=
  isCartesianOfDegree_iff_acyc_3a φ
theorem isZero_iff_hypercohomology (K : D Λ (Sp Ω)) : IsZero K ↔ ∀ n, Subsingleton (EtaleHypercohomology K n) :=
  isZero_iff_subsingleton_HH K
theorem isLE_iff_hypercohomology (K : D Λ (Sp Ω)) (b : ℤ) : K.IsLE b ↔ ∀ n, b < n → Subsingleton (EtaleHypercohomology K n) :=
  isLE_iff_subsingleton_HH K b
theorem isGE_iff_hypercohomology (K : D Λ (Sp Ω)) (b : ℤ) : K.IsGE b ↔ ∀ n, n < b → Subsingleton (EtaleHypercohomology K n) :=
  isGE_iff_subsingleton_HH K b
end field
theorem isLE_of_small (K : D Λ X) (b : ℤ) (h : ∀ x : GPt X, x.Small → ((derivedEtalePullback Λ x.x).obj K).IsLE b) : K.IsLE b :=
  isLE_of_small_3a K b h
theorem isGE_of_small (K : D Λ X) (b : ℤ) (h : ∀ x : GPt X, x.Small → ((derivedEtalePullback Λ x.x).obj K).IsGE b) : K.IsGE b :=
  isGE_of_small_3a K b h
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem eq_zero_of_pullback_map_eq_zero_sepClosed {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (ι : Sp Ω' ⟶ Sp Ω) {G H : Sh Λ (Sp Ω)} (a : G ⟶ H) (h : (pb Λ ι).map a = 0) : a = 0 := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω')
  let c := cst Λ (Sp Ω)
  let eG := c.objObjPreimageIso G
  let eH := c.objObjPreimageIso H
  let p := c.preimage (eG.hom ≫ a ≫ eH.inv)
  have hp : c.map p = eG.hom ≫ a ≫ eH.inv := c.map_preimage _
  have ha : a = eG.inv ≫ c.map p ≫ eH.hom := by simp [hp]
  have h1 : (pb Λ ι).map (c.map p) = 0 := by
    rw [hp, Functor.map_comp, Functor.map_comp, h]; simp
  have h2 := (constantSheafPullbackIso Λ ι).hom.naturality p
  simp only [Functor.comp_map] at h2
  have h3 : (cst Λ (Sp Ω')).map p = 0 := by
    have : (constantSheafPullbackIso Λ ι).hom.app _ ≫ (cst Λ (Sp Ω')).map p = 0 := by
      rw [← h2]; erw [h1]; simp
    simpa using (cancel_epi ((constantSheafPullbackIso Λ ι).hom.app _)).1 (this.trans (comp_zero).symm)
  have h4 : p = 0 := (cst Λ (Sp Ω')).map_injective (by rw [h3, Functor.map_zero])
  rw [ha, h4]; simp

theorem exists_geometricPoint_lift_of_surjective (f : X ⟶ Y) [Surjective f] (x : GPt Y) :
    ∃ (x' : GPt X) (ι : Sp x'.Ω ⟶ Sp x.Ω), x'.x ≫ f = ι ≫ x.x := by
  obtain ⟨p, -⟩ := (pullback.fst x.x f).surjective (IsLocalRing.closedPoint x.Ω)
  let P := pullback x.x f
  let K := P.residueField p
  let ι' : Sp (AlgebraicClosure K) ⟶ P :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ P.fromSpecResidueField p
  exact ⟨⟨AlgebraicClosure K, ι' ≫ pullback.snd _ _⟩, ι' ≫ pullback.fst _ _, by
    simp only [Category.assoc, pullback.condition]⟩

theorem mono_unit (f : X ⟶ Y) [Surjective f] (F : Sh Λ Y) : Mono ((etalePullbackPushAdj Λ f).unit.app F) := by
  refine Preadditive.mono_of_cancel_zero _ (fun {G} b hb => ?_)
  have h0 : (pb Λ f).map b = 0 := by
    have := (etalePullbackPushAdj Λ f).left_triangle_components F
    calc (pb Λ f).map b = (pb Λ f).map b ≫ ((pb Λ f).map ((etalePullbackPushAdj Λ f).unit.app F) ≫
          (etalePullbackPushAdj Λ f).counit.app ((pb Λ f).obj F)) := by rw [this]; exact (Category.comp_id _).symm
      _ = 0 := by rw [← Category.assoc, ← Functor.map_comp, hb]; simp
  refine sh_ext_small b 0 (fun x _ => ?_)
  obtain ⟨x', ι, hx⟩ := exists_geometricPoint_lift_of_surjective f x
  rw [Functor.map_zero]
  refine eq_zero_of_pullback_map_eq_zero_sepClosed (Λ := Λ) ι _ ?_
  have e1 := (pbComp Λ ι x.x (ι ≫ x.x) rfl).hom.naturality b
  have e2 := (pbComp Λ x'.x f (ι ≫ x.x) hx).hom.naturality b
  simp only [Functor.comp_map, h0, Functor.map_zero, zero_comp] at e1 e2
  have e3 : (pb Λ (ι ≫ x.x)).map b = 0 :=
    (((pbComp Λ x'.x f (ι ≫ x.x) hx).app G).cancel_iso_hom_left _ _).1 (e2.symm.trans comp_zero.symm)
  rw [e3, comp_zero] at e1
  exact (((pbComp Λ ι x.x (ι ≫ x.x) rfl).app _).cancel_iso_hom_right _ _).1 (e1.trans zero_comp.symm)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
variable (X) in
def lcMap {M N : ModuleCat.{0} Λ} (a : M ⟶ N) : lcSheaf X M ⟶ lcSheaf X N :=
  ⟨{ app := fun _ => ModuleCat.ofHom (LocallyConstant.mapₗ Λ a.hom), naturality := fun _ _ _ => rfl }⟩
variable (X) in
def lcConst (M : ModuleCat.{0} Λ) : M ⟶ (Γ' Λ X).obj (lcSheaf X M) := ModuleCat.ofHom (LocallyConstant.constₗ Λ)
variable (X) in
def lcκ (M : ModuleCat.{0} Λ) : (cst Λ X).obj M ⟶ lcSheaf X M := ((cstAdj Λ X).homEquiv _ _).symm (lcConst X M)
lemma lcκ_unit (M : ModuleCat.{0} Λ) : (cstAdj Λ X).unit.app M ≫ (Γ' Λ X).map (lcκ X M) = lcConst X M := by
  exact ((cstAdj Λ X).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
lemma lcκ_nat {M N : ModuleCat.{0} Λ} (a : M ⟶ N) : (cst Λ X).map a ≫ lcκ X N = lcκ X M ≫ lcMap X a := by
  apply ((cstAdj Λ X).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, lcκ, lcκ,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl
variable (X) in
def lcC (M : ModuleCat.{0} Λ) : (Functor.const _).obj M ⟶ lcPre X M where
  app _ := ModuleCat.ofHom (LocallyConstant.constₗ Λ)
  naturality _ _ _ := rfl
set_option backward.isDefEq.respectTransparency false in
lemma lcκ_fac (M : ModuleCat.{0} Λ) :
    toSheafify X.smallEtaleTopology ((Functor.const _).obj M) ≫ (lcκ X M).hom = lcC X M := by
  have h := ((sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{0} Λ)).homEquiv _ (lcSheaf X M)).apply_symm_apply
    (((constantPresheafAdj (ModuleCat.{0} Λ) (topTerm X)).homEquiv _ _).symm (lcConst X M))
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at h
  have e1 : lcκ X M = ((sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{0} Λ)).homEquiv _ (lcSheaf X M)).symm
      (((constantPresheafAdj (ModuleCat.{0} Λ) (topTerm X)).homEquiv _ _).symm (lcConst X M)) := by
    rw [lcκ, cstAdj, constantSheafAdj, Adjunction.comp_homEquiv]; rfl
  have e2 : ((constantPresheafAdj (ModuleCat.{0} Λ) (topTerm X)).homEquiv M (lcPre X M)).symm (lcConst X M) = lcC X M := rfl
  rw [e1]
  exact h.trans e2
lemma mem_smallEtaleTopology_of_isEmpty {U : X.Etale} (hU : IsEmpty U.left) (S : Sieve U) : S ∈ X.smallEtaleTopology U := by
  refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows (fun _ : PEmpty.{1} => U) (fun i => i.elim))
    ?_ ?_
  · intro V f hf
    obtain ⟨_, _, _, ⟨i⟩, _⟩ := hf
    exact i.elim
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext y; exact (hU.false y).elim
set_option backward.isDefEq.respectTransparency false in
lemma isLocallyInjective_lcC (M : ModuleCat.{0} Λ) : Presheaf.IsLocallyInjective X.smallEtaleTopology (lcC X M) where
  equalizerSieve_mem {U} x y h := by
    by_cases hU : Nonempty U.unop.left
    · obtain ⟨p⟩ := hU
      have : x = y := congrArg (fun s => presheafSectionToLocallyConstant (V := U.unop) s p) h
      subst this
      convert X.smallEtaleTopology.top_mem U.unop
      ext V f
      simp
    · exact mem_smallEtaleTopology_of_isEmpty (not_nonempty_iff.1 hU) _
set_option backward.isDefEq.respectTransparency false in
lemma isLocallySurjective_lcC (M : ModuleCat.{0} Λ) : Presheaf.IsLocallySurjective X.smallEtaleTopology (lcC X M) where
  imageSieve_mem {U} s := by
    let s' : LocallyConstant U.left M := s
    let O : U.left → U.left.Opens := fun y => ⟨s' ⁻¹' {s' y}, s'.isLocallyConstant _⟩
    let V : U.left → X.Etale := fun y => Scheme.Etale.mk ((O y).ι ≫ eh U)
    let g : ∀ y, V y ⟶ U := fun y => etaleHomMk (O y).ι rfl
    refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows V g) ?_ ?_
    · have hy : ∀ y, Presheaf.imageSieve (lcC X M) s (g y) := by
        intro y
        refine ⟨s' y, ?_⟩
        show (LocallyConstant.const _ (s' y) : LocallyConstant (V y).left M) = LocallyConstant.comap (g y).left.base.hom s'
        ext w
        have hw : (O y).ι w ∈ (O y : Set U.left) := by rw [← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
        exact hw.symm
      rintro W _ ⟨Z, h, _, ⟨y⟩, rfl⟩
      exact (Presheaf.imageSieve (lcC X M) s).downward_closed (hy y) h
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hy : y ∈ (O y : Set U.left) := rfl
      rw [← Scheme.Opens.range_ι] at hy
      exact ⟨y, hy⟩
instance lcκ_iso (M : ModuleCat.{0} Λ) : IsIso (lcκ X M) := by
  rw [← GrothendieckTopology.W_sheafToPresheaf_map_iff_isIso]
  have h1 := X.smallEtaleTopology.W_toSheafify ((Functor.const X.Etaleᵒᵖ).obj M)
  have h2 : X.smallEtaleTopology.W (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M) ≫
      (lcκ X M).hom) := by
    rw [lcκ_fac]; exact (X.smallEtaleTopology.W_iff_isLocallyBijective _).2 ⟨isLocallyInjective_lcC M, isLocallySurjective_lcC M⟩
  exact X.smallEtaleTopology.W.of_precomp _ _ h1 h2
variable (X) in
def lcIso (M : ModuleCat.{0} Λ) : (cst Λ X).obj M ≅ lcSheaf X M := asIso (lcκ X M)
end EtaleCohomologyTheory
end
end
