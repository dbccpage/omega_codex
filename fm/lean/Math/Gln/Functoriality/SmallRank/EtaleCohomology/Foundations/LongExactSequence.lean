import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits Opposite Pretriangulated Pretriangulated.Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace TriAb
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
abbrev m₃ (T : Triangle C) : ShiftedHom T.obj₃ T.obj₁ (1 : ℤ) := T.mor₃
variable (T : Triangle C) (hT : T ∈ distTriang C)
include hT

theorem shiftedHom_coyoneda_exact_two {P : C} (n : ℤ) (x : ShiftedHom P T.obj₂ n)
    (h : x.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₂) (zero_add n) = 0) :
    ∃ y : ShiftedHom P T.obj₁ n, y.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₁) (zero_add n) = x := by
  rw [ShiftedHom.comp_mk₀] at h
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom P T.obj₁ n, y ≫ T.mor₁⟦n⟧' = x := (ShortComplex.ab_exact_iff _).1
    ((preadditiveCoyoneda.obj (op P)).homologySequence_exact₂ T hT n) x h
  exact ⟨y, by rw [ShiftedHom.comp_mk₀]; exact hy⟩

theorem shiftedHom_coyoneda_exact_three {P : C} (n k : ℤ) (hk : 1 + n = k) (x : ShiftedHom P T.obj₃ n)
    (h : x.comp (m₃ T) hk = 0) :
    ∃ y : ShiftedHom P T.obj₂ n, y.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₂) (zero_add n) = x := by
  have h' := (preadditiveCoyoneda_homologySequenceδ_apply T n k (by omega) x).trans h
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom P T.obj₂ n, y ≫ T.mor₂⟦n⟧' = x := (ShortComplex.ab_exact_iff _).1
    ((preadditiveCoyoneda.obj (op P)).homologySequence_exact₃ T hT n k (by omega)) x h'
  exact ⟨y, by rw [ShiftedHom.comp_mk₀]; exact hy⟩

theorem shiftedHom_coyoneda_exact_one {P : C} (n k : ℤ) (hk : 1 + n = k) (x : ShiftedHom P T.obj₁ k)
    (h : x.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₁) (zero_add k) = 0) :
    ∃ y : ShiftedHom P T.obj₃ n, y.comp (m₃ T) hk = x := by
  rw [ShiftedHom.comp_mk₀] at h
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom P T.obj₃ n,
      (preadditiveCoyoneda.obj (op P)).homologySequenceδ T n k (by omega) y = x :=
    (ShortComplex.ab_exact_iff _).1
      ((preadditiveCoyoneda.obj (op P)).homologySequence_exact₁ T hT n k (by omega)) x h
  exact ⟨y, (preadditiveCoyoneda_homologySequenceδ_apply T n k (by omega) y).symm.trans hy⟩

theorem shiftedHom_yoneda_exact_two {B : C} (n : ℤ) (x : ShiftedHom T.obj₂ B n)
    (h : (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₁).comp x (add_zero n) = 0) :
    ∃ y : ShiftedHom T.obj₃ B n, (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₂).comp y (add_zero n) = x := by
  rw [ShiftedHom.mk₀_comp] at h
  obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ T hT x h
  exact ⟨y, by rw [ShiftedHom.mk₀_comp]; exact hy.symm⟩

theorem shiftedHom_yoneda_exact_one {B : C} (n k : ℤ) (hk : n + 1 = k) (x : ShiftedHom T.obj₁ B n)
    (h : (m₃ T).comp x hk = 0) :
    ∃ y : ShiftedHom T.obj₂ B n, (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₁).comp y (add_zero n) = x := by
  have h' := (preadditiveYoneda_homologySequenceδ_apply T n k hk x).trans h
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom T.obj₂ B n, T.mor₁ ≫ y = x := (ShortComplex.ab_exact_iff _).1
    ((preadditiveYoneda.obj B).homologySequence_exact₃ _ (op_distinguished T hT) n k hk) x h'
  exact ⟨y, by rw [ShiftedHom.mk₀_comp]; exact hy⟩

theorem shiftedHom_yoneda_exact_three {B : C} (n k : ℤ) (hk : n + 1 = k) (x : ShiftedHom T.obj₃ B k)
    (h : (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₂).comp x (add_zero k) = 0) :
    ∃ y : ShiftedHom T.obj₁ B n, (m₃ T).comp y hk = x := by
  rw [ShiftedHom.mk₀_comp] at h
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom T.obj₁ B n,
      (preadditiveYoneda.obj B).homologySequenceδ
        ((triangleOpEquivalence _).functor.obj (op T)) n k hk y = x := (ShortComplex.ab_exact_iff _).1
    ((preadditiveYoneda.obj B).homologySequence_exact₁ _ (op_distinguished T hT) n k hk) x h
  exact ⟨y, (preadditiveYoneda_homologySequenceδ_apply T n k hk y).symm.trans hy⟩

end TriAb
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
namespace TriAb
set_option linter.unusedSectionVars false
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]

def IsTriangleArrow (T' : Triangle C) (T : Triangle D) (φ₁ : ShiftedHom (F.obj T'.obj₁) T.obj₁ (0 : ℤ))
    (φ₂ : ShiftedHom (F.obj T'.obj₂) T.obj₂ (0 : ℤ)) (φ₃ : ShiftedHom (F.obj T'.obj₃) T.obj₃ (0 : ℤ)) : Prop :=
  φ₁.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₁) (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl T'.mor₁).map F).comp φ₂ (add_zero 0) ∧
    φ₂.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₂) (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl T'.mor₂).map F).comp φ₃ (add_zero 0) ∧
    φ₃.comp (m₃ T) (add_zero 1) = ((m₃ T').map F).comp φ₁ (zero_add 1)

theorem ex_mk₀ {X Y : D} (φ : ShiftedHom X Y (0 : ℤ)) : ∃ g : X ⟶ Y, ShiftedHom.mk₀ (0 : ℤ) rfl g = φ :=
  ⟨_, (ShiftedHom.homEquiv (0 : ℤ) rfl).apply_symm_apply φ⟩

theorem mk₀_inj {X Y : D} {g g' : X ⟶ Y} (h : ShiftedHom.mk₀ (0 : ℤ) rfl g = ShiftedHom.mk₀ (0 : ℤ) rfl g') :
    g = g' := (ShiftedHom.homEquiv (0 : ℤ) rfl).injective h

def IsShiftedIso {X Y : D} (φ : ShiftedHom X Y (0 : ℤ)) : Prop := IsIso (X := X) (Y := Y⟦(0 : ℤ)⟧) φ

theorem isIso_mk₀_iff {X Y : D} (g : X ⟶ Y) : IsShiftedIso (ShiftedHom.mk₀ (0 : ℤ) rfl g) ↔ IsIso g := by
  unfold IsShiftedIso
  constructor
  · intro h
    have : IsIso (g ≫ (shiftFunctorZero' D (0 : ℤ) rfl).inv.app Y) := h
    exact IsIso.of_isIso_comp_right g ((shiftFunctorZero' D (0 : ℤ) rfl).inv.app Y)
  · intro h
    exact (inferInstance : IsIso (g ≫ (shiftFunctorZero' D (0 : ℤ) rfl).inv.app Y))

section
variable (T' : Triangle C) (T : Triangle D)
theorem c₁_iff (g₁ : F.obj T'.obj₁ ⟶ T.obj₁) (g₂ : F.obj T'.obj₂ ⟶ T.obj₂) :
    (ShiftedHom.mk₀ (0 : ℤ) rfl g₁).comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₁) (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl T'.mor₁).map F).comp (ShiftedHom.mk₀ (0 : ℤ) rfl g₂) (add_zero 0) ↔
    (F.mapTriangle.obj T').mor₁ ≫ g₂ = g₁ ≫ T.mor₁ := by
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  exact ⟨fun h => (mk₀_inj h).symm, fun h => by rw [show F.map T'.mor₁ ≫ g₂ = g₁ ≫ T.mor₁ from h]⟩
theorem c₂_iff (g₂ : F.obj T'.obj₂ ⟶ T.obj₂) (g₃ : F.obj T'.obj₃ ⟶ T.obj₃) :
    (ShiftedHom.mk₀ (0 : ℤ) rfl g₂).comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₂) (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl T'.mor₂).map F).comp (ShiftedHom.mk₀ (0 : ℤ) rfl g₃) (add_zero 0) ↔
    (F.mapTriangle.obj T').mor₂ ≫ g₃ = g₂ ≫ T.mor₂ := by
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  exact ⟨fun h => (mk₀_inj h).symm, fun h => by rw [show F.map T'.mor₂ ≫ g₃ = g₂ ≫ T.mor₂ from h]⟩
theorem c₃_iff (g₁ : F.obj T'.obj₁ ⟶ T.obj₁) (g₃ : F.obj T'.obj₃ ⟶ T.obj₃) :
    (ShiftedHom.mk₀ (0 : ℤ) rfl g₃).comp (m₃ T) (add_zero 1) =
      ((m₃ T').map F).comp (ShiftedHom.mk₀ (0 : ℤ) rfl g₁) (zero_add 1) ↔
    (F.mapTriangle.obj T').mor₃ ≫ g₁⟦(1 : ℤ)⟧' = g₃ ≫ T.mor₃ := by
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  exact ⟨fun h => h.symm, fun h => h.symm⟩
theorem isTriangleArrow_iff (g₁ : F.obj T'.obj₁ ⟶ T.obj₁)
    (g₂ : F.obj T'.obj₂ ⟶ T.obj₂) (g₃ : F.obj T'.obj₃ ⟶ T.obj₃) :
    IsTriangleArrow F T' T (ShiftedHom.mk₀ (0 : ℤ) rfl g₁) (ShiftedHom.mk₀ (0 : ℤ) rfl g₂) (ShiftedHom.mk₀ (0 : ℤ) rfl g₃) ↔
      ((F.mapTriangle.obj T').mor₁ ≫ g₂ = g₁ ≫ T.mor₁ ∧ (F.mapTriangle.obj T').mor₂ ≫ g₃ = g₂ ≫ T.mor₂ ∧
        (F.mapTriangle.obj T').mor₃ ≫ g₁⟦(1 : ℤ)⟧' = g₃ ≫ T.mor₃) := by
  unfold IsTriangleArrow
  rw [c₁_iff, c₂_iff, c₃_iff]

variable [F.IsTriangulated] (hT' : T' ∈ distTriang C) (hT : T ∈ distTriang D)
include hT' hT

theorem complete₃A (φ₁ : ShiftedHom (F.obj T'.obj₁) T.obj₁ (0 : ℤ)) (φ₂ : ShiftedHom (F.obj T'.obj₂) T.obj₂ (0 : ℤ))
    (h : φ₁.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₁) (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl T'.mor₁).map F).comp φ₂ (add_zero 0)) :
    ∃ φ₃, IsTriangleArrow F T' T φ₁ φ₂ φ₃ := by
  obtain ⟨g₁, rfl⟩ := ex_mk₀ φ₁
  obtain ⟨g₂, rfl⟩ := ex_mk₀ φ₂
  obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism _ _ (F.map_distinguished T' hT') hT g₁ g₂
    ((c₁_iff F T' T g₁ g₂).1 h)
  exact ⟨ShiftedHom.mk₀ (0 : ℤ) rfl c, h, (c₂_iff F T' T g₂ c).2 hc₂, (c₃_iff F T' T g₁ c).2 hc₃⟩

theorem complete₁A (φ₂ : ShiftedHom (F.obj T'.obj₂) T.obj₂ (0 : ℤ)) (φ₃ : ShiftedHom (F.obj T'.obj₃) T.obj₃ (0 : ℤ))
    (h : φ₂.comp (ShiftedHom.mk₀ (0 : ℤ) rfl T.mor₂) (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl T'.mor₂).map F).comp φ₃ (add_zero 0)) :
    ∃ φ₁, IsTriangleArrow F T' T φ₁ φ₂ φ₃ := by
  obtain ⟨g₂, rfl⟩ := ex_mk₀ φ₂
  obtain ⟨g₃, rfl⟩ := ex_mk₀ φ₃
  obtain ⟨a, ha₁, ha₃⟩ := complete_distinguished_triangle_morphism₁ _ _ (F.map_distinguished T' hT') hT g₂ g₃
    ((c₂_iff F T' T g₂ g₃).1 h)
  exact ⟨ShiftedHom.mk₀ (0 : ℤ) rfl a, (c₁_iff F T' T a g₂).2 ha₁, h, (c₃_iff F T' T a g₃).2 ha₃⟩

theorem complete₂A (φ₁ : ShiftedHom (F.obj T'.obj₁) T.obj₁ (0 : ℤ)) (φ₃ : ShiftedHom (F.obj T'.obj₃) T.obj₃ (0 : ℤ))
    (h : φ₃.comp (m₃ T) (add_zero 1) = ((m₃ T').map F).comp φ₁ (zero_add 1)) :
    ∃ φ₂, IsTriangleArrow F T' T φ₁ φ₂ φ₃ := by
  obtain ⟨g₁, rfl⟩ := ex_mk₀ φ₁
  obtain ⟨g₃, rfl⟩ := ex_mk₀ φ₃
  obtain ⟨b, hb₁, hb₂⟩ := complete_distinguished_triangle_morphism₂ _ _ (F.map_distinguished T' hT') hT g₁ g₃
    ((c₃_iff F T' T g₁ g₃).1 h)
  exact ⟨ShiftedHom.mk₀ (0 : ℤ) rfl b, (c₁_iff F T' T g₁ b).2 hb₁, (c₂_iff F T' T b g₃).2 hb₂, h⟩

def triHom (g₁ : F.obj T'.obj₁ ⟶ T.obj₁) (g₂ : F.obj T'.obj₂ ⟶ T.obj₂) (g₃ : F.obj T'.obj₃ ⟶ T.obj₃)
    (h : IsTriangleArrow F T' T (ShiftedHom.mk₀ (0 : ℤ) rfl g₁) (ShiftedHom.mk₀ (0 : ℤ) rfl g₂)
      (ShiftedHom.mk₀ (0 : ℤ) rfl g₃)) : F.mapTriangle.obj T' ⟶ T :=
  Triangle.homMk _ _ g₁ g₂ g₃ ((isTriangleArrow_iff F T' T g₁ g₂ g₃).1 h).1 ((isTriangleArrow_iff F T' T g₁ g₂ g₃).1 h).2.1
    ((isTriangleArrow_iff F T' T g₁ g₂ g₃).1 h).2.2

theorem isShiftedIso_two_out_of_three (φ₁ : ShiftedHom (F.obj T'.obj₁) T.obj₁ (0 : ℤ)) (φ₂ : ShiftedHom (F.obj T'.obj₂) T.obj₂ (0 : ℤ))
    (φ₃ : ShiftedHom (F.obj T'.obj₃) T.obj₃ (0 : ℤ)) (h : IsTriangleArrow F T' T φ₁ φ₂ φ₃) :
    (IsShiftedIso φ₂ → IsShiftedIso φ₃ → IsShiftedIso φ₁) ∧ (IsShiftedIso φ₁ → IsShiftedIso φ₃ → IsShiftedIso φ₂) ∧ (IsShiftedIso φ₁ → IsShiftedIso φ₂ → IsShiftedIso φ₃) := by
  obtain ⟨g₁, rfl⟩ := ex_mk₀ φ₁
  obtain ⟨g₂, rfl⟩ := ex_mk₀ φ₂
  obtain ⟨g₃, rfl⟩ := ex_mk₀ φ₃
  simp only [isIso_mk₀_iff]
  have hm := F.map_distinguished T' hT'
  refine ⟨fun h₂ h₃ => ?_, fun h₁ h₃ => ?_, fun h₁ h₂ => ?_⟩
  · exact isIso₁_of_isIso₂₃ (triHom F T' T g₁ g₂ g₃ h) hm hT h₂ h₃
  · exact isIso₂_of_isIso₁₃ (triHom F T' T g₁ g₂ g₃ h) hm hT h₁ h₃
  · exact isIso₃_of_isIso₁₂ (triHom F T' T g₁ g₂ g₃ h) hm hT h₁ h₂
end

theorem exists_distTriang_isTriangleArrow [F.IsTriangulated] (T' : Triangle C) (hT' : T' ∈ distTriang C) {K₁ K₂ K₃ : D}
    (g₁ : F.obj T'.obj₁ ⟶ K₁) (g₂ : F.obj T'.obj₂ ⟶ K₂) (g₃ : F.obj T'.obj₃ ⟶ K₃) [IsIso g₁] [IsIso g₂]
    [IsIso g₃] : ∃ (a : K₁ ⟶ K₂) (b : K₂ ⟶ K₃) (c : K₃ ⟶ K₁⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang D ∧
      IsTriangleArrow F T' (Triangle.mk a b c) (ShiftedHom.mk₀ (0 : ℤ) rfl g₁) (ShiftedHom.mk₀ (0 : ℤ) rfl g₂)
        (ShiftedHom.mk₀ (0 : ℤ) rfl g₃) := by
  refine ⟨inv g₁ ≫ F.map T'.mor₁ ≫ g₂, inv g₂ ≫ F.map T'.mor₂ ≫ g₃,
    inv g₃ ≫ (F.map T'.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T'.obj₁) ≫ g₁⟦(1 : ℤ)⟧', ?_, ?_⟩
  · refine isomorphic_distinguished _ (F.map_distinguished T' hT') _
      (Triangle.isoMk _ _ (asIso g₁).symm (asIso g₂).symm (asIso g₃).symm ?_ ?_ ?_)
    · show (inv g₁ ≫ F.map T'.mor₁ ≫ g₂) ≫ inv g₂ = inv g₁ ≫ F.map T'.mor₁
      rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · show (inv g₂ ≫ F.map T'.mor₂ ≫ g₃) ≫ inv g₃ = inv g₂ ≫ F.map T'.mor₂
      rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · show (inv g₃ ≫ (F.map T'.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T'.obj₁) ≫ g₁⟦(1 : ℤ)⟧') ≫
          (inv g₁)⟦(1 : ℤ)⟧' = inv g₃ ≫ (F.map T'.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T'.obj₁)
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
  · refine (isTriangleArrow_iff F T' (Triangle.mk _ _ _) g₁ g₂ g₃).2 ⟨?_, ?_, ?_⟩
    · exact (IsIso.hom_inv_id_assoc g₁ _).symm
    · exact (IsIso.hom_inv_id_assoc g₂ _).symm
    · exact (IsIso.hom_inv_id_assoc g₃ _).symm

end TriAb
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} {L₁ L₂ L₃ : D Λ Y} {f : X ⟶ Y}
theorem ofD_zero' {K L : D Λ X} {n : ℤ} : DerivedArrowOver.ofD (0 : ShiftedHom L K n) = 0 :=
  (DerivedArrowOver.ofDEquiv K L n).map_zero
theorem exists_cone (a : DerivedArrowOver (𝟙 X) 0 K₂ K₁) : ∃ (K₃ : D Λ X) (T : Tri K₁ K₂ K₃), T.a = a := by
  obtain ⟨b, rfl⟩ := (DerivedArrowOver.ofDEquiv K₂ K₁ 0).surjective a
  obtain ⟨a', rfl⟩ := TriAb.ex_mk₀ b
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle a'
  exact ⟨Z, ⟨DerivedArrowOver.ofD₀ a', DerivedArrowOver.ofD₀ g, DerivedArrowOver.ofD h, a', g, h, hT, rfl, rfl, rfl⟩, rfl⟩
theorem exists_fiber (b : DerivedArrowOver (𝟙 X) 0 K₃ K₂) : ∃ (K₁ : D Λ X) (T : Tri K₁ K₂ K₃), T.b = b := by
  obtain ⟨c, rfl⟩ := (DerivedArrowOver.ofDEquiv K₃ K₂ 0).surjective b
  obtain ⟨b', rfl⟩ := TriAb.ex_mk₀ c
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle₁ b'
  exact ⟨Z, ⟨DerivedArrowOver.ofD₀ g, DerivedArrowOver.ofD₀ b', DerivedArrowOver.ofD h, g, b', h, hT, rfl, rfl, rfl⟩, rfl⟩
variable (T : Tri K₁ K₂ K₃) (T' : Tri L₁ L₂ L₃)
include T in
theorem bdd₁ (h₂ : Bdd K₂) (h₃ : Bdd K₃) : Bdd K₁ := by
  obtain ⟨a', b', c', hT, -, -, -⟩ := T.dist
  exact (DerivedCategory.TStructure.t).plus.ext_of_isTriangulatedClosed₁ _ hT h₂ h₃
include T in
theorem bdd₂ (h₁ : Bdd K₁) (h₃ : Bdd K₃) : Bdd K₂ := by
  obtain ⟨a', b', c', hT, -, -, -⟩ := T.dist
  exact (DerivedCategory.TStructure.t).plus.ext_of_isTriangulatedClosed₂ _ hT h₁ h₃
include T in
theorem bdd₃ (h₁ : Bdd K₁) (h₂ : Bdd K₂) : Bdd K₃ := by
  obtain ⟨a', b', c', hT, -, -, -⟩ := T.dist
  exact (DerivedCategory.TStructure.t).plus.ext_of_isTriangulatedClosed₃ _ hT h₁ h₂
theorem b_a : T.b.comp T.a (𝟙 X) 0 = 0 := by
  obtain ⟨a', b', c', hT, ha, hb, -⟩ := T.dist
  rw [ha, hb, DerivedArrowOver.ofD₀, DerivedArrowOver.ofD₀, DerivedArrowOver.ofD_comp, ShiftedHom.mk₀_comp_mk₀,
    show a' ≫ b' = 0 from comp_distTriang_mor_zero₁₂ _ hT, ShiftedHom.mk₀_zero, ofD_zero']
theorem c_b : T.c.comp T.b (𝟙 X) 1 = 0 := by
  obtain ⟨a', b', c', hT, -, hb, hc⟩ := T.dist
  rw [hb, hc, DerivedArrowOver.ofD₀, DerivedArrowOver.ofD_comp, ShiftedHom.mk₀_comp]
  rw [show b' ≫ c' = 0 from comp_distTriang_mor_zero₂₃ _ hT, ofD_zero']
theorem a_c : T.a.comp T.c (𝟙 X) 1 = 0 := by
  obtain ⟨a', b', c', hT, ha, -, hc⟩ := T.dist
  rw [ha, hc, DerivedArrowOver.ofD₀, DerivedArrowOver.ofD_comp, ShiftedHom.comp_mk₀]
  rw [show c' ≫ a'⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT, ofD_zero']
theorem isCartesianOfDegree_a_iff : T.a.IsCartesianOfDegree ↔ IsZero K₃ := by
  obtain ⟨a', b', c', hT, ha, -, -⟩ := T.dist
  rw [ha, DerivedArrowOver.ofD₀_isCartesianOfDegree]
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).symm
theorem isCartesianOfDegree_b_iff : T.b.IsCartesianOfDegree ↔ IsZero K₁ := by
  obtain ⟨a', b', c', hT, -, hb, -⟩ := T.dist
  rw [hb, DerivedArrowOver.ofD₀_isCartesianOfDegree]
  exact (Triangle.isZero₁_iff_isIso₂ _ hT).symm
theorem isCartesianOfDegree_c_iff : T.c.IsCartesianOfDegree ↔ IsZero K₂ := by
  obtain ⟨a', b', c', hT, -, -, hc⟩ := T.dist
  rw [hc]
  refine Iff.trans ?_ (Triangle.isZero₂_iff_isIso₃ _ hT).symm
  show IsIso ((ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedPullbackIdIso Λ X).hom.app K₃)).comp c' (add_zero 1)) ↔ IsIso c'
  rw [ShiftedHom.mk₀_comp]
  exact isIso_comp_left_iff _ _
end Tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} {L₁ L₂ L₃ : D Λ Y} {f : X ⟶ Y}
variable (T : Tri K₁ K₂ K₃) (T' : Tri L₁ L₂ L₃)
section
variable {T T'} {a' : K₁ ⟶ K₂} {b' : K₂ ⟶ K₃} {c' : K₃ ⟶ K₁⟦(1 : ℤ)⟧} {aY : L₁ ⟶ L₂} {bY : L₂ ⟶ L₃}
  {cY : L₃ ⟶ L₁⟦(1 : ℤ)⟧}
theorem comp_comm_iff_mor1 (ha : T.a = DerivedArrowOver.ofD₀ a') (ha' : T'.a = DerivedArrowOver.ofD₀ aY) (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₂ : DerivedArrowOver f 0 K₂ L₂) :
    T.a.comp φ₁ f 0 = φ₂.comp T'.a f 0 ↔ φ₁.hom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl a') (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl aY).map (derivedEtalePullback Λ f)).comp φ₂.hom (add_zero 0) := by
  rw [ha, ha']
  exact ⟨fun h => (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl a') φ₁ (add_zero 0)).symm.trans
      ((congrArg DerivedArrowOver.hom h).trans (DerivedArrowOver.comp_ofD_hom φ₂ (ShiftedHom.mk₀ (0 : ℤ) rfl aY) (add_zero 0))),
    fun h => (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl a') φ₁ (add_zero 0)).trans
      (h.trans (DerivedArrowOver.comp_ofD_hom φ₂ (ShiftedHom.mk₀ (0 : ℤ) rfl aY) (add_zero 0)).symm)⟩
theorem comp_comm_iff_mor2 (hb : T.b = DerivedArrowOver.ofD₀ b') (hb' : T'.b = DerivedArrowOver.ofD₀ bY) (φ₂ : DerivedArrowOver f 0 K₂ L₂) (φ₃ : DerivedArrowOver f 0 K₃ L₃) :
    T.b.comp φ₂ f 0 = φ₃.comp T'.b f 0 ↔ φ₂.hom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl b') (add_zero 0) =
      ((ShiftedHom.mk₀ (0 : ℤ) rfl bY).map (derivedEtalePullback Λ f)).comp φ₃.hom (add_zero 0) := by
  rw [hb, hb']
  exact ⟨fun h => (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl b') φ₂ (add_zero 0)).symm.trans
      ((congrArg DerivedArrowOver.hom h).trans (DerivedArrowOver.comp_ofD_hom φ₃ (ShiftedHom.mk₀ (0 : ℤ) rfl bY) (add_zero 0))),
    fun h => (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl b') φ₂ (add_zero 0)).trans
      (h.trans (DerivedArrowOver.comp_ofD_hom φ₃ (ShiftedHom.mk₀ (0 : ℤ) rfl bY) (add_zero 0)).symm)⟩
theorem isTriangleArrow_iff' (hc : T.c = DerivedArrowOver.ofD c') (hc' : T'.c = DerivedArrowOver.ofD cY) (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₃ : DerivedArrowOver f 0 K₃ L₃) :
    T.c.comp φ₃ f 1 = φ₁.comp T'.c f 1 ↔ φ₃.hom.comp (TriAb.m₃ (Triangle.mk a' b' c')) (add_zero 1) =
      ((TriAb.m₃ (Triangle.mk aY bY cY)).map (derivedEtalePullback Λ f)).comp φ₁.hom (zero_add 1) := by
  rw [hc, hc']
  exact ⟨fun h => (DerivedArrowOver.ofD_comp_hom c' φ₃ (add_zero 1)).symm.trans
      ((congrArg DerivedArrowOver.hom h).trans (DerivedArrowOver.comp_ofD_hom φ₁ cY (zero_add 1))),
    fun h => (DerivedArrowOver.ofD_comp_hom c' φ₃ (add_zero 1)).trans (h.trans (DerivedArrowOver.comp_ofD_hom φ₁ cY (zero_add 1)).symm)⟩
theorem isTriangleArrowOver_iff (ha : T.a = DerivedArrowOver.ofD₀ a') (hb : T.b = DerivedArrowOver.ofD₀ b') (hc : T.c = DerivedArrowOver.ofD c') (ha' : T'.a = DerivedArrowOver.ofD₀ aY)
    (hb' : T'.b = DerivedArrowOver.ofD₀ bY) (hc' : T'.c = DerivedArrowOver.ofD cY) (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₂ : DerivedArrowOver f 0 K₂ L₂)
    (φ₃ : DerivedArrowOver f 0 K₃ L₃) : Arr T T' f φ₁ φ₂ φ₃ ↔
      TriAb.IsTriangleArrow (derivedEtalePullback Λ f) (Triangle.mk aY bY cY) (Triangle.mk a' b' c') φ₁.hom φ₂.hom φ₃.hom := by
  unfold TriAb.IsTriangleArrow
  exact ⟨fun A => ⟨(comp_comm_iff_mor1 ha ha' φ₁ φ₂).1 A.a, (comp_comm_iff_mor2 hb hb' φ₂ φ₃).1 A.b, (isTriangleArrow_iff' hc hc' φ₁ φ₃).1 A.c⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(comp_comm_iff_mor1 ha ha' φ₁ φ₂).2 h1, (comp_comm_iff_mor2 hb hb' φ₂ φ₃).2 h2, (isTriangleArrow_iff' hc hc' φ₁ φ₃).2 h3⟩⟩
end
theorem complete₃ (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₂ : DerivedArrowOver f 0 K₂ L₂) (h : T.a.comp φ₁ f 0 = φ₂.comp T'.a f 0) :
    ∃ φ₃, Arr T T' f φ₁ φ₂ φ₃ := by
  obtain ⟨a', b', c', hT, ha, hb, hc⟩ := T.dist
  obtain ⟨aY, bY, cY, hT', ha', hb', hc'⟩ := T'.dist
  obtain ⟨ψ, hψ⟩ := TriAb.complete₃A (derivedEtalePullback Λ f) _ _ hT' hT φ₁.hom φ₂.hom ((comp_comm_iff_mor1 ha ha' φ₁ φ₂).1 h)
  exact ⟨DerivedArrowOver.mk ψ, (isTriangleArrowOver_iff ha hb hc ha' hb' hc' φ₁ φ₂ (DerivedArrowOver.mk ψ)).2 hψ⟩
theorem complete₁ (φ₂ : DerivedArrowOver f 0 K₂ L₂) (φ₃ : DerivedArrowOver f 0 K₃ L₃) (h : T.b.comp φ₂ f 0 = φ₃.comp T'.b f 0) :
    ∃ φ₁, Arr T T' f φ₁ φ₂ φ₃ := by
  obtain ⟨a', b', c', hT, ha, hb, hc⟩ := T.dist
  obtain ⟨aY, bY, cY, hT', ha', hb', hc'⟩ := T'.dist
  obtain ⟨ψ, hψ⟩ := TriAb.complete₁A (derivedEtalePullback Λ f) _ _ hT' hT φ₂.hom φ₃.hom ((comp_comm_iff_mor2 hb hb' φ₂ φ₃).1 h)
  exact ⟨DerivedArrowOver.mk ψ, (isTriangleArrowOver_iff ha hb hc ha' hb' hc' (DerivedArrowOver.mk ψ) φ₂ φ₃).2 hψ⟩
theorem complete₂ (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₃ : DerivedArrowOver f 0 K₃ L₃) (h : T.c.comp φ₃ f 1 = φ₁.comp T'.c f 1) :
    ∃ φ₂, Arr T T' f φ₁ φ₂ φ₃ := by
  obtain ⟨a', b', c', hT, ha, hb, hc⟩ := T.dist
  obtain ⟨aY, bY, cY, hT', ha', hb', hc'⟩ := T'.dist
  obtain ⟨ψ, hψ⟩ := TriAb.complete₂A (derivedEtalePullback Λ f) _ _ hT' hT φ₁.hom φ₃.hom ((isTriangleArrow_iff' hc hc' φ₁ φ₃).1 h)
  exact ⟨DerivedArrowOver.mk ψ, (isTriangleArrowOver_iff ha hb hc ha' hb' hc' φ₁ (DerivedArrowOver.mk ψ) φ₃).2 hψ⟩
theorem exists_pull (f : X ⟶ Y) (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₂ : DerivedArrowOver f 0 K₂ L₂) (φ₃ : DerivedArrowOver f 0 K₃ L₃) (h₁ : φ₁.IsCartesianOfDegree)
    (h₂ : φ₂.IsCartesianOfDegree) (h₃ : φ₃.IsCartesianOfDegree) : ∃ T : Tri K₁ K₂ K₃, Arr T T' f φ₁ φ₂ φ₃ := by
  obtain ⟨aY, bY, cY, hT', ha', hb', hc'⟩ := T'.dist
  obtain ⟨g₁, hg₁⟩ := TriAb.ex_mk₀ φ₁.hom
  obtain ⟨g₂, hg₂⟩ := TriAb.ex_mk₀ φ₂.hom
  obtain ⟨g₃, hg₃⟩ := TriAb.ex_mk₀ φ₃.hom
  have i₁ : IsIso g₁ := (TriAb.isIso_mk₀_iff g₁).1 (by rw [hg₁]; exact h₁)
  have i₂ : IsIso g₂ := (TriAb.isIso_mk₀_iff g₂).1 (by rw [hg₂]; exact h₂)
  have i₃ : IsIso g₃ := (TriAb.isIso_mk₀_iff g₃).1 (by rw [hg₃]; exact h₃)
  obtain ⟨a, b, c, hT, hA⟩ := @TriAb.exists_distTriang_isTriangleArrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ (derivedEtalePullback Λ f) _ _ _ hT' _ _ _ g₁ g₂ g₃ i₁ i₂ i₃
  refine ⟨⟨DerivedArrowOver.ofD₀ a, DerivedArrowOver.ofD₀ b, DerivedArrowOver.ofD c, a, b, c, hT, rfl, rfl, rfl⟩, ?_⟩
  refine (isTriangleArrowOver_iff rfl rfl rfl ha' hb' hc' φ₁ φ₂ φ₃).2 ?_
  rw [← hg₁, ← hg₂, ← hg₃]
  exact hA
variable {T T'} {φ₁ : DerivedArrowOver f 0 K₁ L₁} {φ₂ : DerivedArrowOver f 0 K₂ L₂} {φ₃ : DerivedArrowOver f 0 K₃ L₃} (A : Arr T T' f φ₁ φ₂ φ₃)
include A
theorem Arr.isCartesian_one_of_two_three (h₂ : φ₂.IsCartesianOfDegree) (h₃ : φ₃.IsCartesianOfDegree) : φ₁.IsCartesianOfDegree := by
  obtain ⟨a', b', c', hT, ha, hb, hc⟩ := T.dist
  obtain ⟨aY, bY, cY, hT', ha', hb', hc'⟩ := T'.dist
  exact (TriAb.isShiftedIso_two_out_of_three (derivedEtalePullback Λ f) _ _ hT' hT _ _ _ ((isTriangleArrowOver_iff ha hb hc ha' hb' hc' φ₁ φ₂ φ₃).1 A)).1 h₂ h₃
theorem Arr.isCartesian_two_of_one_three (h₁ : φ₁.IsCartesianOfDegree) (h₃ : φ₃.IsCartesianOfDegree) : φ₂.IsCartesianOfDegree := by
  obtain ⟨a', b', c', hT, ha, hb, hc⟩ := T.dist
  obtain ⟨aY, bY, cY, hT', ha', hb', hc'⟩ := T'.dist
  exact (TriAb.isShiftedIso_two_out_of_three (derivedEtalePullback Λ f) _ _ hT' hT _ _ _ ((isTriangleArrowOver_iff ha hb hc ha' hb' hc' φ₁ φ₂ φ₃).1 A)).2.1 h₁ h₃
theorem Arr.isCartesian_three_of_one_two (h₁ : φ₁.IsCartesianOfDegree) (h₂ : φ₂.IsCartesianOfDegree) : φ₃.IsCartesianOfDegree := by
  obtain ⟨a', b', c', hT, ha, hb, hc⟩ := T.dist
  obtain ⟨aY, bY, cY, hT', ha', hb', hc'⟩ := T'.dist
  exact (TriAb.isShiftedIso_two_out_of_three (derivedEtalePullback Λ f) _ _ hT' hT _ _ _ ((isTriangleArrowOver_iff ha hb hc ha' hb' hc' φ₁ φ₂ φ₃).1 A)).2.2 h₁ h₂
end Tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} {L₁ L₂ L₃ : D Λ Y} {f : X ⟶ Y}
variable (T : Tri K₁ K₂ K₃) (T' : Tri L₁ L₂ L₃)
theorem ex₂ (n : ℤ) (M : D Λ Y) (x : DerivedArrowOver f n K₂ M) (h : T.b.comp x f n = 0) : ∃ y : DerivedArrowOver f n K₁ M, T.a.comp y f n = x := by
  obtain ⟨a', b', c', hT, ha, hb, -⟩ := T.dist
  rw [ha]; rw [hb] at h
  have h' : x.hom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl b') (zero_add n) = 0 :=
    (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl b') x (zero_add n)).symm.trans (congrArg DerivedArrowOver.hom h)
  obtain ⟨y, hy⟩ := TriAb.shiftedHom_coyoneda_exact_two _ hT n x.hom h'
  exact ⟨DerivedArrowOver.mk y, (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl a') (DerivedArrowOver.mk y) (zero_add n)).trans hy⟩
theorem ex₃ (n k : ℤ) (hk : 1 + n = k) (M : D Λ Y) (x : DerivedArrowOver f n K₃ M) (h : T.c.comp x f k = 0) :
    ∃ y : DerivedArrowOver f n K₂ M, T.b.comp y f n = x := by
  obtain ⟨a', b', c', hT, -, hb, hc⟩ := T.dist
  rw [hb]; rw [hc] at h
  have h' : x.hom.comp c' hk = 0 := (DerivedArrowOver.ofD_comp_hom c' x hk).symm.trans (congrArg DerivedArrowOver.hom h)
  obtain ⟨y, hy⟩ := TriAb.shiftedHom_coyoneda_exact_three _ hT n k hk x.hom h'
  exact ⟨DerivedArrowOver.mk y, (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl b') (DerivedArrowOver.mk y) (zero_add n)).trans hy⟩
theorem ex₁ (n k : ℤ) (hk : 1 + n = k) (M : D Λ Y) (x : DerivedArrowOver f k K₁ M) (h : T.a.comp x f k = 0) :
    ∃ y : DerivedArrowOver f n K₃ M, T.c.comp y f k = x := by
  obtain ⟨a', b', c', hT, ha, -, hc⟩ := T.dist
  rw [hc]; rw [ha] at h
  have h' : x.hom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl a') (zero_add k) = 0 :=
    (DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl a') x (zero_add k)).symm.trans (congrArg DerivedArrowOver.hom h)
  obtain ⟨y, hy⟩ := TriAb.shiftedHom_coyoneda_exact_one _ hT n k hk x.hom h'
  exact ⟨DerivedArrowOver.mk y, (DerivedArrowOver.ofD_comp_hom c' (DerivedArrowOver.mk y) hk).trans hy⟩
theorem hom_pullback_exact_two (e : W ⟶ X) (n : ℤ) (J : D Λ W) (x : DerivedArrowOver e n J K₂) (h : x.comp T.a e n = 0) :
    ∃ y : DerivedArrowOver e n J K₃, y.comp T.b e n = x := by
  obtain ⟨a', b', c', hT, ha, hb, -⟩ := T.dist
  rw [hb]; rw [ha] at h
  have h' : (ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ e).map a')).comp x.hom (add_zero n) = 0 := by
    rw [← ShiftedHom.map_mk₀]
    exact (DerivedArrowOver.comp_ofD_hom x (ShiftedHom.mk₀ (0 : ℤ) rfl a') (add_zero n)).symm.trans (congrArg DerivedArrowOver.hom h)
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom ((derivedEtalePullback Λ e).obj K₃) J n,
      (ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ e).map b')).comp y (add_zero n) = x.hom :=
    TriAb.shiftedHom_yoneda_exact_two _ ((derivedEtalePullback Λ e).map_distinguished _ hT) n x.hom h'
  refine ⟨DerivedArrowOver.mk y, (DerivedArrowOver.comp_ofD_hom (DerivedArrowOver.mk y) (ShiftedHom.mk₀ (0 : ℤ) rfl b') (add_zero n)).trans ?_⟩
  rw [ShiftedHom.map_mk₀]
  exact hy
theorem hom_pullback_exact_one (e : W ⟶ X) (n k : ℤ) (hk : n + 1 = k) (J : D Λ W) (x : DerivedArrowOver e n J K₁) (h : x.comp T.c e k = 0) :
    ∃ y : DerivedArrowOver e n J K₂, y.comp T.a e n = x := by
  obtain ⟨a', b', c', hT, ha, -, hc⟩ := T.dist
  rw [ha]; rw [hc] at h
  have h' : (ShiftedHom.map (C := D Λ X) c' (derivedEtalePullback Λ e)).comp x.hom hk = 0 :=
    (DerivedArrowOver.comp_ofD_hom x c' hk).symm.trans (congrArg DerivedArrowOver.hom h)
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom ((derivedEtalePullback Λ e).obj K₂) J n,
      (ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ e).map a')).comp y (add_zero n) = x.hom :=
    TriAb.shiftedHom_yoneda_exact_one _ ((derivedEtalePullback Λ e).map_distinguished _ hT) n k hk x.hom h'
  refine ⟨DerivedArrowOver.mk y, (DerivedArrowOver.comp_ofD_hom (DerivedArrowOver.mk y) (ShiftedHom.mk₀ (0 : ℤ) rfl a') (add_zero n)).trans ?_⟩
  rw [ShiftedHom.map_mk₀]
  exact hy
theorem triangle_coexact_third (e : W ⟶ X) (n k : ℤ) (hk : n + 1 = k) (J : D Λ W) (x : DerivedArrowOver e k J K₃) (h : x.comp T.b e k = 0) :
    ∃ y : DerivedArrowOver e n J K₁, y.comp T.c e k = x := by
  obtain ⟨a', b', c', hT, -, hb, hc⟩ := T.dist
  rw [hc]; rw [hb] at h
  have h' : (ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ e).map b')).comp x.hom (add_zero k) = 0 := by
    rw [← ShiftedHom.map_mk₀]
    exact (DerivedArrowOver.comp_ofD_hom x (ShiftedHom.mk₀ (0 : ℤ) rfl b') (add_zero k)).symm.trans (congrArg DerivedArrowOver.hom h)
  obtain ⟨y, hy⟩ : ∃ y : ShiftedHom ((derivedEtalePullback Λ e).obj K₁) J n,
      (ShiftedHom.map (C := D Λ X) c' (derivedEtalePullback Λ e)).comp y hk = x.hom :=
    TriAb.shiftedHom_yoneda_exact_three _ ((derivedEtalePullback Λ e).map_distinguished _ hT) n k hk x.hom h'
  exact ⟨DerivedArrowOver.mk y, (DerivedArrowOver.comp_ofD_hom (DerivedArrowOver.mk y) c' hk).trans hy⟩
end Tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} {L₁ L₂ L₃ : D Λ Y} {f : X ⟶ Y}
section rows
variable {Y' : SmallScheme₂} (T : Tri K₁ K₂ K₃) (g : X ⟶ Y') (M : D Λ Y')
def aL (m : ℤ) : DerivedArrowOver g m K₁ M →+ DerivedArrowOver g m K₂ M :=
  AddMonoidHom.mk' (fun y => T.a.comp y g m) (fun y z => DerivedArrowOver.comp_add _ _ _ _ _)
def bL (m : ℤ) : DerivedArrowOver g m K₂ M →+ DerivedArrowOver g m K₃ M :=
  AddMonoidHom.mk' (fun y => T.b.comp y g m) (fun y z => DerivedArrowOver.comp_add _ _ _ _ _)
def cL (m k : ℤ) (hk : 1 + m = k) : DerivedArrowOver g m K₃ M →+ DerivedArrowOver g k K₁ M :=
  AddMonoidHom.mk' (fun y => T.c.comp y g k) (fun y z => DerivedArrowOver.comp_add _ _ _ _ _)
theorem exact_aL_bL (m : ℤ) : Function.Exact (aL T g M m) (bL T g M m) := by
  intro y
  constructor
  · intro h
    obtain ⟨x, hx⟩ := T.ex₂ m M y h
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    show T.b.comp (T.a.comp x g m) g m = 0
    rw [← DerivedArrowOver.comp_assoc T.b T.a x (ef := 𝟙 X) (fg := g) (efg := g) (by simp) (by simp) (by simp) (add_zero 0) (zero_add m) (zero_add m), b_a, DerivedArrowOver.zero_comp]
theorem exact_bL_cL (m k : ℤ) (hk : 1 + m = k) : Function.Exact (bL T g M m) (cL T g M m k hk) := by
  intro y
  constructor
  · intro h
    obtain ⟨x, hx⟩ := T.ex₃ m k hk M y h
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    show T.c.comp (T.b.comp x g m) g k = 0
    rw [← DerivedArrowOver.comp_assoc T.c T.b x (ef := 𝟙 X) (fg := g) (efg := g) (by simp) (by simp) (by simp) (add_zero 1) (zero_add m) hk, c_b, DerivedArrowOver.zero_comp]
theorem exact_connecting_first (m k : ℤ) (hk : 1 + m = k) : Function.Exact (cL T g M m k hk) (aL T g M k) := by
  intro y
  constructor
  · intro h
    obtain ⟨x, hx⟩ := T.ex₁ m k hk M y h
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    show T.a.comp (T.c.comp x g k) g k = 0
    rw [← DerivedArrowOver.comp_assoc T.a T.c x (ef := 𝟙 X) (fg := g) (efg := g) (by simp) (by simp) (by simp) (zero_add 1) hk hk, a_c, DerivedArrowOver.zero_comp]
end rows
def vL {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) (M : D Λ Y) (m : ℤ) : DerivedArrowOver (𝟙 Y) m L M →+ DerivedArrowOver f m K M :=
  AddMonoidHom.mk' (fun ψ => φ.comp ψ f m) (fun y z => DerivedArrowOver.comp_add _ _ _ _ _)
def CompBijectiveAllDegrees {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) (M : D Λ Y) : Prop := ∀ m : ℤ, Function.Bijective (vL φ M m)
variable {T : Tri K₁ K₂ K₃} {T' : Tri L₁ L₂ L₃} {φ₁ : DerivedArrowOver f 0 K₁ L₁} {φ₂ : DerivedArrowOver f 0 K₂ L₂} {φ₃ : DerivedArrowOver f 0 K₃ L₃}
  (A : Arr T T' f φ₁ φ₂ φ₃) (M : D Λ Y)
include A
theorem cmA (m : ℤ) : (aL T f M m).comp (vL φ₁ M m) = (vL φ₂ M m).comp (aL T' (𝟙 Y) M m) := by
  ext ψ
  show T.a.comp (φ₁.comp ψ f m) f m = φ₂.comp (T'.a.comp ψ (𝟙 Y) m) f m
  rw [← DerivedArrowOver.comp_assoc T.a φ₁ ψ (ef := f) (fg := f) (efg := f) (by simp) (by simp) (by simp) (add_zero 0) (zero_add m) (zero_add m), A.a,
    DerivedArrowOver.comp_assoc φ₂ T'.a ψ (ef := f) (fg := 𝟙 Y) (efg := f) (by simp) (by simp) (by simp) (add_zero 0) (zero_add m) (zero_add m)]
theorem cmB (m : ℤ) : (bL T f M m).comp (vL φ₂ M m) = (vL φ₃ M m).comp (bL T' (𝟙 Y) M m) := by
  ext ψ
  show T.b.comp (φ₂.comp ψ f m) f m = φ₃.comp (T'.b.comp ψ (𝟙 Y) m) f m
  rw [← DerivedArrowOver.comp_assoc T.b φ₂ ψ (ef := f) (fg := f) (efg := f) (by simp) (by simp) (by simp) (add_zero 0) (zero_add m) (zero_add m), A.b,
    DerivedArrowOver.comp_assoc φ₃ T'.b ψ (ef := f) (fg := 𝟙 Y) (efg := f) (by simp) (by simp) (by simp) (add_zero 0) (zero_add m) (zero_add m)]
theorem cmC (m k : ℤ) (hk : 1 + m = k) :
    (cL T f M m k hk).comp (vL φ₃ M m) = (vL φ₁ M k).comp (cL T' (𝟙 Y) M m k hk) := by
  ext ψ
  show T.c.comp (φ₃.comp ψ f m) f k = φ₁.comp (T'.c.comp ψ (𝟙 Y) k) f k
  rw [← DerivedArrowOver.comp_assoc T.c φ₃ ψ (ef := f) (fg := f) (efg := f) (by simp) (by simp) (by simp) (add_zero 1) (zero_add m) hk, A.c,
    DerivedArrowOver.comp_assoc φ₁ T'.c ψ (ef := f) (fg := 𝟙 Y) (efg := f) (by simp) (by simp) (by simp) (zero_add 1) hk hk]
theorem five₂ (h₁ : CompBijectiveAllDegrees φ₁ M) (h₃ : CompBijectiveAllDegrees φ₃ M) : CompBijectiveAllDegrees φ₂ M := fun m =>
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := cL T' (𝟙 Y) M (m - 1) m (by omega)) (f₂ := aL T' (𝟙 Y) M m) (f₃ := bL T' (𝟙 Y) M m)
    (f₄ := cL T' (𝟙 Y) M m (1 + m) rfl)
    (g₁ := cL T f M (m - 1) m (by omega)) (g₂ := aL T f M m) (g₃ := bL T f M m) (g₄ := cL T f M m (1 + m) rfl)
    (i₁ := vL φ₃ M (m - 1)) (i₂ := vL φ₁ M m) (i₃ := vL φ₂ M m) (i₄ := vL φ₃ M m) (i₅ := vL φ₁ M (1 + m))
    (cmC A M _ _ _) (cmA A M m) (cmB A M m) (cmC A M _ _ _)
    (exact_connecting_first T' _ M _ _ _) (exact_aL_bL T' _ M m) (exact_bL_cL T' _ M _ _ _)
    (exact_connecting_first T _ M _ _ _) (exact_aL_bL T _ M m) (exact_bL_cL T _ M _ _ _)
    (h₃ _).2 (h₁ m) (h₃ m) (h₁ _).1
theorem five₃ (h₁ : CompBijectiveAllDegrees φ₁ M) (h₂ : CompBijectiveAllDegrees φ₂ M) : CompBijectiveAllDegrees φ₃ M := fun m =>
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := aL T' (𝟙 Y) M m) (f₂ := bL T' (𝟙 Y) M m) (f₃ := cL T' (𝟙 Y) M m (1 + m) rfl)
    (f₄ := aL T' (𝟙 Y) M (1 + m))
    (g₁ := aL T f M m) (g₂ := bL T f M m) (g₃ := cL T f M m (1 + m) rfl) (g₄ := aL T f M (1 + m))
    (i₁ := vL φ₁ M m) (i₂ := vL φ₂ M m) (i₃ := vL φ₃ M m) (i₄ := vL φ₁ M (1 + m)) (i₅ := vL φ₂ M (1 + m))
    (cmA A M m) (cmB A M m) (cmC A M _ _ _) (cmA A M _)
    (exact_aL_bL T' _ M m) (exact_bL_cL T' _ M _ _ _) (exact_connecting_first T' _ M _ _ _)
    (exact_aL_bL T _ M m) (exact_bL_cL T _ M _ _ _) (exact_connecting_first T _ M _ _ _)
    (h₁ m).2 (h₂ m) (h₁ _) (h₂ _).1
theorem five₁ (h₂ : CompBijectiveAllDegrees φ₂ M) (h₃ : CompBijectiveAllDegrees φ₃ M) : CompBijectiveAllDegrees φ₁ M := fun m =>
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := bL T' (𝟙 Y) M (m - 1)) (f₂ := cL T' (𝟙 Y) M (m - 1) m (by omega)) (f₃ := aL T' (𝟙 Y) M m)
    (f₄ := bL T' (𝟙 Y) M m)
    (g₁ := bL T f M (m - 1)) (g₂ := cL T f M (m - 1) m (by omega)) (g₃ := aL T f M m) (g₄ := bL T f M m)
    (i₁ := vL φ₂ M (m - 1)) (i₂ := vL φ₃ M (m - 1)) (i₃ := vL φ₁ M m) (i₄ := vL φ₂ M m) (i₅ := vL φ₃ M m)
    (cmB A M _) (cmC A M _ _ _) (cmA A M m) (cmB A M m)
    (exact_bL_cL T' _ M _ _ _) (exact_connecting_first T' _ M _ _ _) (exact_aL_bL T' _ M m)
    (exact_bL_cL T _ M _ _ _) (exact_connecting_first T _ M _ _ _) (exact_aL_bL T _ M m)
    (h₂ _).2 (h₃ _) (h₂ m) (h₃ m).1
end Tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} {L₁ L₂ L₃ : D Λ Y} {f : X ⟶ Y}
theorem isPush_iff' {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) : φ.IsPush ↔ ∀ M, CompBijectiveAllDegrees φ M := by
  unfold DerivedArrowOver.IsPush CompBijectiveAllDegrees
  constructor
  · intro h M
    exact fun m => h m m (zero_add m) M
  · intro h m k hk M
    obtain rfl : k = m := by omega
    exact h M k
theorem acyc_iff' {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) : φ.Acyc ↔ CompBijectiveAllDegrees φ (done Λ Y) := by
  have hG : ∀ k : ℤ, Function.Bijective (fun x : DerivedArrowOver f k K (done Λ Y) =>
      DerivedArrowOver.ofD ((ShiftedHom.mk₀ (0 : ℤ) rfl (uIso Λ f).inv).comp x.hom (add_zero k))) := by
    intro k
    refine (DerivedArrowOver.ofDEquiv K (done Λ X) k).bijective.comp ?_
    refine ⟨fun x y h => ?_, fun y => ⟨DerivedArrowOver.mk ((uIso Λ f).hom ≫ y), ?_⟩⟩
    · have h' : (uIso Λ f).inv ≫ x.hom = (uIso Λ f).inv ≫ y.hom := by
        have := h
        beta_reduce at this
        rwa [ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp] at this
      exact (cancel_epi _).1 h'
    · show (ShiftedHom.mk₀ (0 : ℤ) rfl (uIso Λ f).inv).comp ((uIso Λ f).hom ≫ y) (add_zero k) = y
      rw [ShiftedHom.mk₀_comp, Iso.inv_hom_id_assoc]
  unfold DerivedArrowOver.Acyc CompBijectiveAllDegrees
  constructor
  · intro h
    exact fun m => (Function.Bijective.of_comp_iff' (hG m) _).1 (h m m (zero_add m))
  · intro h m k hk
    obtain rfl : k = m := by omega
    exact (Function.Bijective.of_comp_iff' (hG k) _).2 (h k)
variable (T : Tri K₁ K₂ K₃) (T' : Tri L₁ L₂ L₃)
theorem exists_push (f : X ⟶ Y) (h₁ : Bdd K₁) (h₂ : Bdd K₂) : ∃ (L₁ L₂ L₃ : D Λ Y) (T' : Tri L₁ L₂ L₃)
    (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₂ : DerivedArrowOver f 0 K₂ L₂) (φ₃ : DerivedArrowOver f 0 K₃ L₃), Arr T T' f φ₁ φ₂ φ₃ ∧ φ₁.IsPush ∧ φ₂.IsPush ∧
      φ₃.IsPush := by
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  obtain ⟨L₁, φ₁, -, p₁⟩ := @DerivedArrowOver.exists_push _ _ _ _ f K₁ a₁ ha₁
  obtain ⟨L₂, φ₂, -, p₂⟩ := @DerivedArrowOver.exists_push _ _ _ _ f K₂ a₂ ha₂
  obtain ⟨ψ, hψ⟩ := (p₂ 0 0 (add_zero 0) L₁).2 (T.a.comp φ₁ f 0)
  obtain ⟨u, rfl⟩ := (DerivedArrowOver.ofDEquiv L₂ L₁ 0).surjective ψ
  obtain ⟨aY, rfl⟩ := TriAb.ex_mk₀ u
  obtain ⟨L₃, T', hT'a⟩ := exists_cone (DerivedArrowOver.ofD₀ aY)
  obtain ⟨φ₃, A⟩ := complete₃ T T' φ₁ φ₂ (by rw [hT'a]; exact hψ.symm)
  have p₃ : φ₃.IsPush := (isPush_iff' _).2 fun M =>
    five₃ A M ((isPush_iff' _).1 p₁ M) ((isPush_iff' _).1 p₂ M)
  exact ⟨L₁, L₂, L₃, T', φ₁, φ₂, φ₃, A, p₁, p₂, p₃⟩
variable {T T'} {φ₁ : DerivedArrowOver f 0 K₁ L₁} {φ₂ : DerivedArrowOver f 0 K₂ L₂} {φ₃ : DerivedArrowOver f 0 K₃ L₃} (A : Arr T T' f φ₁ φ₂ φ₃)
include A
theorem Arr.push₁ (h₂ : φ₂.IsPush) (h₃ : φ₃.IsPush) : φ₁.IsPush :=
  (isPush_iff' _).2 fun M => five₁ A M ((isPush_iff' _).1 h₂ M) ((isPush_iff' _).1 h₃ M)
theorem Arr.push₂ (h₁ : φ₁.IsPush) (h₃ : φ₃.IsPush) : φ₂.IsPush :=
  (isPush_iff' _).2 fun M => five₂ A M ((isPush_iff' _).1 h₁ M) ((isPush_iff' _).1 h₃ M)
theorem Arr.push₃ (h₁ : φ₁.IsPush) (h₂ : φ₂.IsPush) : φ₃.IsPush :=
  (isPush_iff' _).2 fun M => five₃ A M ((isPush_iff' _).1 h₁ M) ((isPush_iff' _).1 h₂ M)
theorem Arr.acyc₁ (h₂ : φ₂.Acyc) (h₃ : φ₃.Acyc) : φ₁.Acyc :=
  (acyc_iff' _).2 (five₁ A _ ((acyc_iff' _).1 h₂) ((acyc_iff' _).1 h₃))
theorem Arr.acyc₂ (h₁ : φ₁.Acyc) (h₃ : φ₃.Acyc) : φ₂.Acyc :=
  (acyc_iff' _).2 (five₂ A _ ((acyc_iff' _).1 h₁) ((acyc_iff' _).1 h₃))
theorem Arr.acyc₃ (h₁ : φ₁.Acyc) (h₂ : φ₂.Acyc) : φ₃.Acyc :=
  (acyc_iff' _).2 (five₃ A _ ((acyc_iff' _).1 h₁) ((acyc_iff' _).1 h₂))
end Tri
end EtaleCohomologyTheory
end
end
