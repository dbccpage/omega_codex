import Mathlib
open CategoryTheory MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic

variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

structure CocommComonoid where
  X : C
  e : X ⟶ 𝟙_ C
  δ : X ⟶ X ⊗ X
  counit : δ ≫ e ▷ X ≫ (λ_ X).hom = 𝟙 X
  assoc : δ ≫ δ ▷ X ≫ (α_ X X X).hom = δ ≫ X ◁ δ
  comm : δ ≫ (β_ X X).hom = δ

namespace CocommComonoid
variable {C} (K : CocommComonoid C) {A B E L M N : C}

open Functor.OplaxMonoidal in
abbrev map {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] : CocommComonoid D where
  X := F.obj K.X
  e := F.map K.e ≫ η F
  δ := F.map K.δ ≫ Functor.OplaxMonoidal.δ F _ _
  counit := by
    rw [comp_whiskerRight, Category.assoc, Category.assoc, δ_natural_left_assoc, left_unitality_hom]
    simp only [← F.map_comp, K.counit, F.map_id]
  assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, δ_natural_left_assoc, δ_natural_right_assoc, associativity]
    simp only [← F.map_comp_assoc, K.assoc]
  comm := by
    conv_rhs => rw [← K.comm]
    simp

def pr (f : K.X ⟶ A) (g : K.X ⟶ B) : K.X ⟶ A ⊗ B := K.δ ≫ (f ⊗ₘ g)

section
variable (f : K.X ⟶ A) (g : K.X ⟶ B) (h : K.X ⟶ E) (c : K.X ⟶ 𝟙_ C)

@[reassoc (attr := simp)] theorem pr_left (a : A ⟶ E) : K.pr f g ≫ a ▷ B = K.pr (f ≫ a) g := by
  rw [pr, pr, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
@[reassoc (attr := simp)] theorem pr_right (a : B ⟶ E) : K.pr f g ≫ A ◁ a = K.pr f (g ≫ a) := by
  rw [pr, pr, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
@[reassoc (attr := simp)] theorem pr_swap : K.pr f g ≫ (β_ A B).hom = K.pr g f := by
  rw [pr, pr, Category.assoc, BraidedCategory.braiding_naturality, reassoc_of% K.comm]
@[reassoc (attr := simp)] theorem pr_comp_associator : K.pr (K.pr f g) h ≫ (α_ A B E).hom = K.pr f (K.pr g h) := by
  have := K.assoc =≫ (f ⊗ₘ g ⊗ₘ h)
  simpa only [pr, Category.assoc, ← associator_naturality, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp] using this
@[reassoc (attr := simp)] theorem pr_inv : K.pr f (K.pr g h) ≫ (α_ A B E).inv = K.pr (K.pr f g) h := by rw [Iso.comp_inv_eq, pr_comp_associator]

def m : K.X ⟶ K.X := K.pr c (𝟙 _) ≫ (λ_ _).hom

@[reassoc (attr := simp)] theorem pr_comp_leftUnitor : K.pr c f ≫ (λ_ _).hom = K.m c ≫ f := by
  rw [m, Category.assoc, ← leftUnitor_naturality, pr_right_assoc, Category.id_comp]
@[reassoc (attr := simp)] theorem pr_comp_rightUnitor : K.pr f c ≫ (ρ_ _).hom = K.m c ≫ f := by rw [← braiding_leftUnitor, pr_swap_assoc, pr_comp_leftUnitor]
@[simp] theorem m_e : K.m K.e = 𝟙 _ := by rw [m, pr, tensorHom_id, Category.assoc, K.counit]
@[reassoc (attr := simp)] theorem m_comp_e : K.m c ≫ K.e = c := by rw [← pr_comp_leftUnitor, unitors_equal, pr_comp_rightUnitor, m_e, Category.id_comp]
@[simp] theorem product_scalarAction_comp : K.pr (K.m c ≫ f) g = K.m c ≫ K.pr f g := by rw [← K.pr_comp_leftUnitor (K.pr f g), leftUnitor_tensor_hom, pr_inv_assoc, pr_left, pr_comp_leftUnitor]
@[simp] theorem pr_m_comp_right : K.pr f (K.m c ≫ g) = K.m c ≫ K.pr f g := by rw [← pr_swap, product_scalarAction_comp, Category.assoc, pr_swap]
theorem m_m (c') : K.m (K.m c ≫ c') = K.m c ≫ K.m c' := by rw [m, product_scalarAction_comp, Category.assoc]; rfl
end

abbrev Triv (s : K.X ⟶ L) : Prop := IsIso (K.pr s (𝟙 _))

def κ (M : C) : M ⊗ K.X ⟶ M := M ◁ K.e ≫ (ρ_ M).hom
def ex (M : C) (g : K.X ⟶ B) : M ⊗ K.X ⟶ (M ⊗ K.X) ⊗ B := M ◁ K.pr (𝟙 _) g ≫ (α_ _ _ _).inv

@[reassoc] theorem κ_nat (z : M ⟶ N) : z ▷ K.X ≫ K.κ N = K.κ M ≫ z := by simp [κ, ← whisker_exchange_assoc]
@[reassoc] theorem ex_nat (z : M ⟶ N) (g : K.X ⟶ B) : z ▷ K.X ≫ K.ex N g = K.ex M g ≫ z ▷ K.X ▷ B := by simp [ex, ← whisker_exchange_assoc]
@[reassoc] theorem ex_κ : K.ex M (𝟙 _) ≫ K.κ _ = 𝟙 _ :=
  Eq.trans (b := M ◁ (K.pr (𝟙 _) (𝟙 _) ≫ K.X ◁ K.e ≫ (ρ_ _).hom)) (by unfold ex κ; monoidal) (by rw [pr_right_assoc, pr_comp_rightUnitor]; simp)
@[reassoc] theorem ex_κ' : K.ex M (𝟙 _) ≫ K.κ M ▷ K.X = 𝟙 _ :=
  Eq.trans (b := M ◁ (K.pr (𝟙 _) (𝟙 _) ≫ K.e ▷ K.X ≫ (λ_ _).hom)) (by unfold ex κ; monoidal) (by rw [pr_left_assoc, pr_comp_leftUnitor]; simp)
@[reassoc] theorem ex_ex (g : K.X ⟶ B) : K.ex M (𝟙 _) ≫ K.ex _ g = K.ex M g ≫ K.ex M (𝟙 _) ▷ B :=
  calc _ = M ◁ (K.pr (𝟙 _) (𝟙 _) ≫ K.X ◁ K.pr (𝟙 _) g ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B := by unfold ex; monoidal
    _ = M ◁ (K.pr (𝟙 _) g ≫ K.pr (𝟙 _) (𝟙 _) ▷ B) ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ B := by congr 2; simp
    _ = _ := by unfold ex; monoidal

variable {K} {s : K.X ⟶ L}

theorem exists_quot (h : K.Triv s) : ∃ v : L ⊗ K.X ⟶ 𝟙_ C, K.ex L s ≫ v ▷ L ≫ (λ_ L).hom = K.κ L :=
  ⟨inv (K.pr s (𝟙 _)) ≫ K.e, (cancel_epi (K.pr s (𝟙 _))).1 (by simp [ex, κ])⟩

theorem exists_ratio (h : K.Triv s) (t) : ∃ c, K.m c ≫ s = t :=
  let ⟨v, e⟩ := exists_quot h
  ⟨K.pr t (𝟙 _) ≫ v, by simpa [ex, κ] using K.pr t (𝟙 _) ≫= e⟩

theorem exists_full (h : K.Triv s) (z : M ⊗ K.X ⟶ N ⊗ L) : ∃ (i : M ⊗ K.X ≅ (M ⊗ K.X) ⊗ L) (y : _), i.hom ≫ y ▷ L = z := by
  obtain ⟨v, e⟩ := exists_quot h
  obtain ⟨w, e⟩ : ∃ w, K.ex (N ⊗ L) s ≫ w ▷ L = K.κ _ := ⟨(α_ _ _ _).hom ≫ N ◁ v ≫ (ρ_ N).hom,
    Eq.trans (b := (α_ _ _ _).hom ≫ N ◁ (K.ex L s ≫ v ▷ L ≫ (λ_ L).hom)) (by unfold ex; monoidal) (by rw [e]; unfold κ; monoidal)⟩
  have : IsIso (K.ex M s) := by rw [ex, ← pr_swap]; infer_instance
  refine ⟨asIso (K.ex M s), K.ex M (𝟙 _) ≫ z ▷ _ ≫ w, ?_⟩
  rw [comp_whiskerRight, comp_whiskerRight, asIso_hom, ← ex_ex_assoc, ← ex_nat_assoc, e, κ_nat, ex_κ_assoc]

theorem isIso_of_triv [(tensorRight K.X).ReflectsIsomorphisms] {w : 𝟙_ C ⟶ L} (h : K.Triv (K.e ≫ w)) : IsIso w := by
  have e : K.pr K.e (𝟙 _) = (λ_ _).inv := (Iso.comp_hom_eq_id _).1 K.m_e
  rw [Triv, ← pr_left, e] at h
  have : IsIso ((tensorRight K.X).map w) := .of_isIso_comp_left (λ_ _).inv (w ▷ K.X)
  exact isIso_of_reflects_iso w (tensorRight K.X)

theorem triv_sq (h : K.Triv s) (u : L ⊗ L ≅ A) : K.Triv (K.pr s s ≫ u.hom) := by
  have : IsIso (K.pr s (𝟙 _) ≫ L ◁ K.pr s (𝟙 _) ≫ (α_ _ _ _).inv ≫ u.hom ▷ _) := inferInstance
  rwa [pr_right_assoc, Category.id_comp, pr_inv_assoc, pr_left] at this

variable [Preadditive C] [MonoidalPreadditive C] (f f' : K.X ⟶ A) (g g' : K.X ⟶ B)

@[simp] theorem sectionProduct_zero_left : K.pr (0 : _ ⟶ A) g = 0 := by simp [pr]
@[simp] theorem sectionProduct_add_left : K.pr (f + f') g = K.pr f g + K.pr f' g := by simp [pr, MonoidalPreadditive.add_tensor]
@[simp] theorem sectionProduct_add_right : K.pr f (g + g') = K.pr f g + K.pr f g' := by simp [pr, MonoidalPreadditive.tensor_add]
@[simp] theorem m_zero : K.m 0 = 0 := by rw [m, sectionProduct_zero_left, Limits.zero_comp]

omit [Preadditive C] [MonoidalPreadditive C] in
theorem cancel (h : K.Triv s) {c c'} (e : K.m c ≫ s = K.m c' ≫ s) : c = c' := by
  have : K.m c = K.m c' := (cancel_mono (K.pr s (𝟙 _))).1 (by rw [← product_scalarAction_comp, e, product_scalarAction_comp])
  simpa using this =≫ K.e

theorem eq_of_sq {t} {u : L ⊗ L ⟶ 𝟙_ C} (h : K.Triv s) (k : K.Triv (s + t)) (a : K.pr s s ≫ u = K.e) (b : K.pr t t ≫ u = K.e) : s = t := by
  obtain ⟨c, rfl⟩ := exists_ratio h t
  have e : K.m c ≫ K.m c = 𝟙 _ := by simpa [a, m_m] using congrArg K.m b
  simp [cancel (c := c) (c' := K.e) k (by simp [reassoc_of% e, add_comm])]

end CocommComonoid
end ArtinAllFields.GammaSpaceModel.Pic
