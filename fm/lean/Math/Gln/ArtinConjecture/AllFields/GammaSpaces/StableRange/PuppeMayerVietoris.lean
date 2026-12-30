import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.Cone
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.SequentialColimits
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

open CartesianMonoidalCategory
variable {R : Type} [CommRing R] {A B C D : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} (s : IsPushout f g u v)

def W (f : A ⟶ B) : GSp := pushout (f ≫ ιP.app B) (toUnit A)
def wl (f : A ⟶ B) : P.obj B ⟶ W f := pushout.inl _ _
def wr (f : A ⟶ B) : 𝟙_ GSp ⟶ W f := pushout.inr _ _
lemma isPushout_mappingCone (f : A ⟶ B) : IsPushout (f ≫ ιP.app B) (toUnit A) (wl f) (wr f) := .of_hasPushout _ _
attribute [irreducible] wl wr W

@[reassoc] lemma ιP_nat (f : A ⟶ B) : ιP.app A ≫ P.map f = f ≫ ιP.app B := (ιP.naturality f).symm

def dW : D ⟶ W f := s.desc (ιP.app B ≫ wl f) (toUnit _ ≫ wr f) (isPushout_mappingCone f).w
def sW (f : A ⟶ B) : RelativeSuspension.obj A ⟶ W f := (sq A).desc (P.map f ≫ wl f) (toUnit _ ≫ wr f) ((ιP_nat_assoc f _).trans (isPushout_mappingCone f).w)
@[reassoc] lemma l_dW : u ≫ dW s = ιP.app B ≫ wl f := s.inl_desc _ _ _
@[reassoc] lemma r_dW : v ≫ dW s = toUnit _ ≫ wr f := s.inr_desc _ _ _
@[reassoc] lemma l_sW (f : A ⟶ B) : sl.app A ≫ sW f = P.map f ≫ wl f := (sq A).inl_desc _ _ _
@[reassoc] lemma r_sW (f : A ⟶ B) : sr.app A ≫ sW f = toUnit _ ≫ wr f := (sq A).inr_desc _ _ _
attribute [irreducible] dW sW

lemma exists_mapW {A' B' C' D' : GSp} {f' : A' ⟶ B'} {g' : A' ⟶ C'} {u' : B' ⟶ D'} {v' : C' ⟶ D'} (s' : IsPushout f' g' u' v') {a b c d}
    (h₁ : f ≫ b = a ≫ f') (h₃ : u ≫ d = b ≫ u') (h₄ : v ≫ d = c ≫ v') : ∃ w, dW s ≫ w = d ≫ dW s' ∧ sW f ≫ w = RelativeSuspension.map a ≫ sW f' := by
  obtain ⟨w, l, r⟩ := (isPushout_mappingCone f).exists_desc (P.map b ≫ wl f') (wr f') (by
    rw [Category.assoc, ιP_nat_assoc, reassoc_of% h₁]; exact a ≫= (isPushout_mappingCone f').w)
  refine ⟨w, s.hom_ext ?_ ?_, (sq A).hom_ext ?_ ?_⟩
  · rw [l_dW_assoc, l, reassoc_of% h₃, l_dW, ιP_nat_assoc]
  · rw [r_dW_assoc, r, reassoc_of% h₄, r_dW]; rfl
  · rw [l_sW_assoc, l, ← sl.naturality_assoc, l_sW, reassoc_of% map_sq P h₁]
  · rw [r_sW_assoc, r, ← sr.naturality_assoc, r_sW]; rfl

variable [Mono f] {F : GSp ⥤ ModuleCat.{0} R}

lemma Homol.delta_pushoutToCone (M : Homol F) (x) : M.δ (isPushout_mappingCone f) (F.map (dW s) x) = M.δ s x :=
  (M.nat s (isPushout_mappingCone f) (a := 𝟙 A) rfl rfl (l_dW s) (r_dW s) x).symm.trans (mid _ _)

variable (f) in
lemma Homol.delta_suspensionToCone (M : Homol F) (x) : M.δ (isPushout_mappingCone f) (F.map (sW f) x) = M.δ (sq A) x :=
  (M.nat (sq A) (isPushout_mappingCone f) (a := 𝟙 A) (ιP_nat f) rfl (l_sW f) (r_sW f) x).symm.trans (mid _ _)

lemma Homol.boundary_suspension_naturality (M : Homol F) (g : A ⟶ C) (x) : M.F'.map g (M.δ (sq A) x) = M.δ (sq C) (F.map (RelativeSuspension.map g) x) :=
  M.nat (sq A) (sq C) (ιP.naturality g).symm (ε.naturality g).symm (sl.naturality g).symm (sr.naturality g).symm x

namespace Approx
variable {G : ℕ → GSp ⥤ ModuleCat.{0} R} (a : Approx G F) (M : ∀ N, Homol (G N))

lemma of_δ {N w} (h : (M N).δ s w = 0) : ∃ y z, F.map u y + F.map v z = (a.ι N).app D w := by
  obtain ⟨y, z, rfl⟩ := ((M N).exact₃ s w).1 h
  exact ⟨(a.ι N).app _ y, (a.ι N).app _ z, by rw [map_add, NatTrans.naturality_apply, NatTrans.naturality_apply]⟩

lemma zero_of_δ (hB : ∀ x : F.obj B, x = 0) (hC : ∀ x : F.obj C, x = 0) {N w} (h : (M N).δ s w = 0) : (a.ι N).app D w = 0 := by
  obtain ⟨y, z, e⟩ := a.of_δ s M h
  rw [← e, hB y, hC z, map_zero, map_zero, add_zero]

include s a M

lemma exact₂ (y z) (h : F.map u y = F.map v z) : ∃ x, F.map f x = y ∧ F.map g x = z := by
  obtain ⟨N, h₁, h₂, h₃, h₄⟩ := ((a.ι_rep y).and <| (a.ι_rep z).and <| (a.rep_map u y).and (a.rep_map v z)).exists
  obtain ⟨x, e, e'⟩ := (M N).exact₂ s (a.rep N y) (a.rep N z) (by rw [h₃, h₄, h])
  exact ⟨(a.ι N).app _ x, by rw [← NatTrans.naturality_apply, e, h₁], by rw [← NatTrans.naturality_apply, e', h₂]⟩

lemma isIso_split [IsSplitMono f] (hA : ∀ x : F.obj A, x = 0) (hC : ∀ x : F.obj C, x = 0) : IsIso (F.map u) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl, -⟩ := a.exact₂ s M y 0 (by rw [hy, map_zero])
    rw [hA x, map_zero]
  · obtain ⟨N, h⟩ := (a.ι_rep w).exists
    obtain ⟨y, z, e⟩ := a.of_δ s M (w := a.rep N w) ((ModuleCat.mono_iff_injective ((M N).F'.map f)).1 inferInstance
      ((((M N).exact₁ s _).2 ⟨_, rfl⟩).1.trans (map_zero _).symm))
    exact ⟨y, by rwa [h, hC z, map_zero, add_zero] at e⟩

variable (hP : ∀ X (x : F.obj (P.obj X)), x = 0) (h1 : ∀ x : F.obj (𝟙_ GSp), x = 0)
include hP h1

lemma exact₃ (w) : F.map (dW s) w = 0 ↔ ∃ y z, F.map u y + F.map v z = w := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨N, h₁, h₂, h₃⟩ := ((a.ι_rep w).and <| (a.rep_map (dW s) w).and (a.rep_zero (W f))).exists
    exact h₁ ▸ a.of_δ s M (w := a.rep N w) (by rw [← Homol.delta_pushoutToCone, h₂, h, h₃, map_zero])
  · rintro ⟨y, z, rfl⟩
    rw [map_add, mm, mm, l_dW, r_dW, ← mm, ← mm, hP B (F.map _ y), h1 (F.map _ z), map_zero, map_zero, add_zero]

lemma exact₁ (hb : ∀ X (x : F.obj (base.obj X)), x = 0) (y) :
    F.map (RelativeSuspension.map f) y = 0 ∧ F.map (RelativeSuspension.map g) y = 0 ↔ ∃ w, F.map (dW s) w = F.map (sW f) y := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have k {C} {g : A ⟶ C} (h : F.map (RelativeSuspension.map g) y = 0) : ∀ᶠ N in Filter.atTop, (M N).F'.map g ((M N).δ (sq A) (a.rep N y)) = 0 := by
      filter_upwards [a.rep_map (RelativeSuspension.map g) y, a.rep_zero (RelativeSuspension.obj C)] with N h₁ h₂
      rw [Homol.boundary_suspension_naturality, h₁, h, h₂, map_zero]
    obtain ⟨N, h₁, h₂⟩ := ((a.ι_rep y).and ((k h.1).and (k h.2))).exists
    obtain ⟨w, hw⟩ := ((M N).exact₁ s _).1 h₂
    have := a.zero_of_δ (isPushout_mappingCone f) M (hP B) h1 (w := (G N).map (dW s) w - (G N).map (sW f) (a.rep N y))
      (by rw [map_sub, Homol.delta_pushoutToCone, Homol.delta_suspensionToCone, hw, sub_self])
    rw [map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply, h₁, sub_eq_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨N, h₁, h₂, h₃⟩ := ((a.ι_rep y).and <| (a.rep_map (dW s) w).and (a.rep_map (sW f) y)).exists
    have k {C} {g : A ⟶ C} (h : (M N).F'.map g ((M N).δ (sq A) (a.rep N y)) = 0) : F.map (RelativeSuspension.map g) y = 0 := by
      rw [Homol.boundary_suspension_naturality] at h
      rw [← a.zero_of_δ (sq C) M (hP C) (hb C) h, NatTrans.naturality_apply, h₁]
    refine (((M N).exact₁ s _).2 ⟨a.rep N w, ?_⟩).imp k k
    rw [← Homol.delta_pushoutToCone s, h₂, h, ← h₃, Homol.delta_suspensionToCone]

end Approx
end ArtinAllFields.GammaSpaceModel.StableRange
