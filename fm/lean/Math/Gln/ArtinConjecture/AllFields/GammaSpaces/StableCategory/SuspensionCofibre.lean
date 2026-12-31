import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace StableCategory

abbrev sm : SSet.{0} ⥤ GSp ⥤ GSp := cst ⋙ curriedTensor GSp
abbrev pt : GSp ⥤ GSp := (Functor.const _).obj (𝟙_ GSp)

def toPt (F : GSp ⥤ GSp) : F ⟶ pt := ⟨fun _ => CartesianMonoidalCategory.toUnit _, fun _ _ _ => CartesianMonoidalCategory.toUnit_unique _ _⟩

lemma comp_toPt {F G : GSp ⥤ GSp} (f : F ⟶ G) : f ≫ toPt G = toPt F :=
  NatTrans.ext (funext fun _ => CartesianMonoidalCategory.toUnit_unique _ _)

lemma smashPair_isPushout {A B : SSet.{0}} (i : A ⟶ B) : ∃ (π : _ ⟶ smashPair i) (b : _), IsPushout (sm.map i) (toPt _) π b :=
  ⟨⟨fun X => collapse.π (cst.map i ▷ X), fun X Y f =>
      (collapse.π_map (cst.map i ▷ X) (g := cst.map i ▷ Y) (Arrow.homMk (cst.obj A ◁ f) (cst.obj B ◁ f) rfl)).symm⟩,
    ⟨fun X => collapse.pt (cst.map i ▷ X), fun X Y f => (Category.id_comp _).trans
      (collapse.pt_map (cst.map i ▷ X) (g := cst.map i ▷ Y) (Arrow.homMk (cst.obj A ◁ f) (cst.obj B ◁ f) rfl)).symm⟩,
    .of_forall_isPushout_app fun X => collapse.isPushout (cst.map i ▷ X)⟩

variable (R : Type) [CommRing R]

lemma acyclic_unit : Acyclic R (𝟙_ GSp) := acyclic_cst R (𝟙_ _)

instance mono_smash_map_app {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (X : GSp) : Mono ((sm.map i).app X) := Formal.mono_cst_whisker i X

theorem exists_seq (n : ℕ) : ∃ (K : GSp ⥤ GSp) (k : susp n ⟶ K) (q : K ⟶ susp (n + 1)) (b : _), IsPushout k (toPt _) q b ∧
    ∀ X, Mono (k.app X) ∧ Acyclic R (K.obj X) := by
  obtain ⟨a, b, h⟩ := Formal.horn_pushout n
  have h : IsPushout (sm.map (SSet.boundary n).ι) (sm.map a) (sm.map b) (sm.map (SSet.Subcomplex.homOfLE (Formal.horn_le n))) :=
    .of_forall_isPushout_app fun X => h.map (cst ⋙ tensorRight X)
  obtain ⟨π, x, s⟩ := smashPair_isPushout (SSet.boundary n).ι
  obtain ⟨π', x', s'⟩ := smashPair_isPushout (SSet.boundary (n + 1)).ι
  rw [← comp_toPt (sm.map a)] at s
  obtain ⟨ρ, s⟩ : ∃ ρ, IsPushout (sm.map (SSet.Subcomplex.homOfLE (Formal.horn_le n))) (toPt _) ρ x := ⟨_, s.of_top' h⟩
  obtain ⟨K, u, k, t⟩ : ∃ (K : _) (u : _ ⟶ K) (k : _), IsPushout (sm.map (SSet.boundary (n + 1)).ι) ρ u k := ⟨_, _, _, .of_hasPushout _ _⟩
  rw [← comp_toPt ρ] at s'
  refine ⟨K, k, _, _, s'.of_top' t, fun X => ⟨Adhesive.mono_of_isPushout_of_mono_left (t.app X), fun i => ?_⟩⟩
  have t : IsPushout (sm.map (SSet.horn (n + 1) 0).ι) (toPt _) u (x ≫ k) := s.paste_horiz t
  have := (isEqv_iff_isIso R _).1 ((isEqv_pushout R (t.app X)).1.1 (Formal.isEqv_horn_ι R n X)) i
  have z : Acyclic R (pt.obj X) := acyclic_unit R
  exact (z i).of_iso (asIso ((H R i).map ((x ≫ k).app X))).symm

theorem exists_toSusp : ∃ η : 𝟭 GSp ⟶ susp 0, ∀ X, Mono (η.app X) ∧ IsEqv R (η.app X) := by
  obtain ⟨π, x, s⟩ := smashPair_isPushout (SSet.boundary 0).ι
  have e : 𝟭 GSp ≅ sm.obj Δ[0] := (leftUnitorNatIso GSp).symm ≪≫
    sm.mapIso (X := 𝟙_ _) (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀)
  refine ⟨e.hom ≫ π, fun X => ?_⟩
  have i : IsInitial ((sm.obj (SSet.boundary 0)).obj X) := by
    rw [SSet.boundary_zero]; exact SSet.Subcomplex.isInitialBot.isInitialObj (cst ⋙ tensorRight X) _
  have : Mono ((toPt (sm.obj (SSet.boundary 0))).app X) := by
    rw [SSet.boundary_zero]; exact (GSp.mono_iff _).2 fun _ _ y => False.elim y.1.2
  have := Adhesive.mono_of_isPushout_of_mono_right (s.app X)
  have z : Acyclic R (pt.obj X) := acyclic_unit R
  have h := (isEqv_pushout R (s.app X)).2.1 ((isEqv_iff_isIso R _).2 fun n => (i.isInitialObj (H R n) _).isZero.isIso (z n) _)
  refine ⟨mono_comp (e.hom.app X) (π.app X), (isEqv_iff_isIso R (e.hom.app X ≫ π.app X)).2 fun n => ?_⟩
  have := (isEqv_iff_isIso R _).1 h n
  rw [Functor.map_comp]; infer_instance

open HomologicalComplex in
lemma extend_exact {A ι ι' : Type*} [Category* A] [Abelian A] {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c') :
    PreservesLimitsOfShape WalkingCospan (e.extendFunctor A) ∧ PreservesColimitsOfShape WalkingSpan (e.extendFunctor A) := by
  suffices h : ∀ n, PreservesLimitsOfShape WalkingCospan (e.extendFunctor A ⋙ eval _ _ n) ∧
      PreservesColimitsOfShape WalkingSpan (e.extendFunctor A ⋙ eval _ _ n) from
    ⟨preservesLimitsOfShape_of_eval _ fun n => (h n).1, preservesColimitsOfShape_of_eval _ fun n => (h n).2⟩
  intro n
  by_cases h : ∃ m, e.f m = n
  · obtain ⟨m, h⟩ := h
    have u : e.extendFunctor A ⋙ eval _ _ n ≅ eval _ _ m :=
      NatIso.ofComponents (fun K => K.extendXIso e h) fun f => by simp [extendMap_f f e h]
    exact ⟨preservesLimitsOfShape_of_natIso u.symm, preservesColimitsOfShape_of_natIso u.symm⟩
  · have z : IsZero (e.extendFunctor A ⋙ eval _ _ n) := Functor.isZero _ fun K => K.isZero_extend_X e n (not_exists.1 h)
    exact ⟨Functor.preservesLimitsOfShape_of_isZero _ z _, Functor.preservesColimitsOfShape_of_isZero _ z _⟩

open HomologicalComplex in
lemma pack_exact (I : Type) [SmallCategory I] {ι : Type} (c : ComplexShape ι) :
    PreservesLimitsOfShape WalkingCospan (pack R I c) ∧ PreservesColimitsOfShape WalkingSpan (pack R I c) :=
  ⟨preservesLimitsOfShape_of_eval _ fun n => inferInstanceAs (PreservesLimitsOfShape _ (each I (eval (ModuleCat.{0} R) c n))),
    preservesColimitsOfShape_of_eval _ fun n => inferInstanceAs (PreservesColimitsOfShape _ (each I (eval (ModuleCat.{0} R) c n)))⟩

end StableCategory
end ArtinAllFields.GammaSpaceModel
