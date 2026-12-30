import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.TheoryDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.Main
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.Stabilization
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.PuppeMayerVietoris
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

variable {p : ℕ} [Fact p.Prime] {h : Tr.HomologyTheory p} (E : StabilizedHomology h) {X Y : GSp}

namespace StabilizedHomology

lemma isIso_reduced {f : X ⟶ Y} (hf : IsEqv (ZMod p) f) (hX : Reduced X) (hY : Reduced Y) (i) : IsIso ((E.H i).map f) :=
  E.isIso_of_range (fun c X Y f => IsEqv (ZMod p) f ∧ Reduced X ∧ Reduced Y ∧ AddBelow (ZMod p) c X ∧ AddBelow (ZMod p) c Y)
    (fun ⟨a, b, c, d, e⟩ => ⟨isEqv_T _ a, reduced_T b, reduced_T c, d.shift 1, e.shift 1⟩)
    (fun ⟨a, b, c, d, e⟩ _ => isIso_level _ a b c d e) (c := 0) ⟨hf, hX, hY, addBelow_zero _ _, addBelow_zero _ _⟩ i

lemma isIso (i) {f : X ⟶ Y} (hf : IsEqv (ZMod p) f) : IsIso ((E.H i).map f) := by
  obtain ⟨G, ⟨a, M⟩⟩ := E.approx i
  have z {X : GSp} (e : retractionToEmptyLevel X = 𝟙 _) (x : (E.H i).obj X) : x = 0 := by rw [← E.map_nul_eq_zero i X x, e, mid]
  have h₁ (X : GSp) := a.isIso_split (collapse.isPushout (β X)) M (z rfl) (z rfl)
  have h₂ (X : GSp) := (isEqv_iff_isIso _ _).1 (collapse.isEqv_π (ZMod p) (β X) (acyclic_base _ X))
  have h₃ (X : GSp) := collapse.reduced (β X) fun n x => ⟨x, Formal.null_nil _ x⟩
  obtain ⟨g, w⟩ : ∃ g, collapse.π (β X) ≫ g = f ≫ collapse.π (β Y) := ⟨_, collapse.π_map _ (Arrow.homMk' _ _ (β_nat f).symm)⟩
  refine (isIso_square (map_sq (E.H i) w) (h₁ X) (h₁ Y)).1 (E.isIso_reduced ?_ (h₃ X) (h₃ Y) i)
  rw [isEqv_iff_isIso] at hf ⊢
  exact fun j => (isIso_square (map_sq _ w) (h₂ X j) (h₂ Y j)).2 (hf j)

lemma eq_zero {i} (hX : Acyclic (ZMod p) X) (x : (E.H i).obj X) : x = 0 := by
  have := E.isIso i (f := retractionToEmptyLevel X) ((isEqv_iff_isIso _ _).2 fun j => (hX j).isIso (hX j) _)
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((E.H i).map (retractionToEmptyLevel X))).2 x
  exact E.map_nul_eq_zero i X x

lemma susp_iso (i) : ∃ e : ∀ X, (E.H (i + 1)).obj (RelativeSuspension.obj X) ⟶ (E.H i).obj X, (∀ X, Function.Bijective (e X)) ∧
    ∀ X Y (f : X ⟶ Y) x, (E.H i).map f (e X x) = e Y ((E.H (i + 1)).map (RelativeSuspension.map f) x) := by
  have (X : GSp) := (ConcreteCategory.isIso_iff_bijective _).2 (E.θ_bij i X)
  have (X : GSp) := E.isIso (i + 1) (isEquivalence_suspension_toCircleSmash _ X)
  refine ⟨fun X => (E.H _).map (toT.app X) ≫ inv (E.θ i X), fun X => ConcreteCategory.bijective_of_isIso _, fun X Y f x => (E.θ_bij i Y).1 ?_⟩
  rw [E.θ_nat, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, IsIso.inv_hom_id_apply, IsIso.inv_hom_id_apply, mm, mm, toT.naturality]

theorem exists_theory : ∃ S : StableTheory p, S.H = E.H := by
  choose e he nat using E.susp_iso
  choose G a using E.approx
  have M (i) := (a i).some.2
  replace a (i) := (a i).some.1
  have hP {i} (X) := E.eq_zero (i := i) (acyclic_P _ X)
  have hb {i} (X) := E.eq_zero (i := i) (acyclic_base _ X)
  have h1 {i} := E.eq_zero (i := i) (acyclic_point _)
  have iso (i) {A B : GSp} (f : A ⟶ B) [Mono f] : IsIso ((E.H i).map (sW f)) := E.isIso i <|
    isEqv_glue _ (sq A) (isPushout_mappingCone f) inferInstance (mono_comp f (ιP.app B)) (l_sW f) (r_sW f) (ιP_nat f) rfl (acyclic_P _ A) (acyclic_base _ A)
      (acyclic_P _ B) (acyclic_point _)
  obtain ⟨δ, hδ⟩ : ∃ δ : ∀ {A B C D : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f], IsPushout f g u v →
      ∀ i, (E.H (i + 1)).obj D ⟶ (E.H i).obj A, ∀ {A B C D : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f]
      (s : IsPushout f g u v) i w y, δ s i w = e i A y ↔ (E.H _).map (dW s) w = (E.H _).map (sW f) y := by
    refine ⟨fun {A _ _ _ f} _ _ _ _ s i => (E.H _).map (dW s) ≫ inv ((E.H _).map (sW f)) ≫ e i A, fun {A _ _ _ f} _ _ _ _ s i w y => ?_⟩
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, (he i A).1.eq_iff,
      ← (ConcreteCategory.bijective_of_isIso ((E.H (i + 1)).map (sW f))).1.eq_iff, IsIso.inv_hom_id_apply]
  refine ⟨⟨E.H, E.finitary, E.torsion, fun i _ hX => subsingleton_of_forall_eq 0 (E.eq_zero hX), fun i _ _ _ => E.isIso i, δ, ?_, ?_,
    fun s i => (a i).exact₂ s (M i), ?_⟩, rfl⟩
  · intro A B C D A' B' C' D' f g u v _ s f' g' u' v' _ s' a b c d h₁ _ h₃ h₄ i
    obtain ⟨m, m₁, m₂⟩ := exists_mapW s s' h₁ h₃ h₄
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    obtain ⟨y, hy⟩ := (he i A).2 (δ s i w)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← hy, nat, eq_comm, hδ, mm, mm, ← m₁, ← m₂, ← mm, ← mm, (hδ s i w y).1 hy.symm]
  · intro A B C D f g u v _ s i x
    obtain ⟨y, rfl⟩ := (he i A).2 x
    simp only [hδ, nat, map_eq_zero_iff _ (he i _).1]
    exact (a _).exact₁ s (M _) hP h1 hb y
  · intro A B C D f g u v _ s i w
    have := hδ s i w 0
    rw [map_zero, map_zero] at this
    exact this.trans ((a _).exact₃ s (M _) hP h1 w)

end StabilizedHomology
end ArtinAllFields.GammaSpaceModel.StableRange
