import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.HornFilling
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace Moore
variable {G G' : SimplicialGroup}

theorem lift_mono {X Y A B : SSet.{0}} {f : X ⟶ Y} (h : ∀ n, HasLiftingProperty (SSet.boundary.{0} n).ι f) (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i f := by
  have : SSet.modelCategoryQuillen.I.rlp f := by rintro _ _ _ ⟨n⟩; exact h n
  rw [← SSet.rlp_monomorphisms] at this
  exact this i ‹_›

theorem exists_section {X Y : SSet.{0}} {f : X ⟶ Y} (h : ∀ n, HasLiftingProperty (SSet.boundary.{0} n).ι f) : ∃ s, s ≫ f = 𝟙 Y := by
  have := lift_mono h (⊥ : Y.Subcomplex).ι
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι f (𝟙 Y) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

def triv (G : SimplicialGroup) : G ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ θ := GrpCat.ext fun _ => (map_one (G.map θ).hom).symm

lemma kerFill_triv {n : ℕ} (A : (Δ[n] : SSet.{0}).Subcomplex) :
    KerFill (triv G) A ↔ ∀ x : A.toSSet ⟶ SimplicialGroup.toSSet.obj G, ∃ y, A.ι ≫ y = x := by
  refine ⟨fun h x => ?_, fun h φ _ => ?_⟩
  · obtain ⟨y, -, e⟩ := h (Maps.ofHom x fun _ _ h => h.elim) rfl
    exact ⟨SSet.yonedaEquiv.symm y, congrArg Maps.toHom e⟩
  · obtain ⟨y, e⟩ := h (Maps.toHom φ)
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective y
    exact ⟨y, rfl, Maps.ext fun k b => congrArg (fun t => t.app k b) e⟩

instance kanComplex (G : SimplicialGroup) : SSet.KanComplex (SimplicialGroup.toSSet.obj G) := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  obtain ⟨y, hy⟩ := (kerFill_triv _).1 (kerFill_horn (triv G) i) hf.desc
  exact ⟨y, fun j hj => by rw [← hf.ι_desc j hj, ← hy, SSet.horn.ι_ι_assoc]⟩

theorem lift_horn (f : G ⟶ G') (hf : ∀ n, Function.Surjective (f.app n)) (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty (SSet.horn.{0} (n + 1) i).ι (SimplicialGroup.toSSet.map f) := (lift_iff f _ (hf _)).2 (kerFill_horn f i)

theorem lift_boundary_iff (f : G ⟶ G') : (∀ n, HasLiftingProperty (SSet.boundary.{0} n).ι (SimplicialGroup.toSSet.map f)) ↔
    (∀ n, Function.Surjective (f.app n)) ∧ ∀ n, KerExactAt f n := by
  refine ⟨fun h => ?_, fun h n => (lift_iff f _ (h.1 _)).2 ?_⟩
  · obtain ⟨s, hs⟩ := exists_section h
    have hf n : Function.Surjective (f.app n) := fun y => ⟨s.app n y, congrArg (fun t => t.app n y) hs⟩
    exact ⟨hf, fun n => (kerFill_succ f).1 ((lift_iff f _ (hf _)).1 (h _))⟩
  · cases n
    exacts [kerFill_zero f, (kerFill_succ f).2 (h.2 _)]

theorem fill_zero (G : SimplicialGroup) : Fill (SimplicialGroup.toSSet.obj G) 0 := fun _ => ⟨Maps.toHom (1 : Maps ⊥ G), SSet.boundary.hom_ext₀⟩

theorem fill_succ_iff (G : SimplicialGroup) (n : ℕ) : Fill (SimplicialGroup.toSSet.obj G) (n + 1) ↔ ExactAt G n :=
  (kerFill_triv _).symm.trans ((kerFill_succ _).trans
    ⟨fun h x hx => (h x rfl hx).imp fun _ => And.right, fun h x _ hx => (h x hx).imp fun _ h => ⟨rfl, h⟩⟩)

theorem quasiIso_of_lift (R : Type) [CommRing R] {X Y : SSet.{0}} {f : X ⟶ Y} (h : ∀ n, HasLiftingProperty (SSet.boundary.{0} n).ι f) :
    QuasiIso ((each _ (ModuleCat.free R) ⋙ alternatingFaceMapComplex _).map f) := by
  obtain ⟨s, hs⟩ := exists_section h
  let i : X ⊗ (Functor.const _).obj (Fin 2) ⟶ X ⊗ Δ[1] :=
    { app k := ↾fun x => (x.1, SSet.stdSimplex.const 1 x.2 k), naturality _ _ _ := rfl }
  let a : X ⊗ (Functor.const _).obj (Fin 2) ⟶ X :=
    { app k := ↾fun x => (![f ≫ s, 𝟙 X] x.2).app k x.1
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom ((![f ≫ s, 𝟙 X] x.2).naturality θ) x.1 }
  have hm k : Mono (i.app k) := (mono_iff_injective _).2 fun x y e =>
    Prod.ext (congrArg Prod.fst e :) (congrArg (fun t => SSet.stdSimplex.asOrderHom t.2 0) e :)
  have := NatTrans.mono_of_mono_app i
  have := lift_mono h i
  have hb (b : Fin 2) : ![f ≫ s, 𝟙 X] b ≫ f = f := by fin_cases b <;> simp [hs]
  have sq : CommSq a i f (CartesianMonoidalCategory.fst _ _ ≫ f) :=
    ⟨by ext k x; exact congrArg (fun t => t.app k x.1) (hb x.2)⟩
  have H : SSet.Homotopy (f ≫ s) (𝟙 X) :=
    { h := sq.lift
      h₀ := by ext k x; exact congrArg (fun t => t.app k (x, (0 : Fin 2))) sq.fac_left
      h₁ := by ext k x; exact congrArg (fun t => t.app k (x, (1 : Fin 2))) sq.fac_left
      rel := by ext k x; exact x.1.2.elim }
  let F := each _ (ModuleCat.free R) ⋙ alternatingFaceMapComplex _
  have H' : _root_.Homotopy (F.map (f ≫ s)) (F.map (𝟙 X)) := (H.toSimplicialObjectHomotopy.whiskerRight (ModuleCat.free R)).toChainHomotopy
  let e : _root_.HomotopyEquiv (F.obj X) (F.obj Y) :=
    ⟨F.map f, F.map s, by rwa [F.map_comp, F.map_id] at H', .ofEq (by rw [← F.map_comp, hs, F.map_id])⟩
  exact e.quasiIso_hom

end Moore
end ArtinAllFields.GammaSpaceModel
