import Gln.ArtinConjecture.AllFields.GammaSpaces.EilenbergMacLane.DerivedAdjunction
import Gln.ArtinConjecture.AllFields.GammaSpaces.EilenbergMacLane.SimplicialHomotopyEquivalence
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.Fractions
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.DerivedAdjunctionRoofs

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

lemma isEquivalence_pack (R : Type) [CommRing R] : (pack R I (.down ℕ)).IsEquivalence where
  faithful := ⟨fun h => NatTrans.ext (funext fun i => HomologicalComplex.hom_ext _ _ fun n => congrArg (fun u => (u.f n).app i) h)⟩
  full := ⟨fun u => ⟨⟨fun i => ⟨fun n => (u.f n).app i, fun a b _ => congr_app (u.comm a b) i⟩,
    fun _ _ t => HomologicalComplex.hom_ext _ _ fun n => (u.f n).naturality t⟩, rfl⟩⟩
  essSurj := ⟨fun K => ⟨K.asFunctor, ⟨Iso.refl _⟩⟩⟩

theorem isLocalization_toDerived (ℋ : Type*) [Category* ℋ] (R : Type) [CommRing R] : IsLoc ℋ (toD R I) := by
  obtain ⟨N, j, _, hj, -⟩ := doldKan (ModuleCat.{0} R)
  have := isEquivalence_pack (I := I) R
  have h : IsLoc ℋ (complexToDerived R I) := (isLoc_der ℋ _).equiv (pack R I _)
  let α := Functor.whiskerRight ((Functor.whiskeringRight I _ _).map j) (complexToDerived R I)
  have : IsIso α := (NatTrans.isIso_iff_isIso_app _).2 fun X => (isIso_complexToDerived_iff R I _).2 fun i => hj (X.obj i)
  exact ((h.equiv (each I N)).of_iso (asIso α) :)

theorem isEqv_map_of_quasiIso {k : Type} [Field k] (R : Type) [CommRing R] {X Y : SimplicialObject (ModuleCat.{0} k)} (f : X ⟶ Y)
    (hf : QuasiIso ((alternatingFaceMapComplex _).map f)) : IsEqv R ((sem k).map f) := by
  obtain ⟨g, ⟨a⟩, ⟨b⟩⟩ := exists_sHtpy f hf
  have h {X Y : SimplicialObject (ModuleCat.{0} k)} {f : X ⟶ Y} {g} (a : SimplicialObjectHomotopy (𝟙 _) (f ≫ g)) (i) :
      (H R i).map ((sem k).map f) ≫ (H R i).map ((sem k).map g) = 𝟙 _ := by
    have : (H R i).map ((sem k).map (𝟙 _)) = (H R i).map ((sem k).map (f ≫ g)) := (a.whisker (GammaSpaceModel.em k)).H_eq R i
    simpa only [Functor.map_comp, CategoryTheory.Functor.map_id] using this.symm
  exact (isEqv_iff_isIso R _).2 fun i => ⟨_, h a i, h b i⟩

theorem bijective' {𝒢 𝒮 𝒟 ℋ : Type*} [Category* 𝒢] [Category* 𝒮] [Category* 𝒟] [Category* ℋ] {l : 𝒢 ⥤ 𝒮} {r : 𝒮 ⥤ 𝒢} (adj : l ⊣ r)
    {L : (I ⥤ 𝒢) ⥤ ℋ} {T : (I ⥤ 𝒮) ⥤ 𝒟} (hL : Roofs L) (hT : IsLoc ℋ T) {Q : 𝒢 ⥤ 𝒢} (e : Q ⟶ 𝟭 _) {F : ℋ ⥤ 𝒟} (c : L ⋙ F ≅ each I (Q ⋙ l) ⋙ T)
    (W : MorphismProperty 𝒢) (V : MorphismProperty 𝒮) (hW : ∀ {X Y : I ⥤ 𝒢} (f : X ⟶ Y), (∀ i, W (NatTrans.app f i)) → IsIso (L.map f))
    (hV : ∀ {X Y} (f : X ⟶ Y), IsIso (T.map f) ↔ ∀ i, V (f.app i)) (hr : ∀ {X Y} (f : X ⟶ Y), V f → W (r.map f)) (he : ∀ X, W (e.app X))
    (flat : ∀ X, V ((Functor.whiskerRight e l).app (Q.obj X))) (X) (N : I ⥤ 𝒮) : Function.Bijective fun f : L.obj X ⟶ L.obj (N ⋙ r) =>
      conjMap c f ≫ T.map (X := (N ⋙ r) ⋙ Q ⋙ l) (Y := N) (Functor.whiskerLeft N (Functor.whiskerLeft r (Functor.whiskerRight e l) ≫ adj.counit)) :=
  have h {G : (I ⥤ 𝒢) ⥤ 𝒟} (c : L ⋙ F ≅ G) {X Y Z} (f : L.obj X ⟶ L.obj Y) (g : _ ⟶ L.obj Z) : conjMap c (f ≫ g) = conjMap c f ≫ conjMap c g := by
    simp [conjMap]
  have H := bijective (adj.whiskerRight I) hL hT (fun _ _ f h => hW _ fun i => hr _ ((hV f).1 h i)) (each I Q) (fun X => Functor.whiskerLeft X e)
    (fun f => NatTrans.ext (funext fun i => e.naturality (f.app i))) (fun _ => hW _ fun _ => he _) (fun _ => (hV _).2 fun _ => flat _) (conjMap c)
    (NatIso.naturality_1 c) (h c) X N
  have k : (adj.whiskerRight I).counit.app N = Functor.whiskerLeft N adj.counit := by ext; simp
  by rw [k] at H; exact H

theorem bijective_em (adj : lin (ZMod p) ⊣ GammaSpaceModel.em (ZMod p)) (X : I ⥤ GSp) (N : I ⥤ SimplicialObject (ModuleCat.{0} (ZMod p))) :
    Function.Bijective fun f : (toHo p I).obj X ⟶ (toHo p I).obj (N ⋙ sem _) =>
      chMap f ≫ (toD (ZMod p) I).map (X := (N ⋙ sem _) ⋙ stableSimplicialChains _) (Y := N)
        (Functor.whiskerLeft N (Functor.whiskerLeft (sem _) (resolvedToUnderivedChains _) ≫ (adj.whiskerRight SimplexCategoryᵒᵖ).counit)) := by
  have hL : Roofs (toHo p I) := fun _ _ φ => let ⟨Z, f, s, _, h, w⟩ := exists_roof φ; ⟨Z, f, s, (stableHomologyEquivalences p I).Q_inverts s h, w⟩
  have := bijective' (adj.whiskerRight SimplexCategoryᵒᵖ) hL (isLocalization_toDerived _ (ZMod p)) flatResolutionEval (homotopyChainsFac p I) (fun _ _ f => IsEqv (ZMod p) f)
    (fun _ _ f => QuasiIso ((alternatingFaceMapComplex _).map f)) (fun f h => (stableHomologyEquivalences p I).Q_inverts f h)
    (fun f => isIso_complexToDerived_iff _ I (Functor.whiskerRight f (alternatingFaceMapComplex _))) (isEqv_map_of_quasiIso (k := ZMod p) _)
    (isEqv_flatResolutionEval _) (fun X => quasiIso_resolvedToUnderivedChains _ (flat_flatResolution X)) X N
  exact this

end ArtinAllFields.GammaSpaceModel.DerivedAdjunctionRoofs
