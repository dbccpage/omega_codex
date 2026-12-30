import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Prolongation
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Existence
open CategoryTheory Limits Pretriangulated Triangulated AlgebraicTopology Simplicial Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower

section
variable {R : Type} [CommRing R] (adj : lin R ⊣ em R)

def emAug : (em R ⋙ bar ⋙ underivedChains R).flip ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (𝟭 (ModuleCat.{0} R)) where
  app n :=
    { app V := (adj.homEquiv _ _).symm (barEval ((em R).obj V) n)
      naturality _ _ f := (adj.homEquiv_naturality_left_symm _ _).symm.trans
        ((congrArg (adj.homEquiv _ _).symm (bar_map_eval ((em R).map f) n)).trans (adj.homEquiv_naturality_right_symm _ _)) }
  naturality _ _ θ := NatTrans.ext <| funext fun V => (adj.homEquiv_naturality_left_symm _ _).symm.trans
    ((congrArg (adj.homEquiv _ _).symm (barMap_eval ((em R).obj V) θ)).trans (Category.comp_id _).symm)

lemma epi_barEval (X : GammaSet₂) (n : SimplexCategoryᵒᵖ) : Epi (barEval X n) := by
  have (K : FinPt) : Epi ((barEval X n).app K) := (epi_iff_surjective _).2 fun x => by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin K
    let u : K ⟶ .of (Fin m) := FinPt.hom fun k => some (e k)
    let v : .of (Fin m) ⟶ K := FinPt.hom fun k => some (e.symm k)
    have : u ≫ v = 𝟙 K := FinPt.hom_ext fun k => congrArg some (e.symm_apply_apply k)
    refine ⟨⟨(Functor.const _).obj (show Gam from m), X.map u x, v⟩, ?_⟩
    change (X.map u ≫ X.map (𝟙 _) ≫ X.map v) x = x
    rw [← X.map_comp, ← X.map_comp, Category.id_comp, this, X.map_id]; rfl
  exact NatTrans.epi_of_epi_app _

lemma epi_emAug (n : SimplexCategoryᵒᵖ) : Epi ((emAug adj).app n) := by
  have : (em R).Faithful := ⟨fun {V W} f g h => by
    ext v
    have : Finsupp.mapRange f (map_zero _) (Finsupp.single () v) = Finsupp.mapRange g (map_zero _) (Finsupp.single () v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h .one) (Finsupp.single () v)
    simpa using DFunLike.congr_fun this ()⟩
  have := adj.isLeftAdjoint
  have := epi_barEval
  have (V : ModuleCat.{0} R) : Epi (((emAug adj).app n).app V) :=
    epi_comp' (f := (lin R).map (barEval ((em R).obj V) n)) inferInstance (adj.counit_epi_of_R_faithful V)
  exact NatTrans.epi_of_epi_app _

def diagonalComp {C E : Type*} [Category* C] [Category* E] (L : C ⥤ E) :
    each SimplexCategoryᵒᵖ (each SimplexCategoryᵒᵖ L) ⋙ diagonal E ≅ diagonal C ⋙ each SimplexCategoryᵒᵖ L :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans ((L.map_comp _ _).symm.trans (Category.id_comp _).symm))
    fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
end

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

def discreteResolutionIso : disc ⋙ flatResolution ≅ bar :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl) fun _ => rfl

lemma fib_em (adj : lin (ZMod p) ⊣ em (ZMod p)) (N : I ⥤ SimplicialObject (ModuleCat.{0} (ZMod p))) :
    Fib DerivedCategory.TStructure.t ((toD (ZMod p) I).map (X := (N ⋙ sem _) ⋙ stableSimplicialChains _) (Y := N)
      (Functor.whiskerLeft N (Functor.whiskerLeft (sem _) (resolvedToUnderivedChains _) ≫ (adj.whiskerRight SimplexCategoryᵒᵖ).counit)))
        ((toD (ZMod p) I).obj N) 1 := by
  have key := (isExact_prolongation_comp_toD N).fib_simplicial (fun f hf => (isIso_complexToDerived_iff _ _ _).2 fun i =>
    quasiIso_diagonal _ (Functor.whiskerLeft (N.obj i) ((flipFunctor _ _ _).map f)) fun n => quasiIso_flip f hf _)
    (emAug adj) (epi_emAug adj) mono_of_epi_id fun i => by
      obtain ⟨a, ha, ⟨e⟩⟩ := exists_steenrod p i
      exact ⟨a, ha, ⟨(homologyAsFunctor _ i).symm ≪≫ Functor.isoWhiskerRight (altFlip _) _ ≪≫
        Functor.isoWhiskerLeft (em (ZMod p)) (Functor.isoWhiskerRight discreteResolutionIso.symm
          (underivedChains (ZMod p) ⋙ alternatingFaceMapComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ i)) ≪≫ e⟩⟩
  let e : (simplicialProlongation N).obj (em (ZMod p) ⋙ bar ⋙ underivedChains (ZMod p)).flip ≅ (N ⋙ sem _) ⋙ stableSimplicialChains (ZMod p) :=
    Functor.isoWhiskerLeft (N ⋙ sem _ ⋙ each _ bar) (diagonalComp (lin (ZMod p)))
  let m : (simplicialProlongation N).obj ((Functor.const _).obj (𝟭 _)) ≅ N := Iso.refl N
  refine key.iso ((toD _ I).mapIso e) ((toD _ I).mapIso m) ((toD _ I).mapIso m) ?_
  refine ((toD _ I).map_comp _ _).symm.trans ((congrArg (toD _ I).map ?_).trans ((toD _ I).map_comp _ _))
  exact NatTrans.ext (funext fun i => NatTrans.ext (funext fun n => rfl))

variable (S : Stab p I)

lemma exists_chIso : ∃ e : ∀ X, S.ch.obj (S.ι.obj ((toHo p I).obj X)) ≅ (chD (ZMod p) I).obj X,
    ∀ {X Y} (f : (toHo p I).obj X ⟶ (toHo p I).obj Y), S.ch.map (S.ι.map f) ≫ (e Y).hom = (e X).hom ≫ chMap f := by
  have {A B C E : Type 1} [Category.{1} A] [Category.{1} B] [Category.{1} C] [Category.{1} E] {L : A ⥤ B} {F : B ⥤ C} {G : A ⥤ C}
      {ι : B ⥤ E} {c : E ⥤ C} (u : L ⋙ F ≅ G) (v : ι ⋙ c ≅ F) : ∃ e : ∀ X, c.obj (ι.obj (L.obj X)) ≅ G.obj X,
      ∀ {X Y} (f : L.obj X ⟶ L.obj Y), c.map (ι.map f) ≫ (e Y).hom = (e X).hom ≫ conjMap u f :=
    ⟨fun X => v.app _ ≪≫ u.app X, fun f => by simpa [conjMap] using v.hom.naturality_assoc f (u.hom.app _)⟩
  exact this (homotopyChainsFac p I) S.chIso

lemma isLE_ι (X : I ⥤ GSp) : (S.ch.obj (S.ι.obj ((toHo p I).obj X))).IsLE 0 := (S.connective _).2 ⟨X, ⟨Iso.refl _⟩⟩

theorem frame : Frame DerivedCategory.TStructure.t S.ch where
  prod A h := S.family A 0 h
  em M hM := by
    obtain ⟨N, ⟨m⟩⟩ := exists_toDerived_obj_iso M
    obtain ⟨adj, -⟩ := exists_linAdj (ZMod p)
    obtain ⟨e, he⟩ := exists_chIso S
    obtain ⟨E, ε, hf, hb⟩ : ∃ (E : I ⥤ GSp) (ε : (chD (ZMod p) I).obj E ⟶ (toD _ I).obj N),
        Fib DerivedCategory.TStructure.t ε ((toD _ I).obj N) 1 ∧
          ∀ X, Function.Bijective fun f : (toHo p I).obj X ⟶ (toHo p I).obj E => chMap f ≫ ε :=
      ⟨N ⋙ sem _, _, fib_em adj N, fun X => bijective_em adj X N⟩
    refine ⟨_, (e E).hom ≫ ε ≫ m.hom, hf.iso (e E).symm m m (by simp), fun z hz => ?_⟩
    obtain ⟨X, ⟨u : S.ι.obj ((toHo p I).obj X) ≅ z⟩⟩ := (S.connective z).1 hz
    have h1 : Function.Bijective fun f : (toHo p I).obj X ⟶ (toHo p I).obj E => u.inv ≫ S.ι.map f :=
      u.homFromEquiv.bijective.comp ⟨S.ι.map_injective, S.ι.map_surjective⟩
    rw [← Function.Bijective.of_comp_iff _ h1]
    convert (((e X).symm ≪≫ S.ch.mapIso u).homCongr m).bijective.comp (hb X) using 1
    funext f
    simp only [Function.comp_apply, Functor.map_comp, Category.assoc, reassoc_of% (he f), Iso.homCongr_apply, Iso.trans_inv,
      Functor.mapIso_inv, Iso.symm_inv]

end ArtinAllFields.GammaSpaceModel.AdamsTower
