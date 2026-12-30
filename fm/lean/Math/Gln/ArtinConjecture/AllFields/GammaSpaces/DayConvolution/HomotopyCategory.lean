import Gln.ArtinConjecture.AllFields.GammaSpaces.TensorProduct.DayConvolution
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace DayConvolution₂
section
variable {J : Type} [SmallCategory J] {F : J ⥤ Type}

theorem colim_desc {F : J ⥤ GammaSet₂} {c : Cocone F} (h : IsColimit c) (K) {α : Type} (s : ∀ j, (F.obj j).obj K → α)
    (e : ∀ j k (φ : j ⟶ k) x, s k ((F.map φ).app K x) = s j x) : ∃ d : c.pt.obj K → α, ∀ j x, d ((c.ι.app j).app K x) = s j x :=
  let t : Cocone (F ⋙ (evaluation _ _).obj K) := ⟨α, fun j => ↾s j, fun j k φ => ConcreteCategory.hom_ext _ _ (e j k φ)⟩
  have l := isColimitOfPreserves ((evaluation _ _).obj K) h
  ⟨l.desc t, fun j => ConcreteCategory.congr_hom (l.fac t j)⟩

theorem colim_surj {F : J ⥤ GammaSet₂} {c : Cocone F} (h : IsColimit c) {K} (x : c.pt.obj K) : ∃ j y, (c.ι.app j).app K y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves ((evaluation _ _).obj K) h) x

theorem isColimit_of (c : Cocone F) (surj : ∀ x, ∃ j y, c.ι.app j y = x)
    (desc : ∀ (α : Type) (s : ∀ j, F.obj j → α), (∀ j k (φ : j ⟶ k) x, s k (F.map φ x) = s j x) → ∃ d : c.pt → α, ∀ j x, d (c.ι.app j x) = s j x) :
    Nonempty (IsColimit c) := by
  choose d h using fun s : Cocone F => desc s.pt (fun j => s.ι.app j) fun _ _ φ => ConcreteCategory.congr_hom (s.w φ)
  refine ⟨fun s => ↾d s, fun s j => ConcreteCategory.hom_ext _ _ (h s j), fun s m e => ConcreteCategory.hom_ext _ _ fun x => ?_⟩
  obtain ⟨j, y, rfl⟩ := surj x
  exact (ConcreteCategory.congr_hom (e j) y).trans (h s j y).symm
end

def right (Y : GammaSet₂) : GammaSet₂ ⥤ GammaSet₂ where
  obj X := day X Y
  map f := map f (𝟙 Y)

instance (Y) : PreservesColimitsOfSize.{0, 0} (right Y) := by
  refine preservesColimits_of_evaluation _ fun K => ⟨fun {J _} => ⟨fun {F} => ⟨fun {c} h => isColimit_of _ (fun z => ?_) fun α s e => ?_⟩⟩⟩
  all_goals have k {X X' : GammaSet₂} (g : X ⟶ X') {a b} (x : X.obj a) (y : Y.obj b) (f : _ ⟶ K) :
    (map g (𝟙 Y)).app K ((day X Y).map f (pair x y)) = (day X' Y).map f (pair (g.app a x) y) := by simp
  · obtain ⟨a, b, x, y, f, rfl⟩ := exists_pair (X := c.pt) (Y := Y) (K := K) z
    obtain ⟨j, x, rfl⟩ := colim_surj h x
    exact ⟨j, _, k (c.ι.app j) x y f⟩
  choose d hd using fun a b (y : Y.obj b) (f : _ ⟶ K) => colim_desc h a (fun j x => s j ((day _ Y).map f (pair x y)))
    fun j l φ x => (congrArg (s l) (k (F.map φ) x y f).symm).trans (e j l φ _)
  obtain ⟨ψ, hψ⟩ := exists_lift (X := c.pt) (fun a b x y f => d a b y f x) fun _ _ _ _ u v x y f => by
    obtain ⟨j, x, rfl⟩ := colim_surj h x
    refine (congrArg _ (app_map (c.ι.app j) u x).symm).trans ((hd ..).trans (.trans ?_ (hd ..).symm))
    rw [pair_map, map_map]
  refine ⟨ψ, fun j z => ?_⟩
  obtain ⟨a, b, x, y, f, rfl⟩ := exists_pair (X := F.obj j) (Y := Y) (K := K) z
  exact (congrArg ψ (k (c.ι.app j) x y f)).trans ((hψ ..).trans (hd ..))

def barAt (n : SimplexCategoryᵒᵖ) : GammaSet₂ ⥤ GammaSet₂ := bar ⋙ (evaluation _ _).obj n

instance (n) : PreservesColimitsOfSize.{0, 0} (barAt n) := by
  refine preservesColimits_of_evaluation _ fun K => ⟨fun {J _} => ⟨fun {F} => ⟨fun {c} h => isColimit_of _ ?_ fun α s e => ?_⟩⟩⟩
  · rintro ⟨σ, x, f⟩
    obtain ⟨j, x, rfl⟩ := colim_surj h x
    exact ⟨j, ⟨σ, x, f⟩, rfl⟩
  choose d hd using fun (σ : Fin (n.unop.len + 1) ⥤ Gam) f => colim_desc h (Gam.ι.obj (σ.obj 0)) (fun j x => s j ⟨σ, x, f⟩) fun j l φ x => e j l φ ⟨σ, x, f⟩
  exact ⟨fun z => d z.1 z.2.2 z.2.1, fun j z => hd ..⟩

theorem mono_bar {X X' : GammaSet₂} (f : X ⟶ X') [Mono f] (n Y) : Mono ((right Y).map ((barAt n).map f)) := by
  classical
  have inj (K) : Function.Injective (f.app K) := (mono_iff_injective _).1 inferInstance
  by_cases h : ∃ K, Nonempty (Bar X n.unop.len K)
  · obtain ⟨_, ⟨b⟩⟩ := h
    let r (K) (z : Bar X' n.unop.len K) : Bar X n.unop.len K :=
      if h : ∃ x, f.app _ x = z.2.1 then ⟨z.1, h.choose, z.2.2⟩ else ⟨b.1, b.2.1, FinPt.null _ _⟩
    have : IsSplitMono ((barAt n).map f) := by
      refine ⟨⟨⟨fun K => ↾r K, fun K L u => ConcreteCategory.hom_ext _ _ fun (z : Bar _ _ _) => ?_⟩, GammaSet₂.hom_ext fun K (z : Bar _ _ _) => ?_⟩⟩
      · by_cases h : ∃ x, f.app _ x = z.2.1
        · exact (show r L ⟨z.1, z.2.1, z.2.2 ≫ u⟩ = _ from dif_pos h).trans (congrArg ((barObj X n).map u) (show r K z = _ from dif_pos h)).symm
        · exact (show r L ⟨z.1, z.2.1, z.2.2 ≫ u⟩ = _ from dif_neg h).trans (congrArg ((barObj X n).map u) (show r K z = _ from dif_neg h)).symm
      · have h : ∃ x, f.app _ x = f.app _ z.2.1 := ⟨_, rfl⟩
        exact (show r K ⟨z.1, f.app _ z.2.1, z.2.2⟩ = _ from dif_pos h).trans (Bar.ext (inj _ h.choose_spec) rfl)
    infer_instance
  · refine (NatTrans.mono_iff_mono_app _).2 fun K => (mono_iff_injective _).2 fun z => ?_
    obtain ⟨a, -, x, -⟩ := exists_pair (X := barObj X n) (Y := Y) (K := K) z
    exact (h ⟨a, ⟨x⟩⟩).elim
end DayConvolution₂

namespace FlatGammaDiagram
variable (p : ℕ) [Fact p.Prime] (I : Type) [SmallCategory I]

def W : MorphismProperty (FlatGammaDiagram I) := (stableHomologyEquivalences p I).inverseImage ι

instance : (W p I).IsMultiplicative := have : (stableHomologyEquivalences p I).IsMultiplicative := {}; inferInstanceAs ((stableHomologyEquivalences p I).inverseImage ι).IsMultiplicative
instance : (W p I).IsMonoidal := .mk' _ fun _ _ => LiftTensorProduct.weakEquiv_dayTensorHom

def ho : FlatGammaDiagram I ⥤ HomotopyCategoryOfSpectra p I := ι ⋙ toHo p I

def counit : res ⋙ ι ⟶ 𝟭 (I ⥤ GSp) := (Functor.whiskeringRight I _ _).map flatResolutionEval

theorem stableHomologyEquivalences_counit (A) : stableHomologyEquivalences p I ((counit I).app A) := fun i => isEqv_flatResolutionEval _ (A.obj i)

def resIso : res ⋙ ho p I ≅ toHo p I :=
  @asIso _ _ _ _ (Functor.whiskerRight (counit I) (toHo p I))
    ((NatTrans.isIso_iff_isIso_app _).2 fun A => Localization.inverts (toHo p I) (stableHomologyEquivalences p I) _ (stableHomologyEquivalences_counit p I A))

theorem isLocalization_of {C D E : Type*} [Category* C] [Category* D] [Category* E] (L : D ⥤ E) (W : MorphismProperty D) [L.IsLocalization W]
    [W.HasTwoOutOfThreeProperty] {i : C ⥤ D} {r : D ⥤ C} (a : r ⋙ i ⟶ 𝟭 D) (b : i ⋙ r ⟶ 𝟭 C) (ha : ∀ X, W (a.app X)) (hb : ∀ X, W (i.map (b.app X))) :
    (i ⋙ L).IsLocalization (W.inverseImage i) := by
  let V := W.inverseImage i
  have h : V.IsInvertedBy (i ⋙ L) := fun _ _ _ => Localization.inverts L W _
  have k : W.IsInvertedBy (r ⋙ V.Q) := fun X Y f hf => Localization.inverts V.Q V _
    (W.of_postcomp ((r ⋙ i).map f) (a.app Y) (ha Y) (by rw [a.naturality]; exact W.comp_mem _ _ (ha X) hf))
  have : IsIso (Functor.whiskerRight a L) := (NatTrans.isIso_iff_isIso_app _).2 fun X => Localization.inverts L W _ (ha X)
  have : IsIso (Functor.whiskerRight b V.Q) := (NatTrans.isIso_iff_isIso_app _).2 fun X => Localization.inverts V.Q V _ (hb X)
  exact .of_equivalence_target V.Q V _ (Localization.equivalence V.Q V L W (i ⋙ L) (Localization.lift _ h V.Q) (r ⋙ V.Q) (Localization.lift _ k L)
    (Functor.isoWhiskerLeft i (Localization.fac _ k L) ≪≫ (asIso (Functor.whiskerRight b V.Q) :))
    (Functor.isoWhiskerLeft r (Localization.fac _ h V.Q) ≪≫ (asIso (Functor.whiskerRight a L) :))) (Localization.fac _ h V.Q)

instance : (ho p I).IsLocalization (W p I) :=
  isLocalization_of _ _ (counit I) ⟨eval, fun _ _ => LiftTensorProduct.eval_nat⟩ (stableHomologyEquivalences_counit p I) fun A => stableHomologyEquivalences_counit p I (ι.obj A)

theorem exists_monoidal : ∃ (_ : MonoidalCategory (HomotopyCategoryOfSpectra p I)) (_ : SymmetricCategory (HomotopyCategoryOfSpectra p I)), Nonempty (ho p I).Braided := by
  have {C D : Type 1} [Category.{1} C] [Category.{1} D] [MonoidalCategory C] [SymmetricCategory C] (L : C ⥤ D) (W : MorphismProperty C) [W.IsMonoidal]
      [L.IsLocalization W] : ∃ (_ : MonoidalCategory D) (_ : SymmetricCategory D), Nonempty L.Braided :=
    ⟨(inferInstance : MonoidalCategory (LocalizedMonoidal L W (.refl _))), (inferInstance : SymmetricCategory (LocalizedMonoidal L W (.refl _))),
      ⟨(inferInstance : (Localization.Monoidal.toMonoidalCategory L W (.refl _)).Braided)⟩⟩
  exact this _ (W p I)

variable {p I}

theorem exists_right [MonoidalCategory (HomotopyCategoryOfSpectra p I)] [(ho p I).Monoidal] (X : HomotopyCategoryOfSpectra p I) :
    ∃ A, Nonempty ((ho p I).obj A ≅ X) ∧ Nonempty (ho p I ⋙ tensorRight X ≅ tensorRight A ⋙ ho p I) := by
  obtain ⟨A, ⟨e⟩⟩ := (Localization.essSurj (ho p I) (W p I)).1 X
  exact ⟨A, ⟨e⟩, ⟨Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso e.symm) ≪≫ Functor.Monoidal.commTensorRight (ho p I) A⟩⟩

theorem exists_strict [MonoidalCategory (HomotopyCategoryOfSpectra p I)] [(ho p I).Monoidal] (X : HomotopyCategoryOfSpectra p I) : ∃ Ψ : (I ⥤ GSp) ⥤ I ⥤ GSp,
    PreservesColimitsOfSize.{0, 0} Ψ ∧ Ψ.PreservesMonomorphisms ∧ Nonempty (Ψ ⋙ toHo p I ≅ toHo p I ⋙ tensorRight X) := by
  obtain ⟨A, -, ⟨e⟩⟩ := exists_right X
  refine ⟨res ⋙ tensorRight A ⋙ ι, preservesColimits_of_evaluation _ fun i => preservesColimits_of_evaluation _ fun n => ?_,
    ⟨fun f _ => (NatTrans.mono_iff_mono_app _).2 fun i => (NatTrans.mono_iff_mono_app _).2 fun n => ?_⟩,
    ⟨Functor.associator .. ≪≫ Functor.isoWhiskerLeft res (Functor.associator .. ≪≫ e.symm) ≪≫ (Functor.associator ..).symm ≪≫
      Functor.isoWhiskerRight (resIso p I) _⟩⟩
  · exact (inferInstance : PreservesColimitsOfSize.{0, 0}
      ((evaluation I GSp).obj i ⋙ (evaluation _ GammaSet₂).obj n ⋙ DayConvolution₂.barAt n ⋙ DayConvolution₂.right ((A.obj i).obj n).X))
  · exact DayConvolution₂.mono_bar ((f.app i).app n) n ((A.obj i).obj n).X

end FlatGammaDiagram
end ArtinAllFields.GammaSpaceModel
