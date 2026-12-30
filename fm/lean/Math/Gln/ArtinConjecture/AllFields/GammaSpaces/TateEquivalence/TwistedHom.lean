import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.Projection
import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.BarResolution
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] (I : Type) [SmallCategory I]

theorem exists_twistUnit : ∃ (U : D κ I ⥤ D (ZMod p) (I × SingleObj κˣ)) (_ : U.CommShift ℤ)
    (η : chD (ZMod p) (I × SingleObj κˣ) ⟶ (diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I) ⋙ U), U.IsTriangulated ∧
    (∀ (X : KSp κ I) (T : D κ I), Function.Bijective fun g : (diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I).obj X ⟶ T => η.app X ≫ U.map g) ∧
    ∀ Y : KSp κ I, IsMod p Y → IsIso (η.app Y) := by
  have e : chD (ZMod p) (I × SingleObj κˣ) = each _ (ch (ZMod p)) ⋙ complexToDerived _ _ := by
    unfold chD toD ch
    generalize stableSimplicialChains (ZMod p) = F, complexToDerived (ZMod p) (I × SingleObj κˣ) = G
    rfl
  rw [e]
  unfold diagramTwistedChains
  obtain ⟨U, c, η, t, h, k⟩ := (Twist.twistedChainsMk (ZMod.castHom (dvd_refl p) κ) (Units.coeHom κ)).exists_unit (I := I) (Twist.exists_projective _)
    (Twist.faithful_coe κ) (Twist.isPermutation_chains _)
  exact ⟨U, c, η, t, h, fun Y hY => k Y (Twist.of_isMod hY _)⟩

theorem Twist.homEquiv_aux {A B C : Type*} [Category* A] [Category* B] [Category* C] [Preadditive B] [Preadditive C] [HasShift B ℤ]
    [HasShift C ℤ] {F : A ⥤ C} {G : A ⥤ B} (U : B ⥤ C) [U.CommShift ℤ] [U.Additive] (η : F ⟶ G ⋙ U) (P : A → Prop)
    (h : ∀ X T, Function.Bijective fun g : G.obj X ⟶ T => η.app X ≫ U.map g) (hP : ∀ Y, P Y → IsIso (η.app Y)) (n : ℤ) :
    ∃ e : ∀ X Y, P Y → (F.obj X ⟶ (F.obj Y)⟦n⟧) ≃+ (G.obj X ⟶ (G.obj Y)⟦n⟧),
      (∀ X Y Y' hY hY' (f : Y ⟶ Y') φ, e X Y' hY' (φ ≫ (F.map f)⟦n⟧') = e X Y hY φ ≫ (G.map f)⟦n⟧') ∧
      ∀ X X' Y hY (f : X' ⟶ X) φ, e X' Y hY (F.map f ≫ φ) = G.map f ≫ e X Y hY φ := by
  have key (X Y) (hY : P Y) : ∃ e : (F.obj X ⟶ (F.obj Y)⟦n⟧) ≃+ (G.obj X ⟶ (G.obj Y)⟦n⟧),
      ∀ φ, η.app X ≫ U.map (e φ) = φ ≫ (η.app Y)⟦n⟧' ≫ (U.commShiftIso n).inv.app (G.obj Y) := by
    have := hP Y hY
    let a : (G.obj X ⟶ (G.obj Y)⟦n⟧) ≃+ _ := .ofBijective (AddMonoidHom.mk' (fun g => η.app X ≫ U.map g) (by simp)) (h X _)
    let i : (F.obj Y)⟦n⟧ ≅ U.obj ((G.obj Y)⟦n⟧) := (shiftFunctor C n).mapIso (asIso (η.app Y)) ≪≫ (U.commShiftIso n).symm.app _
    exact ⟨(AddEquiv.mk' i.homToEquiv fun _ _ => Preadditive.add_comp ..).trans a.symm, fun φ => a.apply_symm_apply _⟩
  choose e he using key
  refine ⟨e, fun X Y Y' hY hY' f φ => (h X _).1 ?_, fun X X' Y hY f φ => (h X' _).1 ?_⟩
  · have h1 := (U.commShiftIso n).inv.naturality (G.map f)
    have h2 := congrArg (shiftFunctor C n).map (η.naturality f)
    simp only [Functor.comp_map, Functor.map_comp] at h1 h2
    simp only [Functor.map_comp, he, reassoc_of% he, Category.assoc, reassoc_of% h2, h1]
  · have := η.naturality f
    simp only [Functor.comp_map] at this
    simp only [Functor.map_comp, he, ← reassoc_of% this, Category.assoc]

theorem exists_twistHom (n : ℤ) : ∃ e : ∀ X Y : KSp κ I, IsMod p Y → ((chD (ZMod p) _).obj X ⟶ ((chD (ZMod p) _).obj Y)⟦n⟧) ≃+
      ((diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I).obj X ⟶ ((diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I).obj Y)⟦n⟧),
    (∀ X Y Y' hY hY' (f : Y ⟶ Y') φ,
      e X Y' hY' (φ ≫ ((chD (ZMod p) _).map f)⟦n⟧') = e X Y hY φ ≫ ((diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I).map f)⟦n⟧') ∧
    ∀ X X' Y hY (f : X' ⟶ X) φ, e X' Y hY ((chD (ZMod p) _).map f ≫ φ) = (diagramTwistedChains (Units.coeHom κ) I ⋙ complexToDerived κ I).map f ≫ e X Y hY φ := by
  obtain ⟨U, _, η, _, h, hP⟩ := exists_twistUnit p κ I
  exact Twist.homEquiv_aux U η (IsMod p) h hP n

end ArtinAllFields.GammaSpaceModel
