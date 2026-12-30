import Gln.ArtinConjecture.AllFields.GammaSpaces.Products.CategoryOfFractions
import Gln.ArtinConjecture.AllFields.GammaSpaces.Products.ModuleDiagrams
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.Fractions
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.SpecialGroups
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Prods

open DerivedCategory in
theorem brown_Q (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] : Brown (Q (C := A)) fun _ => True where
  roof φ := by
    obtain ⟨Z, f, s, hs, rfl⟩ := left_fac φ
    exact ⟨Z, f, s, trivial, hs, by simp⟩
  htpy {X Y} f g e := by
    obtain ⟨Z, s, hs, k⟩ := (MorphismProperty.map_eq_iff_postcomp Qh (HomotopyCategory.quasiIso A _)
      ((HomotopyCategory.quotient _ _).map f) ((HomotopyCategory.quotient _ _).map g)).1 e
    obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
    exact ⟨cylinder X, X, Z, cylinder.ι₀ X, cylinder.ι₁ X, cylinder.π X, s, cylinder.desc _ _ (HomotopyCategory.homotopyOfEq (f ≫ s) (g ≫ s) k),
      trivial, trivial, trivial, inferInstanceAs (IsIso (Q.map (cylinder.homotopyEquiv X fun n => ⟨n - 1, by simp⟩).hom)),
      Localization.inverts Qh (HomotopyCategory.quasiIso A _) _ hs, by simp, by simp, by simp⟩

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (I : Type) [SmallCategory I] (J : Type)

theorem jointly_D : JointlyReflectIsomorphisms (DerivedCategory.homologyFunctor (I ⥤ ModuleCat.{0} R)) :=
  ⟨fun f h => (DerivedCategory.isIso_iff _ f).2 h⟩

variable {R I J} in
theorem preserves_Q_homology (Y : J → CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) (n : ℤ) :
    PreservesLimit (Discrete.functor Y) (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor _ n) :=
  have := preserves_homology Y n
  preservesLimit_of_natIso _ (DerivedCategory.homologyFunctorFactors _ n).symm

theorem homotopical_Q : Homotopical (DerivedCategory.Q (C := I ⥤ ModuleCat.{0} R)) (fun _ => True) J := fun {Y Z} s _ _ _ =>
  (DerivedCategory.isIso_iff _ _).2 fun n => isIso_piMap _ (preserves_Q_homology Y n) (preserves_Q_homology Z n) s fun j =>
    Functor.map_isIso (DerivedCategory.homologyFunctor _ n) (DerivedCategory.Q.map (s j))

theorem hasProducts_D : HasProductsOfShape J (D R I) := (brown_Q _).hasProducts (homotopical_Q R I J)

theorem preserves_homology_D (n : ℤ) : PreservesLimitsOfShape (Discrete J) (DerivedCategory.homologyFunctor (I ⥤ ModuleCat.{0} R) n) :=
  (brown_Q _).preservesProducts (homotopical_Q R I J) _ fun Y _ => preserves_Q_homology Y n

variable {I J}

def Fib (X : I ⥤ GSp) : Prop := ∀ i, ∃ G : SimplicialGammaGroup, Special (ofGrp.obj G) ∧ ofGrp.obj G = X.obj i

theorem preserves_H (Y : J → I ⥤ GSp) (h : ∀ j, Fib (Y j)) (i : I) (n : ℕ) :
    PreservesLimit (Discrete.functor Y) ((evaluation _ _).obj i ⋙ H (ZMod p) n) := by
  have : PreservesLimit (Discrete.functor fun j => (Y j).obj i) (H (ZMod p) n) := by
    choose G hG e using fun j => h j i
    have := bijective_H_pi p 1 G hG n
    rw [pow_one] at this
    rw [← funext e]
    refine (preserves_iff _ (c := Fan.mk _ (piProj fun j => ofGrp.obj (G j))) ?_).2 this
    exact evaluationJointlyReflectsLimits _ fun a => evaluationJointlyReflectsLimits _ fun K =>
      ((isLimit_types _).2 Function.bijective_id).some
  have : PreservesLimit (Discrete.functor Y ⋙ (evaluation _ _).obj i) (H (ZMod p) n) :=
    preservesLimit_of_iso_diagram (K₁ := Discrete.functor fun j => (Y j).obj i) _ (Discrete.natIso fun _ => .refl _)
  infer_instance

theorem preserves_complexToDerived {C : Type*} [Category* C] (F : C ⥤ I ⥤ ChainComplex (ModuleCat.{0} R) ℕ) (K : Discrete J ⥤ C)
    (h : ∀ i n, PreservesLimit K (F ⋙ (evaluation _ _).obj i ⋙ homologyFunctor _ _ n)) : PreservesLimit K (F ⋙ complexToDerived R I) := by
  have := hasProducts_D R I J
  have := preserves_homology_D R I J
  let G := F ⋙ pack R I _
  let T := ComplexShape.embeddingDownNat.extendFunctor (I ⥤ ModuleCat.{0} R)
  suffices ∀ n, PreservesLimit K (G ⋙ T ⋙ homologyFunctor _ _ n) from ⟨fun hc => ⟨(jointly_D R I).jointlyReflectsLimit fun n =>
    ((preservesLimit_of_natIso K (G.isoWhiskerLeft (T.isoWhiskerLeft (DerivedCategory.homologyFunctorFactors _ n).symm))).1 hc).some⟩⟩
  intro n
  by_cases! c : ∃ m, ComplexShape.embeddingDownNat.f m = n
  · obtain ⟨m, hm⟩ := c
    let e : T ⋙ homologyFunctor _ _ n ≅ homologyFunctor _ _ m :=
      NatIso.ofComponents (fun X => X.extendHomologyIso _ hm) fun f => extendHomologyIso_hom_naturality f _ hm
    refine (preservesLimit_iff_of_natIso K (G.isoWhiskerLeft e)).2 (preservesLimit_of_evaluation _ _ fun i => ?_)
    exact (preservesLimit_iff_of_natIso K ((G ⋙ shortComplexFunctor _ _ m).isoWhiskerLeft
      (ShortComplex.homologyFunctorIso ((evaluation I (ModuleCat.{0} R)).obj i)))).1 (h i m)
  · exact (Functor.preservesLimitsOfShape_of_isZero _ (Functor.isZero _ fun X =>
      ((G.obj X).extend_exactAt _ n c).isZero_homology) _).preservesLimit

theorem homotopyChains_preservesLimit_discrete (Y : J → I ⥤ GSp) (h : ∀ j, Fib (Y j)) : PreservesLimit (Discrete.functor Y) (toHo p I ⋙ homotopyChains p I) :=
  (preservesLimit_iff_of_natIso _ (homotopyChainsFac p I)).2 (preserves_complexToDerived (ZMod p) (each I (ch (ZMod p))) _ (preserves_H p Y h))

variable (I J)

theorem brown_toHo : Brown (toHo p I) Fib := by
  have inv := Localization.inverts (toHo p I) (stableHomologyEquivalences p I)
  obtain ⟨Q, η, h⟩ := exists_fibrant
  refine Brown.replace ⟨fun φ => ?_, fun {X _} f g e => ?_⟩ (each I (Q ⋙ ofGrp)) ((Functor.whiskeringRight _ _ _).map η)
    (fun X i => ⟨_, (h (X.obj i)).1, rfl⟩) fun X => inv _ fun i => (h (X.obj i)).2.of_algebra ℤ (ZMod p)
  · obtain ⟨Z, f, s, -, hs, e⟩ := exists_roof φ
    exact ⟨Z, f, s, trivial, inv s hs, e⟩
  · obtain ⟨C, Z, i, j, r, s, k, -, a, b, hr, hs, -, c⟩ := (toHo_map_eq_iff f g).1 e
    exact ⟨C, X, Z, i, j, r, s, k, trivial, trivial, trivial, inv r hr, inv s hs, a.trans b.symm, c⟩

theorem homotopical_toHo : Homotopical (toHo p I) Fib J := fun {Y Z} s hY hZ _ =>
  (isIso_iff_of_reflects_iso _ (homotopyChains p I)).1 <|
    isIso_piMap _ (homotopyChains_preservesLimit_discrete p Y hY) (homotopyChains_preservesLimit_discrete p Z hZ) s fun j => Functor.map_isIso (homotopyChains p I) ((toHo p I).map (s j))

theorem hasProducts_Ho : HasProductsOfShape J (HomotopyCategoryOfSpectra p I) :=
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  (brown_toHo p I).hasProducts (homotopical_toHo p I J)

theorem preserves_homotopyChains : PreservesLimitsOfShape (Discrete J) (homotopyChains p I) :=
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  (brown_toHo p I).preservesProducts (homotopical_toHo p I J) _ (homotopyChains_preservesLimit_discrete p)

end ArtinAllFields.GammaSpaceModel.Prods
