import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes
open CategoryTheory HomologicalComplex CochainComplex Function
open ArtinAllFields.OperatorCalculus (Htpy)
variable {R : Type} [CommRing R] {ι : Type*} {A B C A' B' C' : ArtinAllFields.OperatorCalculus.Cx R} (a : ι → (A ⟶ A)) (b : ι → (B ⟶ B)) (c : ι → (C ⟶ C))

def Tri : Prop := ∃ (f : A ⟶ B) (h : B ⟶ C), (∀ T, Htpy (a T ≫ f) (f ≫ b T) ∧ Htpy (b T ≫ h) (h ≫ c T)) ∧
  ∀ j, ∃ d : C.homology j ⟶ A.homology (j + 1), (∀ T, homologyMap (c T) _ ≫ d = d ≫ homologyMap (a T) _) ∧
    Exact (homologyMap f j) (homologyMap h j) ∧ Exact (homologyMap h j) d ∧ Exact d (homologyMap f (j + 1))

def Eqv : Prop := ∃ e : HomotopyEquiv A B, (∀ T, Htpy (a T ≫ e.hom) (e.hom ≫ b T)) ∧ ∀ T, Htpy (b T ≫ e.inv) (e.inv ≫ a T)

variable {a b c} {a' : ι → (A' ⟶ A')} {b' : ι → (B' ⟶ B')} {c' : ι → (C' ⟶ C')}

theorem htpy_iff {f g : A ⟶ B} : Htpy f g ↔ (HomotopyCategory.quotient _ _).map f = (HomotopyCategory.quotient _ _).map g :=
  ⟨fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ h, fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

theorem paste {a b c} {f : A ⟶ B} {g : B ⟶ C} (h : Htpy (a ≫ f) (f ≫ b)) (k : Htpy (b ≫ g) (g ≫ c)) : Htpy (a ≫ f ≫ g) ((f ≫ g) ≫ c) := by
  simp only [htpy_iff, Functor.map_comp] at *
  rw [reassoc_of% h, k, Category.assoc]

theorem Eqv.of {f : A ⟶ B} (h : Sh.IsHomotopyEquivalence f) (k : Sh.Carries f a b) : Eqv a b := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, fun T => ⟨.ofEq (k T)⟩, fun T => htpy_iff.2 (CommSq.vert_inv (g := HomotopyCategory.isoOfHomotopyEquiv e)
    (h := HomotopyCategory.isoOfHomotopyEquiv e) ((CommSq.mk (k T)).map (HomotopyCategory.quotient _ _))).w⟩

theorem Eqv.iso (e : A ≅ B) (k : Sh.Carries e.hom a b) : Eqv a b := .of ⟨.ofIso e, rfl⟩ k
theorem Eqv.refl : Eqv a a := .iso (.refl _) fun _ => rfl
theorem Eqv.symm : Eqv a b → Eqv b a := fun ⟨e, h, k⟩ => ⟨e.symm, k, h⟩

theorem exact_conj {X Y Z X' Y' Z' : ModuleCat.{0} R} (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') {f : X ⟶ Y} {g : Y ⟶ Z} (h : Exact f g) :
    Exact (x.inv ≫ f ≫ y.hom) (y.inv ≫ g ≫ z.hom) :=
  Exact.of_ladder_linearEquiv_of_exact (f₁₂ := f.hom) (f₂₃ := g.hom) (e₁ := x.toLinearEquiv) (e₂ := y.toLinearEquiv) (e₃ := z.toLinearEquiv)
    (by ext; simp) (by ext; simp) h

theorem Tri.congr : Tri a b c → Eqv a a' → Eqv b b' → Eqv c c' → Tri a' b' c' := fun ⟨f, h, k, ex⟩ ⟨x, x₁, x₂⟩ ⟨y, y₁, y₂⟩ ⟨z, z₁, z₂⟩ => by
  refine ⟨_, _, fun T => ⟨paste (x₂ T) (paste (k T).1 (y₁ T)), paste (y₂ T) (paste (k T).2 (z₁ T))⟩, fun j => ?_⟩
  obtain ⟨d, n, e₁, e₂, e₃⟩ := ex j
  simp only [homologyMap_comp]
  refine ⟨homologyMap z.inv _ ≫ d ≫ homologyMap x.hom _, fun T => ?_, exact_conj (x.toHomologyIso _) (y.toHomologyIso _) (z.toHomologyIso _) e₁,
    exact_conj (y.toHomologyIso _) (z.toHomologyIso _) (x.toHomologyIso _) e₂, exact_conj (z.toHomologyIso _) (x.toHomologyIso _) (y.toHomologyIso _) e₃⟩
  have u := (z₂ T).some.homologyMap_eq j
  have v := (x₁ T).some.homologyMap_eq (j + 1)
  simp only [homologyMap_comp] at u v
  simp [reassoc_of% u, reassoc_of% n T, v]

theorem tri_cone (f : A ⟶ B) (k : ∀ T, f ≫ b T = a T ≫ f) : Tri a b fun T => mappingCone.map _ _ _ _ (k T) := by
  have := HasDerivedCategory.standard (ModuleCat.{0} R)
  have d := DerivedCategory.mappingCone_triangle_distinguished f
  have ex {S : ShortComplex (ModuleCat.{0} R)} := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1
  have nat {T : Pretriangulated.Triangle (ArtinAllFields.OperatorCalculus.Cx R)} (φ : T ⟶ T) (j) :
      homologyMap φ.hom₃ j ≫ homologyδOfTriangle T j _ rfl = homologyδOfTriangle T j _ rfl ≫ homologyMap φ.hom₁ _ := by
    have := congrArg ((homologyFunctor (ModuleCat.{0} R) (.up ℤ) 0).shiftMap · j (j + 1) (add_comm _ _)) φ.comm₃
    simp only [Functor.shiftMap_comp] at this
    exact (this.trans (Functor.shiftMap_comp' ..)).symm
  exact ⟨f, mappingCone.inr f, fun T => ⟨⟨.ofEq (k T).symm⟩, ⟨.ofEq (mappingCone.triangleMap _ _ _ _ (k T)).comm₂.symm⟩⟩, fun j =>
    ⟨homologyδOfTriangle (mappingCone.triangle f) j _ rfl, fun T => nat (mappingCone.triangleMap _ _ _ _ (k T)) j, ex (homologyMap_exact₂_of_distTriang _ d j),
      ex (homologyMap_exact₃_of_distTriang _ d j _ rfl), ex (homologyMap_exact₁_of_distTriang _ d j _ rfl)⟩⟩

theorem tri_zero [Subsingleton R] : Tri a b c := by
  have s (X : ModuleCat.{0} R) := Module.subsingleton R X
  exact ⟨0, 0, by simp [htpy_iff], fun j => ⟨0, by simp, by simp [Exact, eq_iff_true_of_subsingleton]⟩⟩

end ArtinAllFields.EF.RankInduction₂.InductionComplexes
