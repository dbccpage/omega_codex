import Mathlib
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {A B 𝒞 : Type*} [Category* A] [Category* B] [Category* 𝒞] (U : B ⥤ A)

def IsUniv {P : A} {Q : B} (η : P ⟶ U.obj Q) : Prop := ∀ T, Function.Bijective fun g : Q ⟶ T => η ≫ U.map g

variable {U} in
theorem IsUniv.of_iso {P P' : A} {Q Q' : B} {η : P ⟶ U.obj Q} (h : IsUniv U η) (η' : P' ⟶ U.obj Q') (a : P ⟶ P') (b : Q ⟶ Q')
    (_ : IsIso a) (_ : IsIso b) (w : a ≫ η' = η ≫ U.map b) : IsUniv U η' := fun T => by
  convert (asIso a).homFromEquiv.bijective.comp ((h T).comp (asIso b).symm.homFromEquiv.bijective) with g
  simp [reassoc_of% w]

variable {U} in
theorem IsUniv.projective [U.PreservesEpimorphisms] {P : A} {Q : B} {η : P ⟶ U.obj Q} (h : IsUniv U η) (_ : Projective P) : Projective Q :=
  ⟨fun f e _ => ((h _).2 (Projective.factorThru (η ≫ U.map f) (U.map e))).imp fun g (w : η ≫ _ = _) => (h _).1 (by simp [reassoc_of% w])⟩

variable [Abelian A] [Abelian B] [U.Additive]

section
variable {ι ι' : Type} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')

def extendComparison (K : HomologicalComplex B c) : ∀ i, extend.X ((U.mapHomologicalComplex c).obj K) i ⟶ U.obj (extend.X K i)
  | some _ => 𝟙 _
  | none => 0

def extNat : U.mapHomologicalComplex c ⋙ e.extendFunctor A ⟶ e.extendFunctor B ⋙ U.mapHomologicalComplex c' where
  app K := ⟨fun i => extendComparison U K (e.r i), fun i j _ => by
    have : ∀ i j, extendComparison U K i ≫ U.map (extend.d K i j) = extend.d _ i j ≫ extendComparison U K j := by
      rintro (_ | i) j
      · exact (extend.isZero_X _ rfl).eq_of_src _ _
      rcases j with _ | j
      · exact (U.map_isZero (extend.isZero_X _ rfl)).eq_of_tgt _ _
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
    exact this _ _⟩
  naturality K L f := hom_ext _ _ fun i => by
    have : ∀ i, extend.mapX ((U.mapHomologicalComplex c).map f) i ≫ extendComparison U L i = extendComparison U K i ≫ U.map (extend.mapX f i) := by
      rintro (_ | i)
      · exact (extend.isZero_X _ rfl).eq_of_src _ _
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact this _

variable {U} {P : HomologicalComplex A c} {Q T : HomologicalComplex B c} {η : P ⟶ (U.mapHomologicalComplex c).obj Q}
  (h : ∀ n, IsUniv U (Q := Q.X n) (η.f n))
include h

theorem isUniv_extend : ∀ i, IsUniv U (extend.mapX η i ≫ extendComparison U Q i)
  | some n => (congrArg (IsUniv U (Q := Q.X n)) (Category.comp_id (η.f n))).mpr (h n)
  | none => fun _ => ⟨fun _ _ _ => (extend.isZero_X _ rfl).eq_of_src _ _, fun _ => ⟨0, (extend.isZero_X _ rfl).eq_of_src _ _⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem isUniv_homotopy : (∀ f, ∃ g : Q ⟶ T, η ≫ (U.mapHomologicalComplex c).map g = f) ∧ ∀ g g' : Q ⟶ T,
    Homotopy (η ≫ (U.mapHomologicalComplex c).map g) (η ≫ (U.mapHomologicalComplex c).map g') → Nonempty (Homotopy g g') := by
  have ex (i j) (f : P.X i ⟶ U.obj (T.X j)) : ∃ g : Q.X i ⟶ T.X j, η.f i ≫ U.map g = f := (h i _).2 f
  choose L hL using ex
  have ext {i N} {a b : Q.X i ⟶ N} (w : η.f i ≫ U.map a = η.f i ≫ U.map b) : a = b := (h i _).1 w
  have comm (i j) : η.f i ≫ U.map (Q.d i j) = P.d i j ≫ η.f j := η.comm i j
  refine ⟨fun f => ⟨⟨fun i => L i i (f.f i), fun i j _ => ext ?_⟩, hom_ext _ _ fun i => hL i i _⟩,
    fun g g' H => ⟨fun i j => L i j (H.hom i j), fun i j w => ext ?_, fun i => ext ?_⟩⟩
  · rw [U.map_comp, U.map_comp, reassoc_of% hL, reassoc_of% comm, hL]
    exact f.comm i j
  · rw [hL, H.zero i j w, U.map_zero, comp_zero]
  · change _ = _ ≫ U.map (Q.d _ _ ≫ L _ _ _ + L _ _ _ ≫ T.d _ _ + _)
    rw [U.map_add, U.map_add, U.map_comp, U.map_comp, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% hL, reassoc_of% comm, hL]
    exact H.comm i
end

variable [HasDerivedCategory A] [HasDerivedCategory B]
open DerivedCategory

theorem of_isKProjective (K L : CochainComplex A ℤ) [K.IsKProjective] :
    (∀ φ, ∃ f : K ⟶ L, Q.map f = φ) ∧ ∀ f g : K ⟶ L, Q.map f = Q.map g → Nonempty (Homotopy f g) := by
  have b := CochainComplex.IsKProjective.Qh_map_bijective K ((HomotopyCategory.quotient _ _).obj L)
  have n (f : K ⟶ L) := NatIso.naturality_2 (quotientCompQhIso A) f
  refine ⟨fun φ => ?_, fun f g w => ⟨HomotopyCategory.homotopyOfEq _ _ (b.1 ((n f).symm.trans (w ▸ n g)))⟩⟩
  obtain ⟨f, w⟩ := b.2.comp (HomotopyCategory.quotient _ _).map_surjective ((quotientCompQhIso A).hom.app K ≫ φ ≫ (quotientCompQhIso A).inv.app L)
  exact ⟨f, (cancel_mono _).1 ((cancel_epi _).1 ((n f).trans w))⟩

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U]

set_option backward.isDefEq.respectTransparency false in
theorem isUniv_derived {P : CochainComplex A ℤ} {K : CochainComplex B ℤ} [P.IsKProjective] [K.IsKProjective]
    (η : P ⟶ (U.mapHomologicalComplex _).obj K) (h : ∀ n, IsUniv U (Q := K.X n) (η.f n)) :
    IsUniv U.mapDerivedCategory (Q := Q.obj K) (Q.map η ≫ U.mapDerivedCategoryFactors.inv.app K) := fun T => by
  obtain ⟨L, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage Q T
  let j : Q.obj ((U.mapHomologicalComplex _).obj L) ≅ _ := U.mapDerivedCategoryFactors.symm.app L ≪≫ U.mapDerivedCategory.mapIso i
  have n (g : K ⟶ L) : (Q.map η ≫ U.mapDerivedCategoryFactors.inv.app K) ≫ U.mapDerivedCategory.map (Q.map g ≫ i.hom) =
      Q.map (η ≫ (U.mapHomologicalComplex _).map g) ≫ j.hom := by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg _ (U.mapDerivedCategoryFactors.inv.naturality_assoc g _).symm
  have s (φ : Q.obj K ⟶ T) : ∃ g : K ⟶ L, Q.map g ≫ i.hom = φ := ((of_isKProjective K L).1 (φ ≫ i.inv)).imp fun _ => i.eq_comp_inv.1
  refine ⟨fun φ ψ w => ?_, fun φ => ?_⟩
  · obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro (s φ) (s ψ)
    rw [Q_map_eq_of_homotopy _ ((isUniv_homotopy h).2 f g
      ((of_isKProjective _ _).2 _ _ ((cancel_mono j.hom).1 ((n f).symm.trans (w.trans (n g))))).some).some]
  · obtain ⟨f, w⟩ := (of_isKProjective _ _).1 (φ ≫ j.inv)
    obtain ⟨g, rfl⟩ := (isUniv_homotopy h).1 f
    exact ⟨_, (n g).trans (j.eq_comp_inv.1 w)⟩

open ComplexShape in
theorem exists_derivedUnit {F : 𝒞 ⥤ ChainComplex A ℕ} {G : 𝒞 ⥤ ChainComplex B ℕ} (η : F ⟶ G ⋙ U.mapHomologicalComplex _)
    (hu : ∀ X n, IsUniv U (Q := (G.obj X).X n) ((η.app X).f n))
    (res : ∀ X, ∃ (Y : 𝒞) (f : Y ⟶ X), QuasiIso (F.map f) ∧ QuasiIso (G.map f) ∧ ∀ n, Projective ((F.obj Y).X n)) :
    ∃ θ : F ⋙ embeddingDownNat.extendFunctor _ ⋙ Q ⟶ (G ⋙ embeddingDownNat.extendFunctor _ ⋙ Q) ⋙ U.mapDerivedCategory,
      (∀ X, IsUniv U.mapDerivedCategory (θ.app X)) ∧ ∀ X, QuasiIso (η.app X) → IsIso (θ.app X) := by
  let ε : F ⋙ embeddingDownNat.extendFunctor _ ⟶ (G ⋙ embeddingDownNat.extendFunctor _) ⋙ U.mapHomologicalComplex _ :=
    Functor.whiskerRight η _ ≫ Functor.whiskerLeft G (extNat U embeddingDownNat)
  let θ := Functor.whiskerRight ε Q ≫ Functor.whiskerLeft (G ⋙ embeddingDownNat.extendFunctor _) U.mapDerivedCategoryFactors.inv
  refine ⟨θ, fun X => ?_, fun X h => ?_⟩
  · obtain ⟨Y, f, h₁, h₂, hP⟩ := res X
    have i₁ : IsIso (Q.map (extendMap (F.map f) embeddingDownNat)) := inferInstance
    have i₂ : IsIso (Q.map (extendMap (G.map f) embeddingDownNat)) := inferInstance
    have hQ (n) := (hu Y n).projective (hP n)
    exact (isUniv_derived U (P := (F.obj Y).extend embeddingDownNat) (K := (G.obj Y).extend embeddingDownNat) (ε.app Y)
      fun n => isUniv_extend (hu Y) (embeddingDownNat.r n)).of_iso _ (Q.map (extendMap (F.map f) embeddingDownNat))
        (Q.map (extendMap (G.map f) embeddingDownNat)) i₁ i₂ (θ.naturality f)
  · have h₁ : ∀ i, IsIso (extendComparison U (G.obj X) i)
      | some _ => IsIso.id _
      | none => (extend.isZero_X _ rfl).isIso (U.map_isZero (extend.isZero_X _ rfl)) _
    have h₂ : IsIso ((extNat U embeddingDownNat).app (G.obj X)) := @Hom.isIso_of_components _ _ _ _ _ _ _ _ fun _ => h₁ _
    have : QuasiIso (ε.app X) := quasiIso_comp (hφ := (quasiIso_extendMap_iff (η.app X) embeddingDownNat).2 h)
      (hφ' := quasiIso_of_isIso ((extNat U embeddingDownNat).app (G.obj X))) _ _
    exact (asIso (Q.map (ε.app X)) ≪≫ U.mapDerivedCategoryFactors.symm.app _).isIso_hom

end ArtinAllFields.GammaSpaceModel.Twist
