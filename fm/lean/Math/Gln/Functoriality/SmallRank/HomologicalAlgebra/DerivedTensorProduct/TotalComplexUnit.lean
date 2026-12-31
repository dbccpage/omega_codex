import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.Statements
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.FinitePushforwardRightAdjoint
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.LocalizedBifunctorShift
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.DistinguishedTriangles
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.TensorProductData
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComplexRightUnitor
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasZeroObject D]
  (T : C ⥤ D ⥤ C) [T.Additive] [∀ X, (T.obj X).Additive] (Y : D) (e : T.flip.obj Y ≅ 𝟭 C)
  (K : CochainComplex C ℤ)
  [CochainComplex.HasMapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T]

def rinv : K ⟶ CochainComplex.mapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T where
  f n := e.inv.app (K.X n) ≫ (T.obj (K.X n)).map (singleObjXSelf (ComplexShape.up ℤ) 0 Y).inv ≫
    CochainComplex.ιMapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T n 0 n (add_zero n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    simp only [assoc, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
    rw [mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) _ _ (by dsimp <;> lia),
      mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl) _ (by dsimp <;> lia)]
    simp only [single_obj_d, Functor.map_zero, zero_comp, smul_zero, Linear.comp_units_smul, comp_zero, add_zero]
    have h1 : (ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, 0) = 1 := rfl
    rw [h1, one_smul, NatTrans.naturality_assoc]
    erw [← e.inv.naturality_assoc]
    rfl

def rhom (n : ℤ) : (CochainComplex.mapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T).X n ⟶ K.X n :=
  mapBifunctorDesc (fun a b h => if hb : b = 0 then
    (T.map (K.XIsoOfEq (show a = n by have : a + b = n := h; lia)).hom).app _ ≫
      (T.obj (K.X n)).map (singleObjXIsoOfEq (ComplexShape.up ℤ) 0 Y b hb).hom ≫ e.hom.app (K.X n) else 0)

@[reassoc]
lemma iota_comp_rhom (n : ℤ) :
    CochainComplex.ιMapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T n 0 n (add_zero n) ≫ rhom T Y e K n =
      (T.obj (K.X n)).map (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom ≫ e.hom.app (K.X n) := by
  simp [rhom, singleObjXSelf]

def totalRightUnitorIso : CochainComplex.mapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T ≅ K :=
  (HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := (rinv T Y e K).f n
      inv := rhom T Y e K n
      hom_inv_id := by
        simp [rinv, iota_comp_rhom]
      inv_hom_id := by
        ext a b h
        by_cases hb : b = 0
        · subst hb
          obtain rfl : a = n := by have : a + 0 = n := h; lia
          simp [rinv, iota_comp_rhom_assoc]
        · apply IsZero.eq_of_src
          exact Functor.map_isZero _ (isZero_single_obj_X _ _ _ _ hb) }) (fun i j h => (rinv T Y e K).comm i j)).symm

lemma riso_inv_f_eq_rinv_f (n : ℤ) : (totalRightUnitorIso T Y e K).inv.f n = (rinv T Y e K).f n := rfl

@[reassoc]
lemma iota_comp_riso_hom_f (n : ℤ) :
    CochainComplex.ιMapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T n 0 n (add_zero n) ≫
      (totalRightUnitorIso T Y e K).hom.f n = (T.obj (K.X n)).map (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom ≫ e.hom.app (K.X n) :=
  iota_comp_rhom T Y e K n

variable {K} in
lemma totalRightUnitorIso_inv_naturality {K' : CochainComplex C ℤ} [CochainComplex.HasMapBifunctor K' ((single D (ComplexShape.up ℤ) 0).obj Y) T]
    (a : K ⟶ K') : a ≫ (totalRightUnitorIso T Y e K').inv =
      (totalRightUnitorIso T Y e K).inv ≫ mapBifunctorMap a (𝟙 _) T (ComplexShape.up ℤ) := by
  ext n
  simp only [comp_f, riso_inv_f_eq_rinv_f, rinv, assoc, ι_mapBifunctorMap, id_f]
  symm
  have h1 : (T.obj (K'.X n)).map (𝟙 (((single D (ComplexShape.up ℤ) 0).obj Y).X 0)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have h2 := (T.map (a.f n)).naturality (singleObjXSelf (ComplexShape.up ℤ) 0 Y).inv
  have h3 := e.inv.naturality (a.f n)
  simp only [Functor.id_map, Functor.flip_obj_map] at h3
  rw [h1, id_comp, reassoc_of% h2, ← reassoc_of% h3]

variable {K} in
@[reassoc]
lemma riso_naturality {K' : CochainComplex C ℤ} [CochainComplex.HasMapBifunctor K' ((single D (ComplexShape.up ℤ) 0).obj Y) T]
    (a : K ⟶ K') : mapBifunctorMap a (𝟙 _) T (ComplexShape.up ℤ) ≫ (totalRightUnitorIso T Y e K').hom = (totalRightUnitorIso T Y e K).hom ≫ a := by
  rw [← cancel_mono (totalRightUnitorIso T Y e K').inv, assoc, Iso.hom_inv_id, comp_id, assoc, totalRightUnitorIso_inv_naturality, Iso.hom_inv_id_assoc]

end EtaleDuality.B.TotalComplexRightUnitor
end
end
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComplexImageComparison
variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
  (Φ : C ⥤ C') [Φ.Additive] [PreservesColimitsOfSize.{0, 0} Φ]
  (F : C ⥤ C ⥤ C) (F' : C' ⥤ C' ⥤ C') [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive]

structure BifunctorCommutation where
  e : ∀ A B : C, Φ.obj ((F.obj A).obj B) ≅ (F'.obj (Φ.obj A)).obj (Φ.obj B)
  e₁ : ∀ {A A' : C} (a : A ⟶ A') (B : C),
    Φ.map ((F.map a).app B) ≫ (e A' B).hom = (e A B).hom ≫ (F'.map (Φ.map a)).app _
  e₂ : ∀ (A : C) {B B' : C} (b : B ⟶ B'),
    Φ.map ((F.obj A).map b) ≫ (e A B').hom = (e A B).hom ≫ (F'.obj _).map (Φ.map b)

variable {Φ F F'} (m : BifunctorCommutation Φ F F')

@[reassoc]
lemma BifunctorCommutation.e₁' {A A' : C} (a : A ⟶ A') (B : C) :
    (m.e A B).inv ≫ Φ.map ((F.map a).app B) = (F'.map (Φ.map a)).app _ ≫ (m.e A' B).inv := by
  rw [Iso.inv_comp_eq, ← assoc, ← m.e₁, assoc, Iso.hom_inv_id, comp_id]

@[reassoc]
lemma BifunctorCommutation.e₂' (A : C) {B B' : C} (b : B ⟶ B') :
    (m.e A B).inv ≫ Φ.map ((F.obj A).map b) = (F'.obj _).map (Φ.map b) ≫ (m.e A B').inv := by
  rw [Iso.inv_comp_eq, ← assoc, ← m.e₂, assoc, Iso.hom_inv_id, comp_id]

variable (K L : CochainComplex C ℤ)

def ei (a b : ℤ) : (F'.obj (((Φ.mapHomologicalComplex _).obj K).X a)).obj
    (((Φ.mapHomologicalComplex _).obj L).X b) ⟶ Φ.obj ((F.obj (K.X a)).obj (L.X b)) := (m.e _ _).inv

def eh (a b : ℤ) : Φ.obj ((F.obj (K.X a)).obj (L.X b)) ⟶ (F'.obj (((Φ.mapHomologicalComplex _).obj K).X a)).obj
    (((Φ.mapHomologicalComplex _).obj L).X b) := (m.e _ _).hom

@[reassoc (attr := simp)]
lemma eh_comp_ei_eq_id (a b : ℤ) : eh m K L a b ≫ ei m K L a b = 𝟙 _ := (m.e _ _).hom_inv_id

@[reassoc (attr := simp)]
lemma ei_comp_eh_eq_id (a b : ℤ) : ei m K L a b ≫ eh m K L a b = 𝟙 _ := (m.e _ _).inv_hom_id

@[reassoc]
lemma ei_comm_d_left (a a' b : ℤ) : ei m K L a b ≫ Φ.map ((F.map (K.d a a')).app (L.X b)) =
    (F'.map (((Φ.mapHomologicalComplex _).obj K).d a a')).app _ ≫ ei m K L a' b := m.e₁' _ _

@[reassoc]
lemma ei_comm_d_right (a b b' : ℤ) : ei m K L a b ≫ Φ.map ((F.obj (K.X a)).map (L.d b b')) =
    (F'.obj _).map (((Φ.mapHomologicalComplex _).obj L).d b b') ≫ ei m K L a b' := m.e₂' _ _

variable [CochainComplex.HasMapBifunctor K L F]
  [CochainComplex.HasMapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F']

def pι (a b n : ℤ) (h : a + b = n) : Φ.obj ((F.obj (K.X a)).obj (L.X b)) ⟶
    ((Φ.mapHomologicalComplex _).obj (CochainComplex.mapBifunctor K L F)).X n :=
  Φ.map (CochainComplex.ιMapBifunctor K L F a b n h)

lemma pι_d (a b n : ℤ) (h : a + b = n) :
    pι K L a b n h ≫ ((Φ.mapHomologicalComplex _).obj (CochainComplex.mapBifunctor K L F)).d n (n + 1) =
      ((ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) •
        Φ.map ((F.map (K.d a (a + 1))).app (L.X b)) ≫ pι K L (a + 1) b (n + 1) (by lia)) +
      ((ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) •
        Φ.map ((F.obj (K.X a)).map (L.d b (b + 1))) ≫ pι K L a (b + 1) (n + 1) (by lia)) := by
  change Φ.map _ ≫ Φ.map _ = _
  rw [← Φ.map_comp, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl) _ _ (by dsimp; lia),
    mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl) _ (by dsimp; lia),
    Φ.map_add, Functor.map_units_smul, Functor.map_units_smul, Φ.map_comp, Φ.map_comp]
  rfl

def inv : CochainComplex.mapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F' ⟶
    (Φ.mapHomologicalComplex _).obj (CochainComplex.mapBifunctor K L F) where
  f n := mapBifunctorDesc (fun a b h => ei m K L a b ≫ pι K L a b n h)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext a b h
    have h' : a + b = i := h
    rw [ι_mapBifunctorDesc_assoc, assoc, pι_d]
    simp only [mapBifunctor.d_eq, Preadditive.comp_add, Preadditive.add_comp, mapBifunctor.ι_D₁_assoc,
      mapBifunctor.ι_D₂_assoc]
    rw [mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl) _ _ (by dsimp; lia),
      mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl) _ (by dsimp; lia)]
    simp only [Linear.comp_units_smul, Linear.units_smul_comp, assoc, ι_mapBifunctorDesc, ei_comm_d_left_assoc, ei_comm_d_right_assoc]

def isc (n : ℤ) : IsColimit (Cofan.mk (((Φ.mapHomologicalComplex _).obj (CochainComplex.mapBifunctor K L F)).X n)
    (fun x : ((ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⁻¹' {n}) =>
      pι K L x.1.1 x.1.2 n x.2)) :=
  isColimitCofanMkObjOfIsColimit Φ _
    (fun x : ((ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⁻¹' {n}) =>
      CochainComplex.ιMapBifunctor K L F x.1.1 x.1.2 n x.2)
    (GradedObject.isColimitCofanMapObj
      (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L).toGradedObject
      (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) n)

lemma ext {n : ℤ} {A : C'} (u v : ((Φ.mapHomologicalComplex _).obj (CochainComplex.mapBifunctor K L F)).X n ⟶ A)
    (h : ∀ a b (h : a + b = n), pι K L a b n h ≫ u = pι K L a b n h ≫ v) : u = v :=
  Cofan.IsColimit.hom_ext (isc K L n) _ _ (fun ⟨⟨a, b⟩, hx⟩ => h a b hx)

def totalComparisonHomAt (n : ℤ) : ((Φ.mapHomologicalComplex _).obj (CochainComplex.mapBifunctor K L F)).X n ⟶
    (CochainComplex.mapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F').X n :=
  Cofan.IsColimit.desc (isc K L n) (fun x => eh m K L x.1.1 x.1.2 ≫
    CochainComplex.ιMapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F'
      x.1.1 x.1.2 n x.2)

@[reassoc]
lemma ι_totalComparisonHomAt (a b n : ℤ) (h : a + b = n) :
    pι K L a b n h ≫ totalComparisonHomAt m K L n = eh m K L a b ≫
      CochainComplex.ιMapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F'
        a b n h :=
  Cofan.IsColimit.fac (isc K L n) _ ⟨⟨a, b⟩, h⟩

def iso : (Φ.mapHomologicalComplex _).obj (CochainComplex.mapBifunctor K L F) ≅
    CochainComplex.mapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F' :=
  (HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := (inv m K L).f n
      inv := totalComparisonHomAt m K L n
      hom_inv_id := by
        ext a b h
        simp [inv, ι_totalComparisonHomAt]
      inv_hom_id := by
        apply ext
        intro a b h
        simp [inv, ι_totalComparisonHomAt_assoc] }) (fun i j h => (inv m K L).comm i j)).symm

@[reassoc]
lemma ι_iso (a b n : ℤ) (h : a + b = n) :
    pι K L a b n h ≫ (iso m K L).hom.f n = eh m K L a b ≫
      CochainComplex.ιMapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F'
        a b n h :=
  ι_totalComparisonHomAt m K L a b n h

end EtaleDuality.B.TotalComplexImageComparison
end
end
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComparisonNaturality
open TotalComplexImageComparison
variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
  {Φ : C ⥤ C'} [Φ.Additive] [PreservesColimitsOfSize.{0, 0} Φ]
  {F : C ⥤ C ⥤ C} {F' : C' ⥤ C' ⥤ C'} [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive] (m : BifunctorCommutation Φ F F')

lemma e₁₂ {A A' B B' : C} (x : A ⟶ A') (y : B ⟶ B') :
    Φ.map ((F.map x).app B ≫ (F.obj A').map y) ≫ (m.e A' B').hom =
      (m.e A B).hom ≫ (F'.map (Φ.map x)).app _ ≫ (F'.obj _).map (Φ.map y) := by
  rw [Φ.map_comp, assoc, m.e₂, reassoc_of% (m.e₁ x B)]

lemma eh_naturality {K K' L L' : CochainComplex C ℤ} (a : K ⟶ K') (b : L ⟶ L') (p q : ℤ) :
    Φ.map ((F.map (a.f p)).app (L.X q) ≫ (F.obj (K'.X p)).map (b.f q)) ≫ eh m K' L' p q =
      eh m K L p q ≫ (F'.map (((Φ.mapHomologicalComplex _).map a).f p)).app _ ≫
        (F'.obj _).map (((Φ.mapHomologicalComplex _).map b).f q) := by
  exact e₁₂ m (a.f p) (b.f q)

variable [∀ K L : CochainComplex C ℤ, CochainComplex.HasMapBifunctor K L F]
  [∀ K L : CochainComplex C' ℤ, CochainComplex.HasMapBifunctor K L F']

lemma pι_map {K K' L L' : CochainComplex C ℤ} (a : K ⟶ K') (b : L ⟶ L') (p q n : ℤ) (h : p + q = n) :
    pι K L p q n h ≫ ((Φ.mapHomologicalComplex _).map (mapBifunctorMap a b F (ComplexShape.up ℤ))).f n =
      Φ.map ((F.map (a.f p)).app (L.X q) ≫ (F.obj (K'.X p)).map (b.f q)) ≫ pι K' L' p q n h := by
  change Φ.map _ ≫ Φ.map _ = _
  rw [← Φ.map_comp, ι_mapBifunctorMap, ← assoc, Φ.map_comp]
  rfl

lemma iso_nat {K K' L L' : CochainComplex C ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    (Φ.mapHomologicalComplex _).map (mapBifunctorMap a b F (ComplexShape.up ℤ)) ≫ (iso m K' L').hom =
      (iso m K L).hom ≫ mapBifunctorMap ((Φ.mapHomologicalComplex _).map a)
        ((Φ.mapHomologicalComplex _).map b) F' (ComplexShape.up ℤ) := by
  ext n : 1
  apply TotalComplexImageComparison.ext
  intro p q h
  rw [comp_f, comp_f, reassoc_of% (pι_map a b p q n h), ι_iso, ι_iso_assoc, ι_mapBifunctorMap,
    reassoc_of% (eh_naturality m a b p q)]

end EtaleDuality.B.TotalComparisonNaturality
end
end
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComparisonUnit
open TotalComplexImageComparison
section Lemmas₂
variable {D : Type*} [Category* D]

lemma comp_eq_of_comm_sq {A B A' E G : D} {a : A ⟶ B} {c : B ⟶ E} {c' : A ⟶ A'} {b : A' ⟶ E} {f : E ⟶ G} {g : A' ⟶ G}
    (h₁ : a ≫ c = c' ≫ b) (h₂ : b ≫ f = g) : a ≫ c ≫ f = c' ≫ g := by
  rw [reassoc_of% h₁, h₂]

lemma sw₃ {A B B₁ B₂ B₃ B₄ B₅ B₆ B₇ G : D} {a : A ⟶ B₁} {x : B₁ ⟶ B₂} {u : A ⟶ B} {b : B ⟶ B₂} {i : B₂ ⟶ B₃}
    {v : B ⟶ B₄} {w : B₄ ⟶ B₃} {m₁ : B₃ ⟶ B₅} {m₂ : B₅ ⟶ G} {s₁ : B₄ ⟶ B₆} {s₂ : B₆ ⟶ B₇} {s₃ : B₇ ⟶ G}
    (h₁ : a ≫ x = u ≫ b) (h₂ : b ≫ i = v ≫ w) (h₃ : w ≫ m₁ ≫ m₂ = s₁ ≫ s₂ ≫ s₃) :
    a ≫ x ≫ i ≫ m₁ ≫ m₂ = u ≫ v ≫ s₁ ≫ s₂ ≫ s₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
end Lemmas₂
section cmp
variable {C C' C'' : Type*} [Category* C] [Category* C'] [Category* C''] [Preadditive C] [Preadditive C']
  [Preadditive C''] {Φ₁ : C ⥤ C'} {Φ₂ : C' ⥤ C''} {Φ : C ⥤ C''} [Φ₁.Additive] [Φ₂.Additive] [Φ.Additive]
  [PreservesColimitsOfSize.{0, 0} Φ₁] [PreservesColimitsOfSize.{0, 0} Φ₂] [PreservesColimitsOfSize.{0, 0} Φ]
  {F : C ⥤ C ⥤ C} {F' : C' ⥤ C' ⥤ C'} {F'' : C'' ⥤ C'' ⥤ C''} [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive] [F''.Additive] [∀ X, (F''.obj X).Additive]
  [∀ K L : CochainComplex C ℤ, CochainComplex.HasMapBifunctor K L F]
  [∀ K L : CochainComplex C' ℤ, CochainComplex.HasMapBifunctor K L F']
  [∀ K L : CochainComplex C'' ℤ, CochainComplex.HasMapBifunctor K L F'']
  (m₁ : BifunctorCommutation Φ₁ F F') (m₂ : BifunctorCommutation Φ₂ F' F'') (m : BifunctorCommutation Φ F F'') (c : Φ₁ ⋙ Φ₂ ≅ Φ)

lemma iso_cmp (hc : ∀ A B : C, c.hom.app ((F.obj A).obj B) ≫ (m.e A B).hom =
      Φ₂.map (m₁.e A B).hom ≫ (m₂.e _ _).hom ≫ (F''.map (c.hom.app A)).app _ ≫ (F''.obj _).map (c.hom.app B))
    (K L : CochainComplex C ℤ) :
    (Functor.mapHomologicalComplexCompIso c _).hom.app (CochainComplex.mapBifunctor K L F) ≫ (iso m K L).hom =
      (Φ₂.mapHomologicalComplex _).map (iso m₁ K L).hom ≫ (iso m₂ _ _).hom ≫
        mapBifunctorMap ((Functor.mapHomologicalComplexCompIso c _).hom.app K) (𝟙 _) F'' (ComplexShape.up ℤ) ≫
        mapBifunctorMap (𝟙 _) ((Functor.mapHomologicalComplexCompIso c _).hom.app L) F'' (ComplexShape.up ℤ) := by
  ext n : 1
  apply TotalComplexImageComparison.ext (Φ := Φ₁ ⋙ Φ₂) (F := F)
  intro p q h
  have e1 : pι (Φ := Φ₁ ⋙ Φ₂) K L p q n h ≫ c.hom.app ((CochainComplex.mapBifunctor K L F).X n) =
      c.hom.app _ ≫ pι (Φ := Φ) K L p q n h := c.hom.naturality _
  have e2 : pι (Φ := Φ₁ ⋙ Φ₂) K L p q n h ≫ ((Φ₂.mapHomologicalComplex _).map (iso m₁ K L).hom).f n =
      Φ₂.map (eh m₁ K L p q) ≫ pι (Φ := Φ₂) _ _ p q n h := by
    have e0 : Φ₁.map (CochainComplex.ιMapBifunctor K L F p q n h) ≫ (iso m₁ K L).hom.f n = _ := ι_iso m₁ K L p q n h
    exact (Φ₂.map_comp _ _).symm.trans ((congrArg Φ₂.map e0).trans (Φ₂.map_comp _ _))
  have e4 := reassoc_of% (hc (K.X p) (L.X q))
  have e5 := ι_iso m₂ ((Φ₁.mapHomologicalComplex _).obj K) ((Φ₁.mapHomologicalComplex _).obj L) p q n h
  have e6 : CochainComplex.ιMapBifunctor ((Φ₂.mapHomologicalComplex _).obj ((Φ₁.mapHomologicalComplex _).obj K))
      ((Φ₂.mapHomologicalComplex _).obj ((Φ₁.mapHomologicalComplex _).obj L)) F'' p q n h ≫
      (mapBifunctorMap ((Functor.mapHomologicalComplexCompIso c _).hom.app K) (𝟙 _) F'' (ComplexShape.up ℤ)).f n ≫
      (mapBifunctorMap (𝟙 _) ((Functor.mapHomologicalComplexCompIso c _).hom.app L) F'' (ComplexShape.up ℤ)).f n =
      (F''.map (c.hom.app (K.X p))).app _ ≫ (F''.obj _).map (c.hom.app (L.X q)) ≫
        CochainComplex.ιMapBifunctor ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L)
          F'' p q n h := by
    rw [ι_mapBifunctorMap_assoc, ι_mapBifunctorMap]
    simp only [id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, id_comp]
    rfl
  exact (comp_eq_of_comm_sq e1 (ι_iso m K L p q n h)).trans ((e4 _).trans (sw₃ e2 e5 e6).symm)
end cmp
section idn
variable {C : Type*} [Category* C] [Preadditive C] {Φ : C ⥤ C} [Φ.Additive] [PreservesColimitsOfSize.{0, 0} Φ]
  {F : C ⥤ C ⥤ C} [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K L : CochainComplex C ℤ, CochainComplex.HasMapBifunctor K L F] (m : BifunctorCommutation Φ F F) (i : Φ ≅ 𝟭 C)

abbrev ic : Φ.mapHomologicalComplex (ComplexShape.up ℤ) ≅ 𝟭 _ :=
  NatIso.mapHomologicalComplex i _ ≪≫ Functor.mapHomologicalComplexIdIso _ _

lemma ic_hom_app_f (K : CochainComplex C ℤ) (n : ℤ) : ((ic i).hom.app K).f n = i.hom.app (K.X n) := by
  change i.hom.app (K.X n) ≫ 𝟙 _ = _
  exact comp_id _

lemma iso_id (hi : ∀ A B : C, (m.e A B).hom ≫ (F.map (i.hom.app A)).app _ ≫ (F.obj _).map (i.hom.app B) =
      i.hom.app ((F.obj A).obj B)) (K L : CochainComplex C ℤ) :
    (iso m K L).hom ≫ mapBifunctorMap ((ic i).hom.app K) (𝟙 _) F (ComplexShape.up ℤ) ≫
      mapBifunctorMap (𝟙 _) ((ic i).hom.app L) F (ComplexShape.up ℤ) =
      (ic i).hom.app (CochainComplex.mapBifunctor K L F) := by
  ext n : 1
  apply TotalComplexImageComparison.ext
  intro p q h
  have e1 : pι (Φ := Φ) K L p q n h ≫ ((ic i).hom.app (CochainComplex.mapBifunctor K L F)).f n =
      i.hom.app _ ≫ CochainComplex.ιMapBifunctor K L F p q n h := by
    rw [ic_hom_app_f]
    exact i.hom.naturality (CochainComplex.ιMapBifunctor K L F p q n h)
  have e2 := hi (K.X p) (L.X q) =≫ CochainComplex.ιMapBifunctor K L F p q n h
  simp only [assoc] at e2
  refine Eq.trans ?_ e1.symm
  simp only [comp_f]
  rw [ι_iso_assoc, ι_mapBifunctorMap_assoc, ι_mapBifunctorMap]
  simp only [id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, id_comp, ic_hom_app_f]
  exact e2
end idn
section unit
variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C'] [HasZeroObject C]
  [HasZeroObject C'] {Φ : C ⥤ C'} [Φ.Additive] [PreservesColimitsOfSize.{0, 0} Φ]
  {F : C ⥤ C ⥤ C} {F' : C' ⥤ C' ⥤ C'} [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive]
  [∀ K L : CochainComplex C ℤ, CochainComplex.HasMapBifunctor K L F]
  [∀ K L : CochainComplex C' ℤ, CochainComplex.HasMapBifunctor K L F']
  (m : BifunctorCommutation Φ F F') {Y : C} {Y' : C'} (e : F.flip.obj Y ≅ 𝟭 C) (e' : F'.flip.obj Y' ≅ 𝟭 C') (u : Φ.obj Y ≅ Y')

abbrev uc : (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((single C (ComplexShape.up ℤ) 0).obj Y) ≅
    (single C' (ComplexShape.up ℤ) 0).obj Y' :=
  (singleMapHomologicalComplex Φ (ComplexShape.up ℤ) 0).app _ ≪≫ (single _ _ 0).mapIso u

lemma chain {A A₁ B D D₁ D₂ G : C'} {x : B ⟶ D₁} {y : D₁ ⟶ D} {z : B ⟶ D₂} {w : D₂ ⟶ D} {t : A ⟶ A₁}
    {e₁ : A₁ ⟶ D₂} {e₀ : A ⟶ B} {g : D ⟶ G} {r : A₁ ⟶ G} (h₅ : x ≫ y = z ≫ w) (h₆ : t ≫ e₁ = e₀ ≫ z)
    (h₇ : e₁ ≫ w ≫ g = r) : e₀ ≫ x ≫ y ≫ g = t ≫ r := by
  rw [reassoc_of% h₅, ← reassoc_of% h₆, h₇]

lemma cancel₂ {A B B' D E : C'} (a : A ⟶ B) (i : B' ≅ B) (b : B ⟶ D) (j : E ≅ D) :
    ((a ≫ i.inv) ≫ i.hom ≫ b ≫ j.inv) ≫ j.hom = a ≫ b := by simp

lemma auxiliary_map_property₂ : (uc (Φ := Φ) u).hom.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Y').hom =
    Φ.map (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom ≫ u.hom := by
  have h1 := singleMapHomologicalComplex_hom_app_self Φ (ComplexShape.up ℤ) 0 Y
  have h2 := single_map_f_self (ComplexShape.up ℤ) 0 u.hom
  change (((singleMapHomologicalComplex Φ (ComplexShape.up ℤ) 0).hom.app Y).f 0 ≫
    ((single C' (ComplexShape.up ℤ) 0).map u.hom).f 0) ≫ _ = _
  rw [h1, h2]
  exact cancel₂ _ _ _ _

lemma iso_unit (hu : ∀ A : C, (m.e A Y).hom ≫ (F'.obj _).map u.hom ≫ e'.hom.app _ = Φ.map (e.hom.app A))
    (K : CochainComplex C ℤ) :
    (iso m K ((single C (ComplexShape.up ℤ) 0).obj Y)).hom ≫
      mapBifunctorMap (𝟙 _) (uc u).hom F' (ComplexShape.up ℤ) ≫ (TotalComplexRightUnitor.totalRightUnitorIso F' Y' e' _).hom =
      (Φ.mapHomologicalComplex _).map (TotalComplexRightUnitor.totalRightUnitorIso F Y e K).hom := by
  ext n : 1
  apply TotalComplexImageComparison.ext
  intro p q h
  by_cases hq : q = 0
  · subst hq
    obtain rfl : p = n := by have : p + 0 = n := h; lia
    have a3 : Φ.map (CochainComplex.ιMapBifunctor K ((single C (ComplexShape.up ℤ) 0).obj Y) F p 0 p h) ≫
        Φ.map ((TotalComplexRightUnitor.totalRightUnitorIso F Y e K).hom.f p) = Φ.map ((F.obj (K.X p)).map (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom) ≫
          Φ.map (e.hom.app (K.X p)) := by
      rw [← Φ.map_comp, ← Φ.map_comp]
      exact congrArg Φ.map (TotalComplexRightUnitor.iota_comp_riso_hom_f F Y e K p)
    refine Eq.trans ?_ a3.symm
    rw [comp_f, comp_f, ι_iso_assoc, ι_mapBifunctorMap_assoc]
    simp only [id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, id_comp]
    have a2 := TotalComplexRightUnitor.iota_comp_riso_hom_f F' Y' e' ((Φ.mapHomologicalComplex _).obj K) p
    erw [a2]
    have a4 := auxiliary_map_property₂ (Φ := Φ) u
    have a5 : (F'.obj (Φ.obj (K.X p))).map ((uc (Φ := Φ) u).hom.f 0) ≫
        (F'.obj (Φ.obj (K.X p))).map (singleObjXSelf (ComplexShape.up ℤ) 0 Y').hom =
        (F'.obj (Φ.obj (K.X p))).map (Φ.map (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom) ≫
          (F'.obj (Φ.obj (K.X p))).map u.hom :=
      ((F'.obj (Φ.obj (K.X p))).map_comp _ _).symm.trans
        ((congrArg (F'.obj (Φ.obj (K.X p))).map a4).trans ((F'.obj (Φ.obj (K.X p))).map_comp _ _))
    have a6 := m.e₂ (K.X p) (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom
    have a7 := hu (K.X p)
    exact chain a5 a6 a7
  · apply IsZero.eq_of_src
    exact Φ.map_isZero (Functor.map_isZero _ (isZero_single_obj_X _ _ _ _ hq))
end unit
end EtaleDuality.B.TotalComparisonUnit
end
end
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComplexShift

section sh
variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁] [HasZeroMorphisms C₂]
  [Preadditive D] (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X, (F.obj X).PreservesZeroMorphisms] [CochainComplex.HasMapBifunctor K L F]

lemma ι_sh (n a b m : ℤ) (h : a + b = m) :
    CochainComplex.ιMapBifunctor (K⟦n⟧) L F a b m h ≫ (CochainComplex.mapBifunctorShift₁Iso K L F n).hom.f m =
      CochainComplex.ιMapBifunctor K L F (a + n) b (m + n) (by lia) := by
  rw [CochainComplex.ι_mapBifunctorShift₁Iso_hom_f K L F n a b m h (a + n) (m + n) rfl rfl]
  simp only [HomologicalComplex.XIsoOfEq, CochainComplex.shiftFunctorObjXIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
  erw [F.map_id, NatTrans.id_app, id_comp, comp_id]

end sh

section unit
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasZeroObject D]
  (T : C ⥤ D ⥤ C) [T.Additive] [∀ X, (T.obj X).Additive] (Y : D) (e : T.flip.obj Y ≅ 𝟭 C)
  (K : CochainComplex C ℤ)
  [CochainComplex.HasMapBifunctor K ((single D (ComplexShape.up ℤ) 0).obj Y) T]

lemma riso_shift_comm (n : ℤ) :
    (CochainComplex.mapBifunctorShift₁Iso K ((single D (ComplexShape.up ℤ) 0).obj Y) T n).hom ≫
      (TotalComplexRightUnitor.totalRightUnitorIso T Y e K).hom⟦n⟧' = (TotalComplexRightUnitor.totalRightUnitorIso T Y e (K⟦n⟧)).hom := by
  ext m : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b h
  by_cases hb : b = 0
  · subst hb
    obtain rfl : a = m := by have : a + 0 = m := h; lia
    rw [comp_f, reassoc_of% (ι_sh K _ T n a 0 a h)]
    exact (TotalComplexRightUnitor.iota_comp_riso_hom_f T Y e K (a + n)).trans (TotalComplexRightUnitor.iota_comp_riso_hom_f T Y e (K⟦n⟧) a).symm
  · apply IsZero.eq_of_src
    exact Functor.map_isZero _ (isZero_single_obj_X _ _ _ _ hb)

end unit

section comparison
open TotalComplexImageComparison
variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
  {Φ : C ⥤ C'} [Φ.Additive] [PreservesColimitsOfSize.{0, 0} Φ]
  {F : C ⥤ C ⥤ C} {F' : C' ⥤ C' ⥤ C'} [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive] (m : BifunctorCommutation Φ F F')
  [∀ K L : CochainComplex C ℤ, CochainComplex.HasMapBifunctor K L F]
  [∀ K L : CochainComplex C' ℤ, CochainComplex.HasMapBifunctor K L F']

lemma iso_shift (K L : CochainComplex C ℤ) (n : ℤ) :
    (Φ.mapHomologicalComplex _).map (CochainComplex.mapBifunctorShift₁Iso K L F n).hom ≫
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app _ ≫ (iso m K L).hom⟦n⟧' =
    (iso m (K⟦n⟧) L).hom ≫
      mapBifunctorMap (((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K) (𝟙 _) F' (ComplexShape.up ℤ) ≫
      (CochainComplex.mapBifunctorShift₁Iso ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F' n).hom := by
  ext d : 1
  apply TotalComplexImageComparison.ext
  intro a b h
  have e1 : pι (K⟦n⟧) L a b d h ≫ ((Φ.mapHomologicalComplex _).map (CochainComplex.mapBifunctorShift₁Iso K L F n).hom).f d =
      pι K L (a + n) b (d + n) (by lia) := by
    change Φ.map _ ≫ Φ.map _ = Φ.map _
    rw [← Φ.map_comp, ι_sh]
  have e2 : pι K L (a + n) b (d + n) (by lia) ≫ (iso m K L).hom.f (d + n) = _ := ι_iso m K L (a + n) b (d + n) (by lia)
  have e3 := ι_iso m (K⟦n⟧) L a b d h
  have e4 := ι_sh ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) F' n a b d h
  simp only [comp_f, reassoc_of% e1, reassoc_of% e3, ι_mapBifunctorMap_assoc]
  simp only [Functor.mapHomologicalComplex_commShiftIso_hom_app_f, id_f]
  erw [id_comp, F'.map_id, NatTrans.id_app, id_comp, CategoryTheory.Functor.map_id, id_comp]
  exact e2.trans (congrArg (eh m K L (a + n) b ≫ ·) e4.symm)

end comparison
end EtaleDuality.B.TotalComplexShift
end
end
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComplexBimap
variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  {F G : C₁ ⥤ C₂ ⥤ D} [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [∀ X₁, (G.obj X₁).PreservesZeroMorphisms]
  {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

def bim (τ : F ⟶ G) (K : HomologicalComplex C₁ c₁) (L : HomologicalComplex C₂ c₂) :
    ((F.mapBifunctorHomologicalComplex c₁ c₂).obj K).obj L ⟶
      ((G.mapBifunctorHomologicalComplex c₁ c₂).obj K).obj L :=
  HomologicalComplex₂.homMk (fun x => (τ.app (K.X x.1)).app (L.X x.2))
    (fun i i' j _ => by
      simp only [Functor.mapBifunctorHomologicalComplex_obj_obj_d_f]
      have := NatTrans.congr_app (τ.naturality (K.d i i')) (L.X j)
      simp only [NatTrans.comp_app] at this
      exact this.symm)
    (fun i j j' _ => by
      simp only [Functor.mapBifunctorHomologicalComplex_obj_obj_X_d]
      exact ((τ.app (K.X i)).naturality (L.d j j')).symm)

variable (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]

def tmap (τ : F ⟶ G) (K : HomologicalComplex C₁ c₁) (L : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K L F c] [HasMapBifunctor K L G c] :
    mapBifunctor K L F c ⟶ mapBifunctor K L G c :=
  HomologicalComplex₂.total.map (bim τ K L) c

@[reassoc (attr := simp)]
lemma iota_comp_tmap_f (τ : F ⟶ G) (K : HomologicalComplex C₁ c₁) (L : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K L F c] [HasMapBifunctor K L G c] (i₁ : I₁) (i₂ : I₂) (j : J)
    (h : ComplexShape.π c₁ c₂ c (i₁, i₂) = j) :
    ιMapBifunctor K L F c i₁ i₂ j h ≫ (tmap c τ K L).f j =
      (τ.app (K.X i₁)).app (L.X i₂) ≫ ιMapBifunctor K L G c i₁ i₂ j h := by
  exact HomologicalComplex₂.ιTotal_map _ _ (bim τ K L) c i₁ i₂ j h

end EtaleDuality.B.TotalComplexBimap
end
end
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComplexBraiding
variable {C : Type*} [Category* C] [Preadditive C] (T : C ⥤ C ⥤ C) [T.Additive] [∀ X, (T.obj X).Additive]
  [∀ K L : CochainComplex C ℤ, CochainComplex.HasMapBifunctor K L T]
  (β : ∀ A B : C, (T.obj A).obj B ⟶ (T.obj B).obj A)
  (β_nat : ∀ {K K' L L' : C} (a : K ⟶ K') (b : L ⟶ L'),
    (T.map a).app L ≫ (T.obj K').map b ≫ β K' L' = β K L ≫ (T.map b).app K ≫ (T.obj L').map a)

def tau : T ⟶ T.flip where
  app A :=
    { app := fun B => β A B
      naturality := fun B B' b => by
        have := β_nat (𝟙 A) b
        simp at this
        simpa using this }
  naturality A A' a := by
    ext B
    have := β_nat a (𝟙 B)
    simp at this
    simpa using this

def bc (K L : CochainComplex C ℤ) : CochainComplex.mapBifunctor K L T ⟶ CochainComplex.mapBifunctor L K T :=
  TotalComplexBimap.tmap (ComplexShape.up ℤ) (tau T β β_nat) K L ≫
    (HomologicalComplex.mapBifunctorFlipIso L K T (ComplexShape.up ℤ)).hom

@[reassoc]
lemma inclusion_comp_totalBraiding (K L : CochainComplex C ℤ) (a b n : ℤ) (h : a + b = n) :
    CochainComplex.ιMapBifunctor K L T a b n h ≫ (bc T β β_nat K L).f n =
      (a * b).negOnePow • (β (K.X a) (L.X b) ≫ CochainComplex.ιMapBifunctor L K T b a n (by lia)) := by
  simp only [bc, comp_f]
  rw [TotalComplexBimap.iota_comp_tmap_f_assoc]
  erw [HomologicalComplex.ι_mapBifunctorFlipIso_hom]
  simp [mul_comm, tau]

lemma totalBraiding_comp_totalBraiding (hββ : ∀ A B : C, β A B ≫ β B A = 𝟙 _) (K L : CochainComplex C ℤ) :
    bc T β β_nat K L ≫ bc T β β_nat L K = 𝟙 _ := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b h
  rw [comp_f, inclusion_comp_totalBraiding_assoc, Linear.units_smul_comp, assoc, inclusion_comp_totalBraiding, Linear.comp_units_smul, smul_smul,
    reassoc_of% (hββ (K.X a) (L.X b)), mul_comm b a, Int.units_mul_self, one_smul, id_f, comp_id]

lemma totalBraiding_naturality {K K' L L' : CochainComplex C ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    (T.map₂CochainComplex.map a).app L ≫ (T.map₂CochainComplex.obj K').map b ≫ bc T β β_nat K' L' =
      bc T β β_nat K L ≫ (T.map₂CochainComplex.map b).app K ≫ (T.map₂CochainComplex.obj L').map a := by
  change mapBifunctorMap a (𝟙 L) T (ComplexShape.up ℤ) ≫ mapBifunctorMap (𝟙 K') b T (ComplexShape.up ℤ) ≫
      bc T β β_nat K' L' = bc T β β_nat K L ≫ mapBifunctorMap b (𝟙 K) T (ComplexShape.up ℤ) ≫
        mapBifunctorMap (𝟙 L') a T (ComplexShape.up ℤ)
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [comp_f, ι_mapBifunctorMap_assoc, inclusion_comp_totalBraiding, inclusion_comp_totalBraiding_assoc, Linear.comp_units_smul, id_f,
    Functor.map_id, NatTrans.id_app, id_comp, assoc, Linear.units_smul_comp]
  congr 1
  simp
  rw [reassoc_of% (β_nat (a.f p) (b.f q))]

end EtaleDuality.B.TotalComplexBraiding
end
end
section
open CategoryTheory Limits HomologicalComplex Category
noncomputable section
namespace EtaleDuality.B.TotalComparisonBraiding
open TotalComplexImageComparison
variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
  {Φ : C ⥤ C'} [Φ.Additive] [PreservesColimitsOfSize.{0, 0} Φ]
  {F : C ⥤ C ⥤ C} {F' : C' ⥤ C' ⥤ C'} [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive] (m : BifunctorCommutation Φ F F')
  [∀ K L : CochainComplex C ℤ, CochainComplex.HasMapBifunctor K L F]
  [∀ K L : CochainComplex C' ℤ, CochainComplex.HasMapBifunctor K L F']
  (β : ∀ A B : C, (F.obj A).obj B ⟶ (F.obj B).obj A)
  (β_nat : ∀ {K K' L L' : C} (a : K ⟶ K') (b : L ⟶ L'),
    (F.map a).app L ≫ (F.obj K').map b ≫ β K' L' = β K L ≫ (F.map b).app K ≫ (F.obj L').map a)
  (β' : ∀ A B : C', (F'.obj A).obj B ⟶ (F'.obj B).obj A)
  (β'_nat : ∀ {K K' L L' : C'} (a : K ⟶ K') (b : L ⟶ L'),
    (F'.map a).app L ≫ (F'.obj K').map b ≫ β' K' L' = β' K L ≫ (F'.map b).app K ≫ (F'.obj L').map a)

lemma mappedInclusion_comp_totalBraiding (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    pι K L p q n h ≫ ((Φ.mapHomologicalComplex _).map (TotalComplexBraiding.bc F β β_nat K L)).f n =
      (p * q).negOnePow • (Φ.map (β (K.X p) (L.X q)) ≫ pι L K q p n (by lia)) := by
  change Φ.map _ ≫ Φ.map _ = _
  rw [← Φ.map_comp, TotalComplexBraiding.inclusion_comp_totalBraiding, Functor.map_units_smul, Φ.map_comp]
  rfl

lemma totalIso_comm_totalBraiding (hμβ : ∀ A B : C, Φ.map (β A B) ≫ (m.e B A).hom = (m.e A B).hom ≫ β' _ _) (K L : CochainComplex C ℤ) :
    (Φ.mapHomologicalComplex _).map (TotalComplexBraiding.bc F β β_nat K L) ≫ (iso m L K).hom =
      (iso m K L).hom ≫ TotalComplexBraiding.bc F' β' β'_nat ((Φ.mapHomologicalComplex _).obj K) ((Φ.mapHomologicalComplex _).obj L) := by
  ext n : 1
  apply TotalComplexImageComparison.ext
  intro p q h
  have e1 : Φ.map (β (K.X p) (L.X q)) ≫ eh m L K q p = eh m K L p q ≫ β' _ _ := hμβ _ _
  rw [comp_f, comp_f, reassoc_of% (mappedInclusion_comp_totalBraiding β β_nat K L p q n h), ι_iso_assoc, TotalComplexBraiding.inclusion_comp_totalBraiding,
    Linear.units_smul_comp, assoc, ι_iso, reassoc_of% e1, Linear.comp_units_smul]

end EtaleDuality.B.TotalComparisonBraiding
end
end
section
open CategoryTheory Limits HomologicalComplex Category AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.GenericTensorComplexes
variable {Λ : Type} [Field Λ] {T : ∀ X, Sh Λ X ⥤ Sh Λ X ⥤ Sh Λ X} [∀ X, (T X).Additive] [∀ X K, ((T X).obj K).Additive]
  [∀ X (K L : Ch Λ X), CochainComplex.HasMapBifunctor K L (T X)] (t : TS (psS Λ) T)
abbrev SheafTotalComplexFunctor (T : ∀ X, Sh Λ X ⥤ Sh Λ X ⥤ Sh Λ X) [∀ X, (T X).Additive] [∀ X K, ((T X).obj K).Additive]
  [∀ X (K L : Ch Λ X), CochainComplex.HasMapBifunctor K L (T X)] (X : SmallScheme₂) : Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X :=
  (T X).map₂CochainComplex
def cm {X Y : SmallScheme₂} (f : X ⟶ Y) : TotalComplexImageComparison.BifunctorCommutation (pb Λ f) (T Y) (T X) where
  e := t.μ f
  e₁ := t.μ_nat₁ f
  e₂ := t.μ_nat₂ f
def cμ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Ch Λ Y) :
    (cpb Λ f).obj (((SheafTotalComplexFunctor T Y).obj K).obj L) ≅ ((SheafTotalComplexFunctor T X).obj ((cpb Λ f).obj K)).obj ((cpb Λ f).obj L) :=
  TotalComplexImageComparison.iso (cm t f) K L
def cβ {X : SmallScheme₂} (K L : Ch Λ X) : ((SheafTotalComplexFunctor T X).obj K).obj L ⟶ ((SheafTotalComplexFunctor T X).obj L).obj K :=
  TotalComplexBraiding.bc (T X) t.β t.β_nat K L
def eρ (X : SmallScheme₂) : (T X).flip.obj (one Λ X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => t.ρ A) (fun a => t.ρ_nat a)
def cρ {X : SmallScheme₂} (K : Ch Λ X) : ((SheafTotalComplexFunctor T X).obj K).obj ((psC Λ).o X) ≅ K :=
  TotalComplexRightUnitor.totalRightUnitorIso (T X) (one Λ X) (eρ t X) K
def MuSpecG (c : TS (psC Λ) (SheafTotalComplexFunctor T)) : Prop :=
  ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Ch Λ Y) (a b n : ℤ) (h : a + b = n),
    (pb Λ f).map (CochainComplex.ιMapBifunctor K L (T Y) a b n h) ≫ (c.μ f K L).hom.f n =
      (t.μ f (K.X a) (L.X b)).hom ≫ CochainComplex.ιMapBifunctor ((cpb Λ f).obj K) ((cpb Λ f).obj L) (T X) a b n h
end EtaleDuality.B.GenericTensorComplexes
namespace EtaleDuality.B
def GenericComplexTensorSystem (Λ : Type) [Field Λ] : Prop := ∀ (T : ∀ X, Sh Λ X ⥤ Sh Λ X ⥤ Sh Λ X) [∀ X, (T X).Additive]
  [∀ X K, ((T X).obj K).Additive] [∀ X (K L : Ch Λ X), CochainComplex.HasMapBifunctor K L (T X)] (t : TS (psS Λ) T),
  ∃ c : TS (psC Λ) (GenericTensorComplexes.SheafTotalComplexFunctor T), GenericTensorComplexes.MuSpecG t c ∧ Nonempty (TensorShiftSystem (pcC (Λ := Λ)) c)
end EtaleDuality.B
end
end
section
open CategoryTheory Limits HomologicalComplex Category AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.GenericTensorTransfer
theorem bridge (Λ : Type) [Field Λ] (H : GenericComplexTensorSystem Λ) : ComplexTensorStructureExists Λ := by
  intro h _ t
  haveI : ∀ X, (sT Λ X).Additive := fun X => h.1.a₀ X
  haveI : ∀ X K, ((sT Λ X).obj K).Additive := fun X K => h.1.a₂ X K
  haveI : ∀ X (K L : Ch Λ X), CochainComplex.HasMapBifunctor K L (sT Λ X) := fun X K L => HasTC.h (s := bs Λ h) X K L
  exact H (sT Λ) t
end EtaleDuality.B.GenericTensorTransfer
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.GenericPseudofunctorTransfer
section abstract
variable {A : SmallScheme₂ → Type 1} [∀ X, Category.{1} (A X)] [∀ X, Abelian (A X)] (p : PS A)
  [∀ {X Y : SmallScheme₂} (f : X ⟶ Y), (p.P f).Additive]
abbrev psG : PS (fun X => CochainComplex (A X) ℤ) where
  P f := (p.P f).mapHomologicalComplex _
  cmp f g fg h := Functor.mapHomologicalComplexCompIso (p.cmp f g fg h) _
  identityIso X := NatIso.mapHomologicalComplex (p.identityIso X) _ ≪≫ Functor.mapHomologicalComplexIdIso _ _
  o X := (CochainComplex.singleFunctor (A X) 0).obj (p.o X)
  u f := ((p.P f).mapCochainComplexSingleFunctor 0).app _ ≪≫ (CochainComplex.singleFunctor _ 0).mapIso (p.u f)
abbrev complexPullbackCommShift : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y), ((psG p).P f).CommShift ℤ :=
  fun f => inferInstanceAs (((p.P f).mapHomologicalComplex (ComplexShape.up ℤ)).CommShift ℤ)
end abstract
def StZ : Prop := ∀ (A : SmallScheme₂ → Type 1) [∀ X, Category.{1} (A X)] [∀ X, Abelian (A X)] (p : PS A)
  [∀ {X Y : SmallScheme₂} (f : X ⟶ Y), (p.P f).Additive] [∀ {X Y : SmallScheme₂} (f : X ⟶ Y), PreservesColimitsOfSize.{0,0} (p.P f)]
  (T : ∀ X, A X ⥤ A X ⥤ A X) [∀ X, (T X).Additive] [∀ X K, ((T X).obj K).Additive]
  [∀ X (K L : CochainComplex (A X) ℤ), CochainComplex.HasMapBifunctor K L (T X)] (t : TS p T),
  ∃ c : TS (psG p) (fun X => (T X).map₂CochainComplex),
    (∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : CochainComplex (A Y) ℤ) (a b n : ℤ) (h : a + b = n),
      (p.P f).map (CochainComplex.ιMapBifunctor K L (T Y) a b n h) ≫ (c.μ f K L).hom.f n =
      (t.μ f (K.X a) (L.X b)).hom ≫ CochainComplex.ιMapBifunctor (((psG p).P f).obj K) (((psG p).P f).obj L) (T X) a b n h) ∧
    Nonempty (TensorShiftSystem (complexPullbackCommShift p) c)
set_option profiler true in
theorem bridge (H : StZ) (Λ : Type) [Field Λ] : GenericComplexTensorSystem Λ := by
  intro T _ _ _ t
  haveI : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y), ((psS Λ).P f).Additive := fun f => inferInstanceAs (pb Λ f).Additive
  haveI : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y), PreservesColimitsOfSize.{0,0} ((psS Λ).P f) :=
    fun f => (etalePullbackPushAdj Λ f).leftAdjoint_preservesColimits
  exact H (fun X => Sh Λ X) (psS Λ) T t
end EtaleDuality.B.GenericPseudofunctorTransfer
end
end
section
open CategoryTheory Limits HomologicalComplex Category AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.GenericTensoratorCompat
open GenericPseudofunctorTransfer
variable {A : SmallScheme₂ → Type 1} [∀ X, Category.{1} (A X)] [∀ X, Abelian (A X)] {p : PS A}
  [∀ {X Y : SmallScheme₂} (f : X ⟶ Y), (p.P f).Additive] [∀ {X Y : SmallScheme₂} (f : X ⟶ Y), PreservesColimitsOfSize.{0,0} (p.P f)]
  {T : ∀ X, A X ⥤ A X ⥤ A X} [∀ X, (T X).Additive] [∀ X K, ((T X).obj K).Additive]
  [∀ X (K L : CochainComplex (A X) ℤ), CochainComplex.HasMapBifunctor K L (T X)] (t : TS p T)

abbrev FamilyTotalComplexFunctor (T : ∀ X, A X ⥤ A X ⥤ A X) [∀ X, (T X).Additive] [∀ X K, ((T X).obj K).Additive]
  [∀ X (K L : CochainComplex (A X) ℤ), CochainComplex.HasMapBifunctor K L (T X)] (X : SmallScheme₂) :
    CochainComplex (A X) ℤ ⥤ CochainComplex (A X) ℤ ⥤ CochainComplex (A X) ℤ :=
  (T X).map₂CochainComplex

def cm {X Y : SmallScheme₂} (f : X ⟶ Y) : TotalComplexImageComparison.BifunctorCommutation (p.P f) (T Y) (T X) where
  e := t.μ f
  e₁ := t.μ_nat₁ f
  e₂ := t.μ_nat₂ f

def cμ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : CochainComplex (A Y) ℤ) :
    ((psG p).P f).obj (((FamilyTotalComplexFunctor T Y).obj K).obj L) ≅ ((FamilyTotalComplexFunctor T X).obj (((psG p).P f).obj K)).obj (((psG p).P f).obj L) :=
  TotalComplexImageComparison.iso (cm t f) K L

def cβ {X : SmallScheme₂} (K L : CochainComplex (A X) ℤ) : ((FamilyTotalComplexFunctor T X).obj K).obj L ⟶ ((FamilyTotalComplexFunctor T X).obj L).obj K :=
  TotalComplexBraiding.bc (T X) t.β t.β_nat K L

def eρ (X : SmallScheme₂) : (T X).flip.obj (p.o X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun B => t.ρ B) (fun a => t.ρ_nat a)

def cρ {X : SmallScheme₂} (K : CochainComplex (A X) ℤ) : ((FamilyTotalComplexFunctor T X).obj K).obj ((psG p).o X) ≅ K :=
  TotalComplexRightUnitor.totalRightUnitorIso (T X) (p.o X) (eρ t X) K

lemma fμnat₁ {X Y : SmallScheme₂} (f : X ⟶ Y) {K K' : CochainComplex (A Y) ℤ} (a : K ⟶ K') (L : CochainComplex (A Y) ℤ) :
    ((psG p).P f).map (((FamilyTotalComplexFunctor T Y).map a).app L) ≫ (cμ t f K' L).hom =
      (cμ t f K L).hom ≫ ((FamilyTotalComplexFunctor T X).map (((psG p).P f).map a)).app _ := by
  have := TotalComparisonNaturality.iso_nat (cm t f) a (𝟙 L)
  rw [CategoryTheory.Functor.map_id] at this
  exact this

lemma fμnat₂ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : CochainComplex (A Y) ℤ) {L L' : CochainComplex (A Y) ℤ} (b : L ⟶ L') :
    ((psG p).P f).map (((FamilyTotalComplexFunctor T Y).obj K).map b) ≫ (cμ t f K L').hom =
      (cμ t f K L).hom ≫ ((FamilyTotalComplexFunctor T X).obj _).map (((psG p).P f).map b) := by
  have := TotalComparisonNaturality.iso_nat (cm t f) (𝟙 K) b
  rw [CategoryTheory.Functor.map_id] at this
  exact this

lemma fμβ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : CochainComplex (A Y) ℤ) :
    ((psG p).P f).map (cβ t K L) ≫ (cμ t f L K).hom = (cμ t f K L).hom ≫ cβ t _ _ :=
  TotalComparisonBraiding.totalIso_comm_totalBraiding (cm t f) _ t.β_nat _ t.β_nat (fun B C => t.μ_β f B C) K L

lemma fμρ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : CochainComplex (A Y) ℤ) :
    (cμ t f K ((psG p).o Y)).hom ≫ ((FamilyTotalComplexFunctor T X).obj _).map ((psG p).u f).hom ≫ (cρ t _).hom =
      ((psG p).P f).map (cρ t K).hom :=
  TotalComparisonUnit.iso_unit (cm t f) (eρ t Y) (eρ t X) (p.u f) (fun B => t.μ_ρ f B) K

lemma fμcmp {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K L : CochainComplex (A Z) ℤ) :
    ((psG p).cmp f g fg h).hom.app (((FamilyTotalComplexFunctor T Z).obj K).obj L) ≫ (cμ t fg K L).hom =
      ((psG p).P f).map (cμ t g K L).hom ≫ (cμ t f _ _).hom ≫ ((FamilyTotalComplexFunctor T X).map (((psG p).cmp f g fg h).hom.app K)).app _ ≫
        ((FamilyTotalComplexFunctor T X).obj _).map (((psG p).cmp f g fg h).hom.app L) :=
  TotalComparisonUnit.iso_cmp (cm t g) (cm t f) (cm t fg) (p.cmp f g fg h) (fun B C => t.μ_cmp f g fg h B C) K L

lemma fμid {X : SmallScheme₂} (K L : CochainComplex (A X) ℤ) :
    (cμ t (𝟙 X) K L).hom ≫ ((FamilyTotalComplexFunctor T X).map (((psG p).identityIso X).hom.app K)).app _ ≫
      ((FamilyTotalComplexFunctor T X).obj _).map (((psG p).identityIso X).hom.app L) = ((psG p).identityIso X).hom.app (((FamilyTotalComplexFunctor T X).obj K).obj L) :=
  TotalComparisonUnit.iso_id (cm t (𝟙 X)) (p.identityIso X) (fun B C => t.μ_id B C) K L

def cT : TS (psG p) (FamilyTotalComplexFunctor T) where
  β := cβ t
  β_nat := TotalComplexBraiding.totalBraiding_naturality _ _ t.β_nat
  β_β := TotalComplexBraiding.totalBraiding_comp_totalBraiding _ _ t.β_nat (fun B C => t.β_β B C)
  ρ := cρ t
  ρ_nat := TotalComplexRightUnitor.riso_naturality _ _ _
  μ := cμ t
  μ_nat₁ := fμnat₁ t
  μ_nat₂ := fμnat₂ t
  μ_β := fμβ t
  μ_ρ := fμρ t
  μ_cmp := fμcmp t
  μ_id := fμid t

abbrev cs {X : SmallScheme₂} (L : CochainComplex (A X) ℤ) : ((FamilyTotalComplexFunctor T X).flip.obj L).CommShift ℤ := inferInstance

def complexTensorShiftSystem : TensorShiftSystem (complexPullbackCommShift p) (cT t) where
  cs := cs
  cs_nat _ := inferInstance
  cs_ρ K n := TotalComplexShift.riso_shift_comm (T _) (p.o _) (eρ t _) K n
  cs_μ f K L n := TotalComplexShift.iso_shift (cm t f) K L n

end EtaleDuality.B.GenericTensoratorCompat
namespace EtaleDuality.B.GenericPseudofunctorTransfer
theorem stZ : StZ := by
  intro A _ _ p _ _ T _ _ _ t
  exact ⟨GenericTensoratorCompat.cT t, fun f K L a b n h => TotalComplexImageComparison.ι_iso (GenericTensoratorCompat.cm t f) K L a b n h, ⟨GenericTensoratorCompat.complexTensorShiftSystem t⟩⟩
end EtaleDuality.B.GenericPseudofunctorTransfer
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
theorem complexTensorStructureExists_holds (Λ : Type) [Field Λ] : ComplexTensorStructureExists Λ := GenericTensorTransfer.bridge Λ (GenericPseudofunctorTransfer.bridge GenericPseudofunctorTransfer.stZ Λ)
end EtaleDuality.B
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleDuality.B.QuasiIsoTensorTransfer
variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  (TA : A ⥤ A ⥤ A) (TB : B ⥤ B ⥤ B) [TA.Additive] [∀ a, (TA.obj a).Additive] [TB.Additive] [∀ b, (TB.obj b).Additive]
  (F : A ⥤ B) [F.Additive]
  (μ : ∀ a b : A, F.obj ((TA.obj a).obj b) ≅ (TB.obj (F.obj a)).obj (F.obj b))
  [∀ K L : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctor K L TA (.up ℤ)]
  [∀ K L : CochainComplex B ℤ, HomologicalComplex.HasMapBifunctor K L TB (.up ℤ)]

abbrev fc (K : CochainComplex A ℤ) : CochainComplex B ℤ := (F.mapHomologicalComplex _).obj K

variable {TA TB F μ}
omit [F.Additive] [∀ K L : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctor K L TA (.up ℤ)]
  [∀ K L : CochainComplex B ℤ, HomologicalComplex.HasMapBifunctor K L TB (.up ℤ)] in
theorem inv₁ (μ₁ : ∀ {a a' : A} (f : a ⟶ a') (b : A), F.map ((TA.map f).app b) ≫ (μ a' b).hom = (μ a b).hom ≫ (TB.map (F.map f)).app _)
    {a a' : A} (f : a ⟶ a') (b : A) : (μ a b).inv ≫ F.map ((TA.map f).app b) = (TB.map (F.map f)).app _ ≫ (μ a' b).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← μ₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [F.Additive] [∀ K L : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctor K L TA (.up ℤ)]
  [∀ K L : CochainComplex B ℤ, HomologicalComplex.HasMapBifunctor K L TB (.up ℤ)] in
theorem inv₂ (μ₂ : ∀ (a : A) {b b' : A} (g : b ⟶ b'), F.map ((TA.obj a).map g) ≫ (μ a b').hom = (μ a b).hom ≫ (TB.obj _).map (F.map g))
    (a : A) {b b' : A} (g : b ⟶ b') : (μ a b).inv ≫ F.map ((TA.obj a).map g) = (TB.obj _).map (F.map g) ≫ (μ a b').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← μ₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (μ₁ : ∀ {a a' : A} (f : a ⟶ a') (b : A), F.map ((TA.map f).app b) ≫ (μ a' b).hom = (μ a b).hom ≫ (TB.map (F.map f)).app _)
  (μ₂ : ∀ (a : A) {b b' : A} (g : b ⟶ b'), F.map ((TA.obj a).map g) ≫ (μ a b').hom = (μ a b).hom ≫ (TB.obj _).map (F.map g))

include μ₁ μ₂ in
theorem aux (K L : CochainComplex A ℤ) (n p q : ℤ) (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n)
    (h1 : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p + 1, q) = n + 1)
    (h2 : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q + 1) = n + 1) :
    ((μ (K.X p) (L.X q)).inv ≫ F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) p q n h)) ≫
      F.map ((HomologicalComplex.mapBifunctor K L TA (.up ℤ)).d n (n + 1)) =
    ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (p, q) • ((TB.map (F.map (K.d p (p + 1)))).app (F.obj (L.X q)) ≫
      (μ (K.X (p + 1)) (L.X q)).inv ≫ F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) (p + 1) q (n + 1) h1)) +
    ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (p, q) • ((TB.obj (F.obj (K.X p))).map (F.map (L.d q (q + 1))) ≫
      (μ (K.X p) (L.X (q + 1))).inv ≫ F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) p (q + 1) (n + 1) h2)) := by
  rw [Category.assoc, ← F.map_comp, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q _ h1,
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ h2]
  simp only [Units.smul_def, Functor.map_add, Functor.map_zsmul, Preadditive.comp_add, Preadditive.comp_zsmul,
    F.map_comp, reassoc_of% (inv₁ μ₁), reassoc_of% (inv₂ μ₂)]

def cm (K L : CochainComplex A ℤ) (n p q : ℤ) (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n) :
    (TB.obj ((fc F K).X p)).obj ((fc F L).X q) ⟶ (fc F (HomologicalComplex.mapBifunctor K L TA (.up ℤ))).X n :=
  (μ (K.X p) (L.X q)).inv ≫ F.map (HomologicalComplex.ιMapBifunctor K L TA _ p q n h)

include μ₁ μ₂ in
def cmp (K L : CochainComplex A ℤ) :
    HomologicalComplex.mapBifunctor (fc F K) (fc F L) TB (.up ℤ) ⟶ fc F (HomologicalComplex.mapBifunctor K L TA (.up ℤ)) where
  f n := HomologicalComplex.mapBifunctorDesc (fun p q h => cm (μ := μ) K L n p q h)
  comm' n m hnm := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    have hm : m = n + 1 := hnm.symm
    subst hm
    have h1 : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p + 1, q) = n + 1 := by simp at h ⊢; omega
    have h2 : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q + 1) = n + 1 := by simp at h ⊢; omega
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, HomologicalComplex.mapBifunctor.d_eq, Preadditive.add_comp,
      Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc,
      HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q _ h1,
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ h2,
      Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
      HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc]
    exact aux μ₁ μ₂ K L n p q h h1 h2

theorem ι_cmp (K L : CochainComplex A ℤ) (n p q : ℤ) (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n) :
    HomologicalComplex.ιMapBifunctor (fc F K) (fc F L) TB (.up ℤ) p q n h ≫ (cmp μ₁ μ₂ K L).f n = cm (μ := μ) K L n p q h :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

omit [∀ K L : CochainComplex B ℤ, HomologicalComplex.HasMapBifunctor K L TB (.up ℤ)] in
include μ₁ in
theorem aux₁ {K K' : CochainComplex A ℤ} (f : K ⟶ K') (L : CochainComplex A ℤ) (n p q : ℤ)
    (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n) :
    (TB.map (F.map (f.f p))).app (F.obj (L.X q)) ≫ (μ (K'.X p) (L.X q)).inv ≫
      F.map (HomologicalComplex.ιMapBifunctor K' L TA (.up ℤ) p q n h) =
    ((μ (K.X p) (L.X q)).inv ≫ F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) p q n h)) ≫
      F.map ((HomologicalComplex.mapBifunctorMap f (𝟙 L) TA (.up ℤ)).f n) := by
  rw [Category.assoc, ← F.map_comp, HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp, F.map_comp,
    reassoc_of% (inv₁ μ₁)]

omit [∀ K L : CochainComplex B ℤ, HomologicalComplex.HasMapBifunctor K L TB (.up ℤ)] in
include μ₂ in
theorem aux₂ (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ} (g : L ⟶ L') (n p q : ℤ)
    (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n) :
    (TB.obj (F.obj (K.X p))).map (F.map (g.f q)) ≫ (μ (K.X p) (L'.X q)).inv ≫
      F.map (HomologicalComplex.ιMapBifunctor K L' TA (.up ℤ) p q n h) =
    ((μ (K.X p) (L.X q)).inv ≫ F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) p q n h)) ≫
      F.map ((HomologicalComplex.mapBifunctorMap (𝟙 K) g TA (.up ℤ)).f n) := by
  rw [Category.assoc, ← F.map_comp, HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, F.map_comp, reassoc_of% (inv₂ μ₂)]

theorem nat₁ {K K' : CochainComplex A ℤ} (f : K ⟶ K') (L : CochainComplex A ℤ) :
    HomologicalComplex.mapBifunctorMap ((F.mapHomologicalComplex _).map f) (𝟙 (fc F L)) TB (.up ℤ) ≫ cmp μ₁ μ₂ K' L =
      cmp μ₁ μ₂ K L ≫ (F.mapHomologicalComplex _).map (HomologicalComplex.mapBifunctorMap f (𝟙 L) TA (.up ℤ)) := by
  ext n p q h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.ι_mapBifunctorMap_assoc,
    reassoc_of% (ι_cmp μ₁ μ₂ K L n p q h), ι_cmp]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
  exact aux₁ μ₁ f L n p q h

theorem nat₂ (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ} (g : L ⟶ L') :
    HomologicalComplex.mapBifunctorMap (𝟙 (fc F K)) ((F.mapHomologicalComplex _).map g) TB (.up ℤ) ≫ cmp μ₁ μ₂ K L' =
      cmp μ₁ μ₂ K L ≫ (F.mapHomologicalComplex _).map (HomologicalComplex.mapBifunctorMap (𝟙 K) g TA (.up ℤ)) := by
  ext n p q h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.ι_mapBifunctorMap_assoc,
    reassoc_of% (ι_cmp μ₁ μ₂ K L n p q h), ι_cmp]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact aux₂ μ₂ K g n p q h

omit [∀ K L : CochainComplex B ℤ, HomologicalComplex.HasMapBifunctor K L TB (.up ℤ)] [TA.Additive]
  [∀ a, (TA.obj a).Additive] in
def isCol (K L : CochainComplex A ℤ) (n : ℤ) : IsColimit (Cofan.mk ((HomologicalComplex.mapBifunctor K L TA (.up ℤ)).X n)
    fun i : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n} =>
      HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) i.1.1 i.1.2 n
        (Set.mem_singleton_iff.mp (Set.mem_preimage.mp i.2))) :=
  (((TA.mapBifunctorHomologicalComplex _ _).obj K).obj L).toGradedObject.isColimitCofanMapObj _ n

theorem isIso_cmp [PreservesColimitsOfSize.{0, 0} F] (K L : CochainComplex A ℤ) : IsIso (cmp μ₁ μ₂ K L) := by
  suffices ∀ n, IsIso ((cmp μ₁ μ₂ K L).f n) from HomologicalComplex.Hom.isIso_of_components _
  intro n
  let c' := isColimitCofanMkObjOfIsColimit F _ _ (isCol (TA := TA) K L n)
  let s := Cofan.mk ((HomologicalComplex.mapBifunctor (fc F K) (fc F L) TB (.up ℤ)).X n)
    fun i : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n} =>
      (μ _ _).hom ≫ HomologicalComplex.ιMapBifunctor (fc F K) (fc F L) TB (.up ℤ) i.1.1 i.1.2 n
        (Set.mem_singleton_iff.mp (Set.mem_preimage.mp i.2))
  let inv : (fc F (HomologicalComplex.mapBifunctor K L TA (.up ℤ))).X n ⟶
    (HomologicalComplex.mapBifunctor (fc F K) (fc F L) TB (.up ℤ)).X n := c'.desc s
  have hf : ∀ p q (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n),
      F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) p q n h) ≫ inv =
        (μ _ _).hom ≫ HomologicalComplex.ιMapBifunctor (fc F K) (fc F L) TB (.up ℤ) p q n h :=
    fun p q h => c'.fac s ⟨⟨⟨p, q⟩, h⟩⟩
  refine ⟨inv, ?_, ?_⟩
  · ext p q h
    erw [reassoc_of% (ι_cmp μ₁ μ₂ K L n p q h), Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (fun x => (μ (K.X p) (L.X q)).inv ≫ x) (hf p q h)).trans
      (Iso.inv_hom_id_assoc _ _))
  · apply c'.hom_ext
    rintro ⟨⟨⟨p, q⟩, h₀⟩⟩
    have h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n := h₀
    change F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) p q n h) ≫ inv ≫ (cmp μ₁ μ₂ K L).f n =
      F.map (HomologicalComplex.ιMapBifunctor K L TA (.up ℤ) p q n h) ≫ 𝟙 _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ (cmp μ₁ μ₂ K L).f n) (hf p q h)).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun x => (μ (K.X p) (L.X q)).hom ≫ x) (ι_cmp μ₁ μ₂ K L n p q h)).trans
        ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm))))

section qi
variable [CategoryWithHomology B] [PreservesColimitsOfSize.{0, 0} F]

include μ₁ μ₂ in
theorem quasiIso_map_bifunctorMap_left {K K' : CochainComplex A ℤ} (f : K ⟶ K') (L : CochainComplex A ℤ)
    (hq : QuasiIso (HomologicalComplex.mapBifunctorMap ((F.mapHomologicalComplex _).map f) (𝟙 (fc F L)) TB (.up ℤ))) :
    QuasiIso ((F.mapHomologicalComplex _).map (HomologicalComplex.mapBifunctorMap f (𝟙 L) TA (.up ℤ))) := by
  haveI := isIso_cmp μ₁ μ₂ K L
  haveI := isIso_cmp μ₁ μ₂ K' L
  have q₁ : QuasiIso (HomologicalComplex.mapBifunctorMap ((F.mapHomologicalComplex _).map f) (𝟙 (fc F L)) TB (.up ℤ) ≫
      cmp μ₁ μ₂ K' L) := quasiIso_comp _ _
  rw [nat₁ μ₁ μ₂ f L] at q₁
  exact (quasiIso_iff_comp_left _ _).1 q₁

include μ₁ μ₂ in
theorem quasiIso_map_bifunctorMap_right (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ} (g : L ⟶ L')
    (hq : QuasiIso (HomologicalComplex.mapBifunctorMap (𝟙 (fc F K)) ((F.mapHomologicalComplex _).map g) TB (.up ℤ))) :
    QuasiIso ((F.mapHomologicalComplex _).map (HomologicalComplex.mapBifunctorMap (𝟙 K) g TA (.up ℤ))) := by
  haveI := isIso_cmp μ₁ μ₂ K L
  haveI := isIso_cmp μ₁ μ₂ K L'
  have q₁ : QuasiIso (HomologicalComplex.mapBifunctorMap (𝟙 (fc F K)) ((F.mapHomologicalComplex _).map g) TB (.up ℤ) ≫
      cmp μ₁ μ₂ K L') := quasiIso_comp _ _
  rw [nat₂ μ₁ μ₂ K g] at q₁
  exact (quasiIso_iff_comp_left _ _).1 q₁

end qi

end EtaleDuality.B.QuasiIsoTensorTransfer
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleDuality.B.TensorPreservesQuasiIso
variable {C : Type*} [Category* C] [Abelian C] (hP : ∀ X : C, Projective X)

abbrev sZ (K : CochainComplex C ℤ) (i j : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (K.toCycles i j) (by
    rw [← cancel_mono (K.iCycles j), Category.assoc, HomologicalComplex.toCycles_i,
      HomologicalComplex.iCycles_d, zero_comp])

theorem sZ_exact (K : CochainComplex C ℤ) (hK : K.Acyclic) (i j : ℤ) (h : i + 1 = j) :
    (sZ K i j).ShortExact where
  exact := by
    apply ShortComplex.exact_of_f_is_kernel
    exact KernelFork.IsLimit.ofι _ _
      (fun k hk => K.liftCycles k j (by simp [← h])
        (by rw [← HomologicalComplex.toCycles_i]; simp only [← Category.assoc]; rw [hk, zero_comp]))
      (fun k hk => by simp)
      (fun k hk m hm => by rw [← cancel_mono (K.iCycles i)]; simpa using hm)
  mono_f := by dsimp; infer_instance
  epi_g := by
    have e := (K.exactAt_iff' i j (j + 1) (by simp [← h]) (by simp)).1 (hK j)
    have w := K.toCycles_cyclesIsoSc'_hom i j (j + 1) (by simp [← h]) (by simp)
    have h4 : Epi (K.toCycles i j ≫ (K.cyclesIsoSc' i j (j + 1) (by simp [← h]) (by simp)).hom) := by
      rw [w]; exact e.epi_toCycles
    have h5 : (K.toCycles i j ≫ (K.cyclesIsoSc' i j (j + 1) (by simp [← h]) (by simp)).hom) ≫
        (K.cyclesIsoSc' i j (j + 1) (by simp [← h]) (by simp)).inv = K.toCycles i j := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp
    rw [← h5]
    infer_instance

def spl (K : CochainComplex C ℤ) (hK : K.Acyclic) (i j : ℤ) (h : i + 1 = j) : (sZ K i j).Splitting :=
  haveI := hP (K.cycles j)
  (sZ_exact K hK i j h).splittingOfProjective

def hmt (K : CochainComplex C ℤ) (hK : K.Acyclic) : Homotopy (𝟙 K) 0 where
  hom i j := if h : j + 1 = i then (spl hP K hK i (i + 1) rfl).r ≫ (spl hP K hK j i h).s else 0
  zero i j hij := dif_neg (by simpa using hij)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    rw [dif_pos rfl, dif_pos (by omega)]
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
    rw [← K.toCycles_i i (i + 1), ← K.toCycles_i (i - 1) i]
    have h1 : K.iCycles (i + 1) ≫ (spl hP K hK (i + 1) (i + 1 + 1) rfl).r = 𝟙 _ :=
      (spl hP K hK (i + 1) (i + 1 + 1) rfl).f_r
    have h2 : (spl hP K hK (i - 1) i (by omega)).s ≫ K.toCycles (i - 1) i = 𝟙 _ :=
      (spl hP K hK (i - 1) i (by omega)).s_g
    have h3 := (spl hP K hK i (i + 1) rfl).id
    dsimp at h3
    simp only [Category.assoc, reassoc_of% h1, reassoc_of% h2]
    rw [add_comm]
    exact h3.symm

include hP in
theorem heq {K L : CochainComplex C ℤ} (f : K ⟶ L) (hf : QuasiIso f) : ∃ e : HomotopyEquiv K L, e.hom = f := by
  have h1 : HomotopyCategory.quasiIso C (.up ℤ) ((HomotopyCategory.quotient C _).map f) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h1
  rcases h1 with ⟨⟨Z⟩, g, h, hT, hZ⟩
  have hZ' : IsZero ((HomotopyCategory.quotient C (.up ℤ)).obj Z) := by
    change HomotopyCategory.subcategoryAcyclic C ((HomotopyCategory.quotient C _).obj Z) at hZ
    rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hZ
    exact (HomotopyCategory.isZero_quotient_obj_iff Z).2 ⟨hmt hP Z hZ⟩
  have hi : IsIso ((HomotopyCategory.quotient C _).map f) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ'
  have h2 : HomologicalComplex.homotopyEquivalences C _ f := by
    rw [← HomotopyCategory.inverseImage_quotient_isomorphisms]
    exact hi
  exact h2

section tc
variable (T : C ⥤ C ⥤ C) [T.Additive] [∀ K, (T.obj K).Additive]
  [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasMapBifunctor K L T (.up ℤ)]

include hP in
theorem quasiIso_bifunctor_map_left {K K' : CochainComplex C ℤ} (f : K ⟶ K') (L : CochainComplex C ℤ) (hf : QuasiIso f) :
    QuasiIso ((T.map₂CochainComplex.map f).app L) := by
  obtain ⟨e, rfl⟩ := heq hP f hf
  let e' : HomotopyEquiv ((T.map₂CochainComplex.obj K).obj L) ((T.map₂CochainComplex.obj K').obj L) :=
    { hom := (T.map₂CochainComplex.map e.hom).app L
      inv := (T.map₂CochainComplex.map e.inv).app L
      homotopyHomInvId := (Homotopy.ofEq (by rw [← NatTrans.comp_app, ← Functor.map_comp]; rfl)).trans
        ((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyHomInvId (𝟙 L) T _).trans
          (Homotopy.ofEq (by ext n p q h; simp; exact (Category.comp_id _).symm)))
      homotopyInvHomId := (Homotopy.ofEq (by rw [← NatTrans.comp_app, ← Functor.map_comp]; rfl)).trans
        ((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyInvHomId (𝟙 L) T _).trans
          (Homotopy.ofEq (by ext n p q h; simp; exact (Category.comp_id _).symm))) }
  exact e'.quasiIso_hom

include hP in
theorem quasiIso_bifunctor_map_right (K : CochainComplex C ℤ) {L L' : CochainComplex C ℤ} (g : L ⟶ L') (hg : QuasiIso g) :
    QuasiIso ((T.map₂CochainComplex.obj K).map g) := by
  obtain ⟨e, rfl⟩ := heq hP g hg
  let e' : HomotopyEquiv ((T.map₂CochainComplex.obj K).obj L) ((T.map₂CochainComplex.obj K).obj L') :=
    { hom := (T.map₂CochainComplex.obj K).map e.hom
      inv := (T.map₂CochainComplex.obj K).map e.inv
      homotopyHomInvId := (Homotopy.ofEq (by rw [← Functor.map_comp]; rfl)).trans
        ((HomologicalComplex.mapBifunctorMapHomotopy₂ (f₁ := 𝟙 K) (h₂ := e.homotopyHomInvId) (F := T) (c := .up ℤ)).trans
          (Homotopy.ofEq (by ext n p q h; simp; exact (Category.comp_id _).symm)))
      homotopyInvHomId := (Homotopy.ofEq (by rw [← Functor.map_comp]; rfl)).trans
        ((HomologicalComplex.mapBifunctorMapHomotopy₂ (f₁ := 𝟙 K) (h₂ := e.homotopyInvHomId) (F := T) (c := .up ℤ)).trans
          (Homotopy.ofEq (by ext n p q h; simp; exact (Category.comp_id _).symm))) }
  exact e'.quasiIso_hom

end tc
end EtaleDuality.B.TensorPreservesQuasiIso
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.QuasiIsoReflection
variable {Λ : Type} [Field Λ]

theorem refl {X : SmallScheme₂} {M N : Ch Λ X} (g : M ⟶ N) (h : ∀ x : GPt X, x.Small → QuasiIso ((cpb Λ x.x).map g)) :
    QuasiIso g := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff]
  let γ : ShortComplex.LeftHomologyMapData ((HomologicalComplex.shortComplexFunctor (Sh Λ X) (.up ℤ) n).map g)
    (M.sc n).leftHomologyData (N.sc n).leftHomologyData := default
  rw [γ.quasiIso_iff]
  have hI : ∀ x : GPt X, x.Small → IsIso ((pb Λ x.x).map γ.φH) := by
    intro x hx
    haveI := h x hx
    have q : QuasiIsoAt ((cpb Λ x.x).map g) n := inferInstance
    rw [quasiIsoAt_iff] at q
    have q' : ShortComplex.QuasiIso ((pb Λ x.x).mapShortComplex.map
      ((HomologicalComplex.shortComplexFunctor (Sh Λ X) (.up ℤ) n).map g)) := q
    rwa [(γ.map (pb Λ x.x)).quasiIso_iff, ShortComplex.LeftHomologyMapData.map_φH] at q'
  haveI : Mono γ.φH := mono_of_small _ fun x hx => by have := hI x hx; exact IsIso.mono_of_iso _
  haveI : Epi γ.φH := epi_of_small _ fun x hx => by have := hI x hx; exact IsIso.epi_of_iso _
  exact isIso_of_mono_of_epi _

theorem proj {Ω : Type} [Field Ω] [IsAlgClosed Ω] (F : Sh Λ (Sp Ω)) : Projective F := by
  haveI := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  let E := (cst Λ (Sp Ω)).asEquivalence
  haveI : Module.Free Λ (E.inverse.obj F) := Module.Free.of_divisionRing _ _
  haveI : Module.Projective Λ (E.inverse.obj F) := Module.Projective.of_free
  have : Projective (E.functor.obj (E.inverse.obj F)) :=
    (E.map_projective_iff _).2 (ModuleCat.projective_of_categoryTheory_projective _)
  exact Projective.of_iso (E.counitIso.app F) this

section main
variable (t : TS (psS Λ) (sT Λ)) [∀ Y, (sT Λ Y).Additive] [∀ Y a, ((sT Λ Y).obj a).Additive]
  [∀ Y (K L : Ch Λ Y), HomologicalComplex.HasMapBifunctor K L (sT Λ Y) (.up ℤ)]
include t

theorem qi₁ (X : SmallScheme₂) {K K' : Ch Λ X} (f : K ⟶ K') (L : Ch Λ X) (hf : QuasiIso f) :
    QuasiIso (HomologicalComplex.mapBifunctorMap f (𝟙 L) (sT Λ X) (.up ℤ)) := by
  apply refl
  intro x _
  have μ₁ : ∀ {a a' : Sh Λ X} (u : a ⟶ a') (b : Sh Λ X), (pb Λ x.x).map (((sT Λ X).map u).app b) ≫
      (t.μ x.x a' b).hom = (t.μ x.x a b).hom ≫ ((sT Λ (Sp x.Ω)).map ((pb Λ x.x).map u)).app _ :=
    fun u b => t.μ_nat₁ x.x u b
  have μ₂ : ∀ (a : Sh Λ X) {b b' : Sh Λ X} (u : b ⟶ b'), (pb Λ x.x).map (((sT Λ X).obj a).map u) ≫
      (t.μ x.x a b').hom = (t.μ x.x a b).hom ≫ ((sT Λ (Sp x.Ω)).obj _).map ((pb Λ x.x).map u) :=
    fun a _ _ u => t.μ_nat₂ x.x a u
  exact QuasiIsoTensorTransfer.quasiIso_map_bifunctorMap_left (TA := sT Λ X) (TB := sT Λ (Sp x.Ω)) (F := pb Λ x.x) (μ := fun a b => t.μ x.x a b) μ₁ μ₂ f L
    (TensorPreservesQuasiIso.quasiIso_bifunctor_map_left proj (sT Λ (Sp x.Ω)) ((cpb Λ x.x).map f) ((cpb Λ x.x).obj L) inferInstance)

theorem qi₂ (X : SmallScheme₂) (K : Ch Λ X) {L L' : Ch Λ X} (g : L ⟶ L') (hg : QuasiIso g) :
    QuasiIso (HomologicalComplex.mapBifunctorMap (𝟙 K) g (sT Λ X) (.up ℤ)) := by
  apply refl
  intro x _
  have μ₁ : ∀ {a a' : Sh Λ X} (u : a ⟶ a') (b : Sh Λ X), (pb Λ x.x).map (((sT Λ X).map u).app b) ≫
      (t.μ x.x a' b).hom = (t.μ x.x a b).hom ≫ ((sT Λ (Sp x.Ω)).map ((pb Λ x.x).map u)).app _ :=
    fun u b => t.μ_nat₁ x.x u b
  have μ₂ : ∀ (a : Sh Λ X) {b b' : Sh Λ X} (u : b ⟶ b'), (pb Λ x.x).map (((sT Λ X).obj a).map u) ≫
      (t.μ x.x a b').hom = (t.μ x.x a b).hom ≫ ((sT Λ (Sp x.Ω)).obj _).map ((pb Λ x.x).map u) :=
    fun a _ _ u => t.μ_nat₂ x.x a u
  exact QuasiIsoTensorTransfer.quasiIso_map_bifunctorMap_right (TA := sT Λ X) (TB := sT Λ (Sp x.Ω)) (F := pb Λ x.x) (μ := fun a b => t.μ x.x a b) μ₁ μ₂ K g
    (TensorPreservesQuasiIso.quasiIso_bifunctor_map_right proj (sT Λ (Sp x.Ω)) ((cpb Λ x.x).obj K) ((cpb Λ x.x).map g) inferInstance)

end main
end EtaleDuality.B.QuasiIsoReflection
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
theorem totalTensorPreservesQuasiIso_holds (Λ : Type) [Field Λ] : TotalTensorPreservesQuasiIso Λ := fun h _ t => by
  haveI : ∀ Y, (sT Λ Y).Additive := fun Y => h.1.a₀ Y
  haveI : ∀ Y a, ((sT Λ Y).obj a).Additive := fun Y a => h.1.a₂ Y a
  haveI : ∀ Y (K L : Ch Λ Y), HomologicalComplex.HasMapBifunctor K L (sT Λ Y) (.up ℤ) :=
    fun Y K L => HasTC.h (s := bs Λ h) Y K L
  exact ⟨fun X _ _ f L hf => QuasiIsoReflection.qi₁ t X f L hf, fun X K _ _ g hg => QuasiIsoReflection.qi₂ t X K g hg⟩
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace CouniversalPostcomposition
section abstr
variable {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
theorem co_post {L L' : A} {K : B} {η : K ⟶ F.obj L} (h : CoUniv F η) (i : L ≅ L') :
    CoUniv F (η ≫ F.map i.hom) := by
  intro N
  refine ⟨fun x y e => ?_, fun g => ?_⟩
  · have e' : η ≫ F.map (i.hom ≫ x) = η ≫ F.map (i.hom ≫ y) := by
      simpa only [Functor.map_comp, Category.assoc] using e
    exact (cancel_epi i.hom).1 ((h N).1 e')
  · obtain ⟨b, hb⟩ := (h N).2 g
    refine ⟨i.inv ≫ b, ?_⟩
    dsimp only
    rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id_assoc]
    exact hb
theorem co_of_post {L L' : A} {K : B} {η : K ⟶ F.obj L} (i : L ≅ L') (h : CoUniv F (η ≫ F.map i.hom)) : CoUniv F η := by
  have h₂ := co_post h i.symm
  have e : (η ≫ F.map i.hom) ≫ F.map i.symm.hom = η := by
    rw [Category.assoc, ← F.map_comp, Iso.symm_hom, i.hom_inv_id, F.map_id, Category.comp_id]
  rwa [e] at h₂
theorem co_pre {L : A} {K K' : B} {η : K ⟶ F.obj L} (h : CoUniv F η) (a : K' ≅ K) : CoUniv F (a.hom ≫ η) := by
  intro N
  refine ⟨fun x y e => (h N).1 ?_, fun g => ?_⟩
  · exact (cancel_epi a.hom).1 (by simpa only [Category.assoc] using e)
  · obtain ⟨b, hb⟩ := (h N).2 (a.inv ≫ g)
    refine ⟨b, ?_⟩
    have hb' : η ≫ F.map b = a.inv ≫ g := hb
    dsimp only
    rw [Category.assoc, hb', Iso.hom_inv_id_assoc]
theorem co_unique {L L' : A} {K : B} {η : K ⟶ F.obj L} {η' : K ⟶ F.obj L'} (h : CoUniv F η) (h' : CoUniv F η') :
    ∃ i : L ≅ L', η ≫ F.map i.hom = η' := by
  obtain ⟨b, hb⟩ := (h L').2 η'
  obtain ⟨b', hb'⟩ := (h' L).2 η
  have hb₁ : η ≫ F.map b = η' := hb
  have hb₂ : η' ≫ F.map b' = η := hb'
  refine ⟨⟨b, b', (h L).1 ?_, (h' L').1 ?_⟩, hb₁⟩
  · dsimp only; rw [F.map_comp, reassoc_of% hb₁, hb₂, F.map_id, Category.comp_id]
  · dsimp only; rw [F.map_comp, reassoc_of% hb₂, hb₁, F.map_id, Category.comp_id]
theorem exists_iso_of_univ_of_univ {L L' : A} {K : B} {φ : F.obj L ⟶ K} {φ' : F.obj L' ⟶ K} (h : Univ F φ) (h' : Univ F φ') :
    ∃ i : L ≅ L', F.map i.hom ≫ φ' = φ := by
  obtain ⟨b, hb⟩ := (h' L).2 φ
  obtain ⟨b', hb'⟩ := (h L').2 φ'
  have hb₁ : F.map b ≫ φ' = φ := hb
  have hb₂ : F.map b' ≫ φ = φ' := hb'
  refine ⟨⟨b, b', (h L).1 ?_, (h' L').1 ?_⟩, hb₁⟩
  · dsimp only; rw [F.map_comp, Category.assoc, hb₂, hb₁, F.map_id, Category.id_comp]
  · dsimp only; rw [F.map_comp, Category.assoc, hb₁, hb₂, F.map_id, Category.id_comp]
theorem co_unit {G : B ⥤ A} (adj : G ⊣ F) (K : B) : CoUniv F (adj.unit.app K) := by
  intro N
  have e : (fun a : G.obj K ⟶ N => adj.unit.app K ≫ F.map a) = adj.homEquiv K N := by
    funext a; rw [Adjunction.homEquiv_unit]
  rw [e]; exact Equiv.bijective _
theorem univ_adjunction_counit {G : B ⥤ A} (adj : F ⊣ G) (K : B) : Univ F (adj.counit.app K) := by
  intro N
  have e : (fun b : N ⟶ G.obj K => F.map b ≫ adj.counit.app K) = (adj.homEquiv N K).symm := by
    funext b; rw [Adjunction.homEquiv_counit]
  rw [e]; exact Equiv.bijective _
end abstr
section tr
variable {C : SmallScheme₂ → Type 1} [∀ X, Category.{1} (C X)] {p : PS C} {T : ∀ X, C X ⥤ C X ⥤ C X}
def bi (T : ∀ X, C X ⥤ C X ⥤ C X) {X : SmallScheme₂} {K K₁ L L₁ : C X} (a : K ≅ K₁) (b : L ≅ L₁) :
    ((T X).obj K).obj L ≅ ((T X).obj K₁).obj L₁ :=
  ((T X).mapIso a).app L ≪≫ ((T X).obj K₁).mapIso b
theorem bi_hom {X : SmallScheme₂} {K K₁ L L₁ : C X} (a : K ≅ K₁) (b : L ≅ L₁) :
    (bi T a b).hom = ((T X).map a.hom).app L ≫ ((T X).obj K₁).map b.hom := rfl
theorem tF (t : TS p T) {X Y : SmallScheme₂} (f : X ⟶ Y) {M M₁ B B₁ : C Y} {B' B'₁ : C X} (a : M ≅ M₁) (b : B ≅ B₁)
    (b' : B' ≅ B'₁) (c : (p.P f).obj B ⟶ B') (c₁ : (p.P f).obj B₁ ⟶ B'₁) (w : (p.P f).map b.hom ≫ c₁ = c ≫ b'.hom)
    (h : Univ (p.P f) ((t.μ f M₁ B₁).hom ≫ ((T X).obj _).map c₁)) :
    Univ (p.P f) ((t.μ f M B).hom ≫ ((T X).obj _).map c) := by
  have n₂ := t.μ_nat₂ f M₁ b.hom
  have n₁ := t.μ_nat₁ f a.hom B
  have e : (p.P f).map (bi T a b).hom ≫ (t.μ f M₁ B₁).hom ≫ ((T X).obj _).map c₁ =
      ((t.μ f M B).hom ≫ ((T X).obj _).map c) ≫ (bi T ((p.P f).mapIso a) b').hom := by
    rw [bi_hom, bi_hom, Functor.map_comp, Category.assoc, reassoc_of% n₂, reassoc_of% n₁, ← Functor.map_comp, w,
      Functor.map_comp, Functor.mapIso_hom, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (((T X).map ((p.P f).map a.hom)).naturality c).symm
  have h₁ := univ_iso_comp _ (bi T a b) h
  rw [e] at h₁
  have h₂ := univ_comp_iso _ h₁ (bi T ((p.P f).mapIso a) b').symm
  simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h₂
theorem tE (t : TS p T) {X Y : SmallScheme₂} (f : X ⟶ Y) {L L₁ B B₁ : C Y} {K K₁ : C X} (a : K ≅ K₁) (l : L ≅ L₁) (b : B ≅ B₁)
    (η : K ⟶ (p.P f).obj L) (η₁ : K₁ ⟶ (p.P f).obj L₁) (w : η ≫ (p.P f).map l.hom = a.hom ≫ η₁)
    (h : CoUniv (p.P f) (((T X).map η₁).app ((p.P f).obj B₁) ≫ (t.μ f L₁ B₁).inv)) :
    CoUniv (p.P f) (((T X).map η).app ((p.P f).obj B) ≫ (t.μ f L B).inv) := by
  have n₂ := t.μ_nat₂ f L₁ b.hom
  have n₁ := t.μ_nat₁ f l.hom B
  have n : (t.μ f L B).inv ≫ (p.P f).map (bi T l b).hom =
      ((T X).map ((p.P f).map l.hom)).app _ ≫ ((T X).obj _).map ((p.P f).map b.hom) ≫ (t.μ f L₁ B₁).inv := by
    rw [Iso.inv_comp_eq, bi_hom, Functor.map_comp, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
      Category.assoc, n₂, reassoc_of% n₁, Category.assoc]
  have e : (((T X).map η).app ((p.P f).obj B) ≫ (t.μ f L B).inv) ≫ (p.P f).map (bi T l b).hom =
      (bi T a ((p.P f).mapIso b)).hom ≫ ((T X).map η₁).app ((p.P f).obj B₁) ≫ (t.μ f L₁ B₁).inv := by
    rw [Category.assoc, n, bi_hom, Functor.mapIso_hom, ← NatTrans.comp_app_assoc, ← Functor.map_comp, w,
      Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (((T X).map η₁).naturality ((p.P f).map b.hom)).symm
  have h₁ := co_pre h (bi T a ((p.P f).mapIso b))
  rw [← e] at h₁
  exact co_of_post (bi T l b) h₁
end tr
end CouniversalPostcomposition
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedProjectionFormula
open CouniversalPostcomposition
variable {Λ : Type} [Field Λ]
abbrev derivedPullbackComparison {X Y : SmallScheme₂} (f : X ⟶ Y) (K : Ch Λ Y) : (derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj K) ≅ (SheafDerivedLocalization Λ X).obj ((cpb Λ f).obj K) :=
  (pb Λ f).mapDerivedCategoryFactors.app K
theorem derived_shriek_unit_app {X Y : SmallScheme₂} (h : X ⟶ Y) [Etale h] (K₀ : Ch Λ X) :
    (derivedShriekPullbackAdj h Λ).unit.app ((SheafDerivedLocalization Λ X).obj K₀) =
      (SheafDerivedLocalization Λ X).map ((mapHomologicalComplexAdj (shriekPullbackAdj h Λ) (.up ℤ)).unit.app K₀) ≫
        (derivedPullbackComparison h _).inv ≫ (derivedEtalePullback Λ h).map ((etaleLowerShriek h Λ).mapDerivedCategoryFactors.inv.app K₀) := by
  let : CatCommSq ((etaleLowerShriek h Λ).mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
    (etaleLowerShriek h Λ).mapDerivedCategory := ⟨(etaleLowerShriek h Λ).mapDerivedCategoryFactors.symm⟩
  let : CatCommSq ((pb Λ h).mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
    (pb Λ h).mapDerivedCategory := ⟨(pb Λ h).mapDerivedCategoryFactors.symm⟩
  exact Adjunction.localization_unit_app (mapHomologicalComplexAdj (shriekPullbackAdj h Λ) (.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso _ _) DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ _ K₀
theorem co_Q {X Y : SmallScheme₂} (h : X ⟶ Y) [Etale h] {K₀ : Ch Λ X} {L₀ : Ch Λ Y} (η₀ : K₀ ⟶ (cpb Λ h).obj L₀)
    (hη : CoUniv (cpb Λ h) η₀) : CoUniv (derivedEtalePullback Λ h) ((SheafDerivedLocalization Λ X).map η₀ ≫ (derivedPullbackComparison h L₀).inv) := by
  obtain ⟨j, hj⟩ := co_unique (co_unit (mapHomologicalComplexAdj (shriekPullbackAdj h Λ) (.up ℤ)) K₀) hη
  let ι : (derivedShriek h Λ).obj ((SheafDerivedLocalization Λ X).obj K₀) ≅ (SheafDerivedLocalization Λ Y).obj L₀ :=
    (etaleLowerShriek h Λ).mapDerivedCategoryFactors.app K₀ ≪≫ (SheafDerivedLocalization Λ Y).mapIso j
  have e : (SheafDerivedLocalization Λ X).map η₀ ≫ (derivedPullbackComparison h L₀).inv = (derivedShriekPullbackAdj h Λ).unit.app ((SheafDerivedLocalization Λ X).obj K₀) ≫ (derivedEtalePullback Λ h).map ι.hom := by
    have n := (pb Λ h).mapDerivedCategoryFactors.inv.naturality j.hom
    have n' : (SheafDerivedLocalization Λ X).map ((cpb Λ h).map j.hom) ≫ (derivedPullbackComparison h L₀).inv = (derivedPullbackComparison h _).inv ≫ (derivedEtalePullback Λ h).map ((SheafDerivedLocalization Λ Y).map j.hom) := n
    rw [derived_shriek_unit_app, ← hj, Functor.map_comp, Category.assoc, n', Category.assoc, Category.assoc]
    congr 2
    rw [← Functor.map_comp]
    congr 1
    simp [ι]
  rw [e]
  exact co_post (co_unit _ _) ι
theorem univ_derived_of_univ_complex {X Y : SmallScheme₂} (ν : X ⟶ Y) [IsFinite ν] {B₀ : Ch Λ Y} {B'₀ : Ch Λ X} (c₀ : (cpb Λ ν).obj B₀ ⟶ B'₀)
    (hc : Univ (cpb Λ ν) c₀) : Univ (derivedEtalePullback Λ ν) ((derivedPullbackComparison ν B₀).hom ≫ (SheafDerivedLocalization Λ X).map c₀) := by
  obtain ⟨j, hj⟩ := exists_iso_of_univ_of_univ hc (univ_adjunction_counit (complexAdjunction (etalePullbackPushAdj Λ ν) (.up ℤ)) B'₀)
  let ι : (SheafDerivedLocalization Λ Y).obj B₀ ≅ (push Λ ν).mapDerivedCategory.obj ((SheafDerivedLocalization Λ X).obj B'₀) :=
    (SheafDerivedLocalization Λ Y).mapIso j ≪≫ ((push Λ ν).mapDerivedCategoryFactors.app B'₀).symm
  have e : (derivedPullbackComparison ν B₀).hom ≫ (SheafDerivedLocalization Λ X).map c₀ = (derivedEtalePullback Λ ν).map ι.hom ≫ (dAdj (etalePullbackPushAdj Λ ν)).counit.app ((SheafDerivedLocalization Λ X).obj B'₀) := by
    have n := (pb Λ ν).mapDerivedCategoryFactors.hom.naturality j.hom
    have n' : (derivedEtalePullback Λ ν).map ((SheafDerivedLocalization Λ Y).map j.hom) ≫ (derivedPullbackComparison ν _).hom = (derivedPullbackComparison ν B₀).hom ≫ (SheafDerivedLocalization Λ X).map ((cpb Λ ν).map j.hom) := n
    rw [dAdj_counit_app, ← hj, Functor.map_comp, ← reassoc_of% n']
    simp only [ι, Iso.trans_hom, Functor.map_comp, Category.assoc, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]
    congr 1
    rw [← Functor.map_comp_assoc]
    simp
  rw [e]
  exact univ_iso_comp _ ι (univ_dAdj_counit _ _)
variable {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X}
theorem brF (c : TS (psC Λ) T) (e : DerivedBifunctorLift T) (d : TS (psD Λ) e.E) (hm : MuD c e d) {X Y : SmallScheme₂} (f : X ⟶ Y)
    (M₀ B₀ : Ch Λ Y) (B'₀ : Ch Λ X) (c₀ : (cpb Λ f).obj B₀ ⟶ B'₀)
    (h : Univ (derivedEtalePullback Λ f) ((derivedPullbackComparison f (((T Y).obj M₀).obj B₀)).hom ≫
      (SheafDerivedLocalization Λ X).map ((c.μ f M₀ B₀).hom ≫ ((T X).obj _).map c₀))) :
    Univ (derivedEtalePullback Λ f) ((d.μ f ((SheafDerivedLocalization Λ Y).obj M₀) ((SheafDerivedLocalization Λ Y).obj B₀)).hom ≫
      ((e.E X).obj _).map ((derivedPullbackComparison f B₀).hom ≫ (SheafDerivedLocalization Λ X).map c₀)) := by
  have m := @hm X Y f M₀ B₀
  have t2 := e.θ₂ ((cpb Λ f).obj M₀) c₀
  let O : ((e.E X).obj ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj M₀))).obj ((SheafDerivedLocalization Λ X).obj B'₀) ≅
      (SheafDerivedLocalization Λ X).obj (((T X).obj ((cpb Λ f).obj M₀)).obj B'₀) :=
    ((e.E X).mapIso (derivedPullbackComparison f M₀)).app _ ≪≫ e.θ _ _
  have key : (derivedEtalePullback Λ f).map (e.θ M₀ B₀).hom ≫ (derivedPullbackComparison f (((T Y).obj M₀).obj B₀)).hom ≫
      (SheafDerivedLocalization Λ X).map ((c.μ f M₀ B₀).hom ≫ ((T X).obj _).map c₀) =
      ((d.μ f ((SheafDerivedLocalization Λ Y).obj M₀) ((SheafDerivedLocalization Λ Y).obj B₀)).hom ≫ ((e.E X).obj _).map ((derivedPullbackComparison f B₀).hom ≫ (SheafDerivedLocalization Λ X).map c₀)) ≫ O.hom := by
    have m' := m =≫ (SheafDerivedLocalization Λ X).map (((T X).obj ((cpb Λ f).obj M₀)).map c₀)
    simp only [Category.assoc] at m'
    rw [← t2] at m'
    rw [Functor.map_comp]
    refine (m'.symm.trans ?_)
    simp only [O, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    congr 1
    have nt := ((e.E X).map (derivedPullbackComparison f M₀).hom).naturality_assoc ((derivedPullbackComparison f B₀).hom ≫ (SheafDerivedLocalization Λ X).map c₀)
      (e.θ ((cpb Λ f).obj M₀) B'₀).hom
    rw [Functor.map_comp, Functor.map_comp] at nt
    simp only [Category.assoc] at nt
    exact nt.symm
  have h₁ := univ_iso_comp _ (e.θ M₀ B₀) h
  erw [key] at h₁
  have h₂ := univ_comp_iso _ h₁ O.symm
  simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h₂
theorem brE (c : TS (psC Λ) T) (e : DerivedBifunctorLift T) (d : TS (psD Λ) e.E) (hm : MuD c e d) {X Y : SmallScheme₂} (f : X ⟶ Y)
    (K₀ : Ch Λ X) (L₀ B₀ : Ch Λ Y) (η₀ : K₀ ⟶ (cpb Λ f).obj L₀)
    (h : CoUniv (derivedEtalePullback Λ f) ((SheafDerivedLocalization Λ X).map (((T X).map η₀).app ((cpb Λ f).obj B₀) ≫ (c.μ f L₀ B₀).inv) ≫
      (derivedPullbackComparison f (((T Y).obj L₀).obj B₀)).inv)) :
    CoUniv (derivedEtalePullback Λ f) (((e.E X).map ((SheafDerivedLocalization Λ X).map η₀ ≫ (derivedPullbackComparison f L₀).inv)).app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) ≫
      (d.μ f ((SheafDerivedLocalization Λ Y).obj L₀) ((SheafDerivedLocalization Λ Y).obj B₀)).inv) := by
  have m : (d.μ f ((SheafDerivedLocalization Λ Y).obj L₀) ((SheafDerivedLocalization Λ Y).obj B₀)).hom ≫
      ((e.E X).map (derivedPullbackComparison f L₀).hom).app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) ≫
      ((e.E X).obj ((SheafDerivedLocalization Λ X).obj ((cpb Λ f).obj L₀))).map (derivedPullbackComparison f B₀).hom ≫
      (e.θ ((cpb Λ f).obj L₀) ((cpb Λ f).obj B₀)).hom =
      (derivedEtalePullback Λ f).map (e.θ L₀ B₀).hom ≫ (derivedPullbackComparison f (((T Y).obj L₀).obj B₀)).hom ≫ (SheafDerivedLocalization Λ X).map (c.μ f L₀ B₀).hom :=
    @hm X Y f L₀ B₀
  have m2 : (d.μ f ((SheafDerivedLocalization Λ Y).obj L₀) ((SheafDerivedLocalization Λ Y).obj B₀)).inv ≫ (derivedEtalePullback Λ f).map (e.θ L₀ B₀).hom =
      ((e.E X).map (derivedPullbackComparison f L₀).hom).app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) ≫
      ((e.E X).obj ((SheafDerivedLocalization Λ X).obj ((cpb Λ f).obj L₀))).map (derivedPullbackComparison f B₀).hom ≫
      (e.θ ((cpb Λ f).obj L₀) ((cpb Λ f).obj B₀)).hom ≫ (SheafDerivedLocalization Λ X).map (c.μ f L₀ B₀).inv ≫
      (derivedPullbackComparison f (((T Y).obj L₀).obj B₀)).inv := by
    have q : (derivedEtalePullback Λ f).map (e.θ L₀ B₀).hom = ((derivedEtalePullback Λ f).map (e.θ L₀ B₀).hom ≫
        (derivedPullbackComparison f (((T Y).obj L₀).obj B₀)).hom ≫ (SheafDerivedLocalization Λ X).map (c.μ f L₀ B₀).hom) ≫
        (SheafDerivedLocalization Λ X).map (c.μ f L₀ B₀).inv ≫ (derivedPullbackComparison f (((T Y).obj L₀).obj B₀)).inv := by
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id,
        Category.comp_id]
    rw [Iso.inv_comp_eq, q, ← m]
    simp only [Category.assoc]
  let O : ((e.E X).obj ((SheafDerivedLocalization Λ X).obj K₀)).obj ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) ≅
      (SheafDerivedLocalization Λ X).obj (((T X).obj K₀).obj ((cpb Λ f).obj B₀)) :=
    ((e.E X).obj _).mapIso (derivedPullbackComparison f B₀) ≪≫ e.θ _ _
  have c1 : ((e.E X).map ((SheafDerivedLocalization Λ X).map η₀ ≫ (derivedPullbackComparison f L₀).inv)).app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) ≫
      ((e.E X).map (derivedPullbackComparison f L₀).hom).app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) =
      ((e.E X).map ((SheafDerivedLocalization Λ X).map η₀)).app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have nt := ((e.E X).map ((SheafDerivedLocalization Λ X).map η₀)).naturality (derivedPullbackComparison f B₀).hom
  have t1 := e.θ₁ η₀ ((cpb Λ f).obj B₀)
  have key : (((e.E X).map ((SheafDerivedLocalization Λ X).map η₀ ≫ (derivedPullbackComparison f L₀).inv)).app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj B₀)) ≫
      (d.μ f ((SheafDerivedLocalization Λ Y).obj L₀) ((SheafDerivedLocalization Λ Y).obj B₀)).inv) ≫ (derivedEtalePullback Λ f).map (e.θ L₀ B₀).hom =
      O.hom ≫ (SheafDerivedLocalization Λ X).map (((T X).map η₀).app ((cpb Λ f).obj B₀) ≫ (c.μ f L₀ B₀).inv) ≫
      (derivedPullbackComparison f (((T Y).obj L₀).obj B₀)).inv := by
    rw [Category.assoc, m2, reassoc_of% c1]
    simp only [O, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rw [reassoc_of% nt.symm, reassoc_of% t1]
  have h₁ := co_pre h O
  have h₂ : CoUniv (derivedEtalePullback Λ f) (O.hom ≫ (SheafDerivedLocalization Λ X).map (((T X).map η₀).app ((cpb Λ f).obj B₀) ≫ (c.μ f L₀ B₀).inv) ≫
      (derivedPullbackComparison f (((T Y).obj L₀).obj B₀)).inv) := by simpa only [Category.assoc] using h₁
  rw [← key] at h₂
  exact co_of_post (e.θ L₀ B₀) h₂
theorem proj_E (c : TS (psC Λ) T) (e : DerivedBifunctorLift T) (d : TS (psD Λ) e.E) (hm : MuD c e d) (hE : EtaleProjectionFormula c) : EtaleProjectionFormula d := by
  intro X Y h _ K L η hη B
  obtain ⟨K₀, ⟨a⟩⟩ := exists_iso_Q_obj K
  obtain ⟨B₀, ⟨b⟩⟩ := exists_iso_Q_obj B
  have hη₀ := co_unit (mapHomologicalComplexAdj (shriekPullbackAdj h Λ) (.up ℤ)) K₀
  have hQ := co_Q h _ hη₀
  have hc := hE h _ hη₀ B₀
  obtain ⟨l, hl⟩ := co_unique hη (co_pre hQ a)
  exact tE d h a l b η _ hl (brE c e d hm h K₀ _ B₀ _ (co_Q h _ hc))
theorem proj_F (c : TS (psC Λ) T) (e : DerivedBifunctorLift T) (d : TS (psD Λ) e.E) (hm : MuD c e d) (hF : FiniteProjectionFormula c) : FiniteProjectionFormula d := by
  intro X Y ν _ B' B c₁ hc M
  obtain ⟨B'₀, ⟨b'⟩⟩ := exists_iso_Q_obj B'
  obtain ⟨M₀, ⟨a⟩⟩ := exists_iso_Q_obj M
  have hc₀ := univ_adjunction_counit (complexAdjunction (etalePullbackPushAdj Λ ν) (.up ℤ)) B'₀
  have hQ := univ_derived_of_univ_complex ν _ hc₀
  have hcc := hF ν _ hc₀ M₀
  obtain ⟨i, hi⟩ := exists_iso_of_univ_of_univ (univ_comp_iso _ hc b') hQ
  exact tF d ν a i b' c₁ _ hi (brF c e d hm ν M₀ _ B'₀ _ (univ_derived_of_univ_complex ν _ hcc))
end DerivedProjectionFormula
theorem derivedTensorProjectionFormulas_holds (Λ : Type) [Field Λ] : DerivedTensorProjectionFormulas Λ := fun _ c _ _ e d hm =>
  ⟨DerivedProjectionFormula.proj_E c e d hm, DerivedProjectionFormula.proj_F c e d hm⟩
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace CouniversalOnComplexes
section abstr
variable {A B : Type*} [Category* A] [Category* B]
theorem co_iso {G : B ⥤ A} {F : A ⥤ B} (adj : G ⊣ F) {K : B} {L : A} {η : K ⟶ F.obj L} (h : CoUniv F η) :
    ∃ r : L ⟶ G.obj K, (adj.homEquiv K L).symm η ≫ r = 𝟙 _ ∧ r ≫ (adj.homEquiv K L).symm η = 𝟙 _ := by
  have he : adj.unit.app K ≫ F.map ((adj.homEquiv K L).symm η) = η := by
    have := Equiv.apply_symm_apply (adj.homEquiv K L) η
    rwa [Adjunction.homEquiv_unit] at this
  obtain ⟨r, hr⟩ := (h _).2 (adj.unit.app K)
  have hr' : η ≫ F.map r = adj.unit.app K := hr
  refine ⟨r, (adj.homEquiv _ _).injective ?_, (h _).1 ?_⟩
  · rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, F.map_comp, reassoc_of% he, hr']
    simp
  · dsimp only
    rw [F.map_comp, reassoc_of% hr', he]
    simp
theorem co_of {G : B ⥤ A} {F : A ⥤ B} (adj : G ⊣ F) {K : B} {L : A} {η : K ⟶ F.obj L} (r : L ⟶ G.obj K)
    (h₁ : (adj.homEquiv K L).symm η ≫ r = 𝟙 _) (h₂ : r ≫ (adj.homEquiv K L).symm η = 𝟙 _) : CoUniv F η := by
  have he : ∀ {N : A} (b : L ⟶ N), η ≫ F.map b = adj.homEquiv K N ((adj.homEquiv K L).symm η ≫ b) := fun b => by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  intro N
  refine ⟨fun b₁ b₂ hb => ?_, fun y => ⟨r ≫ (adj.homEquiv K N).symm y, ?_⟩⟩
  · have := (adj.homEquiv K N).injective ((he b₁).symm.trans (hb.trans (he b₂)))
    simpa [reassoc_of% h₂] using congrArg (r ≫ ·) this
  · dsimp only
    rw [he, reassoc_of% h₁, Equiv.apply_symm_apply]
theorem exists_inverse_homEquiv_of_universal {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) {K : B} {L : A} {φ : F.obj L ⟶ K} (h : Univ F φ) :
    ∃ r : G.obj K ⟶ L, adj.homEquiv L K φ ≫ r = 𝟙 _ ∧ r ≫ adj.homEquiv L K φ = 𝟙 _ := by
  have he : F.map (adj.homEquiv L K φ) ≫ adj.counit.app K = φ := by
    have := Equiv.symm_apply_apply (adj.homEquiv L K) φ
    rwa [Adjunction.homEquiv_counit] at this
  obtain ⟨r, hr⟩ := (h _).2 (adj.counit.app K)
  have hr' : F.map r ≫ φ = adj.counit.app K := hr
  refine ⟨r, (h _).1 ?_, (adj.homEquiv _ _).symm.injective ?_⟩
  · dsimp only
    rw [F.map_comp, Category.assoc, hr', he]
    simp
  · rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, F.map_comp, Category.assoc, he, hr']
    simp
theorem universal_of_inverse_homEquiv {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) {K : B} {L : A} {φ : F.obj L ⟶ K} (r : G.obj K ⟶ L)
    (h₁ : adj.homEquiv L K φ ≫ r = 𝟙 _) (h₂ : r ≫ adj.homEquiv L K φ = 𝟙 _) : Univ F φ := by
  have he : ∀ {N : A} (b : N ⟶ L), F.map b ≫ φ = (adj.homEquiv N K).symm (b ≫ adj.homEquiv L K φ) := fun b => by
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  intro N
  refine ⟨fun b₁ b₂ hb => ?_, fun y => ⟨(adj.homEquiv N K) y ≫ r, ?_⟩⟩
  · have := (adj.homEquiv N K).symm.injective ((he b₁).symm.trans (hb.trans (he b₂)))
    simpa [h₁] using congrArg (· ≫ r) this
  · dsimp only
    rw [he, Category.assoc, h₂, Category.comp_id, Equiv.symm_apply_apply]
theorem sum_co {ι : Type*} (F : A ⥤ B) {K : B} {L : A} (Ki : ι → B) (Li : ι → A) (iK : ∀ i, Ki i ⟶ K)
    (iL : ∀ i, Li i ⟶ L) (hK : IsColimit (Cofan.mk K iK)) (hL : IsColimit (Cofan.mk L iL)) (η : K ⟶ F.obj L)
    (ηi : ∀ i, Ki i ⟶ F.obj (Li i)) (h : ∀ i, CoUniv F (ηi i)) (w : ∀ i, iK i ≫ η = ηi i ≫ F.map (iL i)) :
    CoUniv F η := by
  intro N
  constructor
  · intro a b hab
    have hab' : η ≫ F.map a = η ≫ F.map b := hab
    refine Cofan.IsColimit.hom_ext hL _ _ fun i => (h i N).1 ?_
    change ηi i ≫ F.map (iL i ≫ a) = ηi i ≫ F.map (iL i ≫ b)
    rw [F.map_comp, F.map_comp, ← Category.assoc, ← Category.assoc, ← w, Category.assoc, Category.assoc, hab']
  · intro g
    choose x hx using fun i => (h i N).2 (iK i ≫ g)
    have hx' : ∀ i, ηi i ≫ F.map (x i) = iK i ≫ g := hx
    refine ⟨Cofan.IsColimit.desc hL x, Cofan.IsColimit.hom_ext hK _ _ fun i => ?_⟩
    have hf : iL i ≫ Cofan.IsColimit.desc hL x = x i := Cofan.IsColimit.fac hL x i
    change iK i ≫ η ≫ F.map (Cofan.IsColimit.desc hL x) = iK i ≫ g
    rw [reassoc_of% (w i), ← F.map_comp, hf, hx']
theorem universal_coproduct {ι : Type*} {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) [PreservesColimitsOfShape (Discrete ι) G]
    {K : B} {L : A} (Ki : ι → B) (Li : ι → A) (iK : ∀ i, Ki i ⟶ K) (iL : ∀ i, Li i ⟶ L)
    (hK : IsColimit (Cofan.mk K iK)) (hL : IsColimit (Cofan.mk L iL)) (φ : F.obj L ⟶ K)
    (φi : ∀ i, F.obj (Li i) ⟶ Ki i) (h : ∀ i, Univ F (φi i)) (w : ∀ i, F.map (iL i) ≫ φ = φi i ≫ iK i) :
    Univ F φ := by
  choose r h₁ h₂ using fun i => exists_inverse_homEquiv_of_universal adj (h i)
  have we : ∀ i, iL i ≫ adj.homEquiv L K φ = adj.homEquiv _ _ (φi i) ≫ G.map (iK i) := fun i => by
    rw [← Adjunction.homEquiv_naturality_left, w, Adjunction.homEquiv_naturality_right]
  have hG : IsColimit (Cofan.mk (G.obj K) fun i => G.map (iK i)) := isColimitCofanMkObjOfIsColimit G Ki iK hK
  have hR : ∀ i, G.map (iK i) ≫ Cofan.IsColimit.desc hG (fun i => r i ≫ iL i) = r i ≫ iL i :=
    fun i => Cofan.IsColimit.fac hG _ i
  refine universal_of_inverse_homEquiv adj (Cofan.IsColimit.desc hG fun i => r i ≫ iL i) ?_ ?_
  · refine Cofan.IsColimit.hom_ext hL _ _ fun i => ?_
    change iL i ≫ adj.homEquiv L K φ ≫ Cofan.IsColimit.desc hG (fun i => r i ≫ iL i) = iL i ≫ 𝟙 _
    rw [reassoc_of% (we i), hR, reassoc_of% (h₁ i), Category.comp_id]
  · refine Cofan.IsColimit.hom_ext hG _ _ fun i => ?_
    change G.map (iK i) ≫ Cofan.IsColimit.desc hG (fun i => r i ≫ iL i) ≫ adj.homEquiv L K φ = G.map (iK i) ≫ 𝟙 _
    rw [reassoc_of% (hR i), we, reassoc_of% (h₂ i), Category.comp_id]
theorem comp_map_square_eq_of_comm {F : A ⥤ B} {k k' : B} {l l' n n' : A} {e : k ⟶ F.obj l} {e' : k' ⟶ F.obj l'} {x : l ⟶ n} {x' : l' ⟶ n'}
    {dN : n ⟶ n'} {dL : l ⟶ l'} {dK : k ⟶ k'} {g : k ⟶ F.obj n} {g' : k' ⟶ F.obj n'} (h₁ : e ≫ F.map x = g)
    (h₂ : e' ≫ F.map x' = g') (h₃ : e ≫ F.map dL = dK ≫ e') (h₄ : g ≫ F.map dN = dK ≫ g') :
    e ≫ F.map (x ≫ dN) = e ≫ F.map (dL ≫ x') := by
  rw [F.map_comp, F.map_comp, ← Category.assoc, ← Category.assoc, h₁, h₃, h₄, Category.assoc, h₂]
theorem map_square_comp_eq_of_comm {F : A ⥤ B} {k k' : B} {l l' m m' : A} {φ : F.obj l ⟶ k} {φ' : F.obj l' ⟶ k'} {x : m ⟶ l} {x' : m' ⟶ l'}
    {dM : m ⟶ m'} {dL : l ⟶ l'} {dK : k ⟶ k'} {g : F.obj m ⟶ k} {g' : F.obj m' ⟶ k'} (h₁ : F.map x ≫ φ = g)
    (h₂ : F.map x' ≫ φ' = g') (h₃ : φ ≫ dK = F.map dL ≫ φ') (h₄ : g ≫ dK = F.map dM ≫ g') :
    F.map (x ≫ dL) ≫ φ' = F.map (dM ≫ x') ≫ φ' := by
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, h₂, ← h₃, ← Category.assoc, h₁, h₄]
theorem inv_comp_eq_of_retraction {B : Type*} [Category* B] {x y z w : B} (u : x ≅ y) {p : x ⟶ z} {q : y ⟶ w} {v : z ⟶ w} {v' : w ⟶ z}
    (hv : v ≫ v' = 𝟙 _) (m : p ≫ v = u.hom ≫ q) : u.inv ≫ p = q ≫ v' := by
  rw [Iso.inv_comp_eq, ← reassoc_of% m, hv, Category.comp_id]
theorem comp_comp_eq_of_squares {B : Type*} [Category* B] {a b c d e f : B} {p : a ⟶ b} {P : b ⟶ c} {Q : c ⟶ d} {u : a ⟶ e}
    {m : e ⟶ f} {i : e ⟶ c} {j : f ⟶ d} (h₂ : p ≫ P = u ≫ i) (h₁ : m ≫ j = i ≫ Q) :
    p ≫ P ≫ Q = (u ≫ m) ≫ j := by
  rw [reassoc_of% h₂, Category.assoc, h₁]
theorem comp_comp_eq_of_squares_symm {B : Type*} [Category* B] {a b c d e f : B} {p : a ⟶ b} {P : b ⟶ c} {Q : c ⟶ d} {u : a ⟶ e}
    {m : e ⟶ f} {i : e ⟶ c} {j : f ⟶ d} (h₁ : p ≫ P = u ≫ i) (h₂ : i ≫ Q = m ≫ j) : p ≫ P ≫ Q = (u ≫ m) ≫ j := by
  rw [reassoc_of% h₁, h₂, Category.assoc]
theorem comp_eq_of_eq_id {B : Type*} [Category* B] {c d : B} {x : c ⟶ c} (y : c ⟶ d) (hx : x = 𝟙 c) : x ≫ y = y := by
  rw [hx, Category.id_comp]
end abstr
section cx
variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B] {ι : Type*} {c : ComplexShape ι}
theorem deg_co {G : B ⥤ A} {F : A ⥤ B} (adj : G ⊣ F) [F.Additive] [G.Additive] {K : HomologicalComplex B c}
    {L : HomologicalComplex A c} {η : K ⟶ (F.mapHomologicalComplex c).obj L}
    (h : CoUniv (F.mapHomologicalComplex c) η) (a : ι) : CoUniv F (η.f a) := by
  obtain ⟨r, h₁, h₂⟩ := co_iso (complexAdjunction adj c) h
  have e : (((complexAdjunction adj c).homEquiv K L).symm η).f a = (adj.homEquiv (K.X a) (L.X a)).symm (η.f a) := by
    rw [Adjunction.homEquiv_counit]
    exact (adj.homEquiv_counit ..).symm
  have k₁ := congrArg (fun z => z.f a) h₁
  have k₂ := congrArg (fun z => z.f a) h₂
  dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at k₁ k₂
  rw [e] at k₁ k₂
  exact co_of adj (r.f a) k₁ k₂
theorem universal_degree_of_universal_complex {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) [F.Additive] [G.Additive] {K : HomologicalComplex B c}
    {L : HomologicalComplex A c} {φ : (F.mapHomologicalComplex c).obj L ⟶ K}
    (h : Univ (F.mapHomologicalComplex c) φ) (a : ι) : Univ F (φ.f a) := by
  obtain ⟨r, h₁, h₂⟩ := exists_inverse_homEquiv_of_universal (complexAdjunction adj c) h
  have e : ((complexAdjunction adj c).homEquiv L K φ).f a = adj.homEquiv (L.X a) (K.X a) (φ.f a) := by
    rw [Adjunction.homEquiv_unit]
    exact (adj.homEquiv_unit ..).symm
  have k₁ := congrArg (fun z => z.f a) h₁
  have k₂ := congrArg (fun z => z.f a) h₂
  dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at k₁ k₂
  rw [e] at k₁ k₂
  exact universal_of_inverse_homEquiv adj (r.f a) k₁ k₂
theorem couniversal_complex_of_degreewise {F : A ⥤ B} [F.Additive] {K : HomologicalComplex B c} {L : HomologicalComplex A c}
    {η : K ⟶ (F.mapHomologicalComplex c).obj L} (h : ∀ a, CoUniv F (η.f a)) :
    CoUniv (F.mapHomologicalComplex c) η := by
  intro N
  constructor
  · intro a b hab
    ext i
    exact (h i _).1 (congrArg (fun z => z.f i) hab)
  · intro g
    choose x hx using fun i => (h i (N.X i)).2 (g.f i)
    refine ⟨{ f := x, comm' := fun i j _ => (h i _).1 (comp_map_square_eq_of_comm (hx i) (hx j) (η.comm i j) (g.comm i j)) }, ?_⟩
    ext i
    exact hx i
theorem univ_mapHomologicalComplex_of_degreewise {F : A ⥤ B} [F.Additive] {K : HomologicalComplex B c} {L : HomologicalComplex A c}
    {φ : (F.mapHomologicalComplex c).obj L ⟶ K} (h : ∀ a, Univ F (φ.f a)) :
    Univ (F.mapHomologicalComplex c) φ := by
  intro M
  constructor
  · intro a b hab
    ext i
    exact (h i _).1 (congrArg (fun z => z.f i) hab)
  · intro g
    choose x hx using fun i => (h i (M.X i)).2 (g.f i)
    refine ⟨{ f := x, comm' := fun i j _ => (h j _).1 (map_square_comp_eq_of_comm (hx i) (hx j) (φ.comm i j) (g.comm i j)) }, ?_⟩
    ext i
    exact hx i
end cx
section tc
variable {A : Type*} [Category* A] [Abelian A] {T : A ⥤ A ⥤ A} [T.Additive] [∀ K, (T.obj K).Additive]
  [∀ K L : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctor K L T (ComplexShape.up ℤ)]
abbrev fib (n : ℤ) : Type := ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}
def isCol (K L : CochainComplex A ℤ) (n : ℤ) : IsColimit (Cofan.mk ((HomologicalComplex.mapBifunctor K L T (.up ℤ)).X n)
    fun i : fib n => HomologicalComplex.ιMapBifunctor K L T (.up ℤ) i.1.1 i.1.2 n i.2) :=
  (((T.mapBifunctorHomologicalComplex _ _).obj K).obj L).toGradedObject.isColimitCofanMapObj _ n
theorem ι₁ {K K' : CochainComplex A ℤ} (f : K ⟶ K') (L : CochainComplex A ℤ) (n a b : ℤ) (h) :
    HomologicalComplex.ιMapBifunctor K L T (.up ℤ) a b n h ≫ ((T.map₂CochainComplex.map f).app L).f n =
      (T.map (f.f a)).app (L.X b) ≫ HomologicalComplex.ιMapBifunctor K' L T (.up ℤ) a b n h := by
  refine (HomologicalComplex.ι_mapBifunctorMap f (𝟙 L) T (.up ℤ) a b n h).trans ?_
  exact congrArg ((T.map (f.f a)).app (L.X b) ≫ ·) (comp_eq_of_eq_id _ ((T.obj (K'.X a)).map_id (L.X b)))
theorem ι₂ (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ} (f : L ⟶ L') (n a b : ℤ) (h) :
    HomologicalComplex.ιMapBifunctor K L T (.up ℤ) a b n h ≫ ((T.map₂CochainComplex.obj K).map f).f n =
      (T.obj (K.X a)).map (f.f b) ≫ HomologicalComplex.ιMapBifunctor K L' T (.up ℤ) a b n h := by
  refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 K) f T (.up ℤ) a b n h).trans ?_
  exact comp_eq_of_eq_id _ (congrArg (fun z => z.app (L.X b)) (T.map_id (K.X a)))
end tc
variable {Λ : Type} [CommRing Λ]
theorem μ_inv (s : BilinearSheafBifunctors Λ) [HasTC s] (t : TS (psS Λ) s.T) (c : TS (psC Λ) s.BilinearTotalComplex) (hm : MuSpec s t c) {X Y : SmallScheme₂} (f : X ⟶ Y)
    (K L : Ch Λ Y) (a b n : ℤ) (h : a + b = n) :
    (t.μ f (K.X a) (L.X b)).inv ≫ (pb Λ f).map (CochainComplex.ιMapBifunctor K L (s.T Y) a b n h) =
      CochainComplex.ιMapBifunctor ((cpb Λ f).obj K) ((cpb Λ f).obj L) (s.T X) a b n h ≫ (c.μ f K L).inv.f n := by
  have e : (c.μ f K L).hom.f n ≫ (c.μ f K L).inv.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.hom_inv_id]
    rfl
  exact inv_comp_eq_of_retraction (t.μ f (K.X a) (L.X b)) e (hm f K L a b n h)
end CouniversalOnComplexes
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ComplexProjectionFormula
open CouniversalOnComplexes
variable {Λ : Type} [CommRing Λ]
theorem etaleProjectionFormula_total_complex (s : BilinearSheafBifunctors Λ) [HasTC s] (t : TS (psS Λ) s.T) (c : TS (psC Λ) s.BilinearTotalComplex) (hm : MuSpec s t c) (ht : EtaleProjectionFormula t) :
    EtaleProjectionFormula c := by
  intro X Y h _ K L η hη B
  have hd := deg_co (shriekPullbackAdj h Λ) hη
  refine couniversal_complex_of_degreewise fun n => ?_
  refine sum_co (pb Λ h) _ _ _ _ (isCol K ((cpb Λ h).obj B) n) (isCol L B n) _
    (fun i => ((s.T X).map (η.f i.1.1)).app ((pb Λ h).obj (B.X i.1.2)) ≫ (t.μ h (L.X i.1.1) (B.X i.1.2)).inv)
    (fun i => ht h (η.f i.1.1) (hd i.1.1) (B.X i.1.2)) fun i => ?_
  exact comp_comp_eq_of_squares (ι₁ (T := s.T X) η ((cpb Λ h).obj B) n i.1.1 i.1.2 i.2) (μ_inv s t c hm h L B i.1.1 i.1.2 n i.2)
theorem finiteProjectionFormula_total_complex (s : BilinearSheafBifunctors Λ) [HasTC s] (t : TS (psS Λ) s.T) (c : TS (psC Λ) s.BilinearTotalComplex) (hm : MuSpec s t c) (ht : FiniteProjectionFormula t) :
    FiniteProjectionFormula c := by
  intro X Y ν _ B' B c₀ hc M
  have hd := universal_degree_of_universal_complex (etalePullbackPushAdj Λ ν) hc
  have := FinitePushforwardColimits.push_isLeft (Λ := Λ) ν
  refine univ_mapHomologicalComplex_of_degreewise fun n => ?_
  refine universal_coproduct (etalePullbackPushAdj Λ ν) _ _ _ _ (isCol ((cpb Λ ν).obj M) B' n) (isCol M B n) _
    (fun i => (t.μ ν (M.X i.1.1) (B.X i.1.2)).hom ≫ ((s.T X).obj ((pb Λ ν).obj (M.X i.1.1))).map (c₀.f i.1.2))
    (fun i => ht ν (c₀.f i.1.2) (hd i.1.2) (M.X i.1.1)) fun i => ?_
  exact comp_comp_eq_of_squares_symm (hm ν M B i.1.1 i.1.2 n i.2) (ι₂ (T := s.T X) ((cpb Λ ν).obj M) c₀ n i.1.1 i.1.2 i.2)
end ComplexProjectionFormula
theorem complexTensorProjectionFormulas_holds (Λ : Type) [Field Λ] : ComplexTensorProjectionFormulas Λ := fun h _ t c hm =>
  ⟨ComplexProjectionFormula.etaleProjectionFormula_total_complex (bs Λ h) t c hm, ComplexProjectionFormula.finiteProjectionFormula_total_complex (bs Λ h) t c hm⟩
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
theorem tensorDataExists_holds (Λ : Type) [Field Λ] : TensorDataExists Λ := by
  have h1 := B.sheafTensorBilinearExact_holds Λ
  have := B.hasTotalComplexes_holds Λ h1
  obtain ⟨t⟩ := B.sheafTensorStructureExists_holds Λ
  obtain ⟨c, hc, ⟨sh⟩⟩ := B.complexTensorStructureExists_holds Λ h1 t
  have cx := B.totalComplexBifunctorProperties_holds Λ h1 h1
  have q := B.totalTensorPreservesQuasiIso_holds Λ h1 t
  obtain ⟨e, bil⟩ := B.derivedTensorLiftExists_holds Λ _ cx q
  obtain ⟨d, hd, ⟨shD⟩⟩ := B.derivedTensorStructureExists_holds Λ _ c sh cx q e
  have dx := B.derivedTensorDualsAndAmplitudes_holds Λ _ c sh cx q e
  have pc := B.complexTensorProjectionFormulas_holds Λ h1 t c hc
  have pd := B.derivedTensorProjectionFormulas_holds Λ _ c cx q e d hd
  exact B.stH Λ e.E d shD bil dx (pd.1 (pc.1 (B.sheafTensorEtaleProjectionFormula_holds Λ t))) (pd.2 (pc.2 (B.sheafTensorFiniteProjectionFormula_holds Λ t)))
end EtaleDuality
end
end
