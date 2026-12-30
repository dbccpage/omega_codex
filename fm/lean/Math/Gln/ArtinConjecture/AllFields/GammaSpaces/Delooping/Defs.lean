import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace StableRange
variable {T : Type} [Finite T] (A : Set T) {K L M : FinPt}

@[simp] lemma null_comp (f : L ⟶ M) : FinPt.null K L ≫ f = FinPt.null K M := rfl
@[simp] lemma comp_null (f : K ⟶ L) : f ≫ FinPt.null L M = FinPt.null K M := FinPt.hom_ext fun k => by simp [FinPt.null]

def cop (K : FinPt) : FinPt := .of ({t // t ∉ A} × K)

open scoped Classical in
def cin (K : FinPt) (t : T) : K ⟶ cop A K := ⟨fun k => if h : t ∈ A then none else some (⟨t, h⟩, k)⟩

def copowerDesc (u : T → (K ⟶ L)) (_ : ∀ t ∈ A, u t = FinPt.null K L) : cop A K ⟶ L := ⟨fun x => (u x.1.1).fn x.2⟩

variable {A}

lemma copower_inclusion_eq_null_of_mem {t : T} (h : t ∈ A) : cin A K t = FinPt.null _ _ := FinPt.hom_ext fun _ => dif_pos h

lemma copower_inclusion_apply (x : cop A K) : (cin A K x.1.1).fn x.2 = some x := dif_neg x.1.2

@[reassoc (attr := simp)] lemma copower_inclusion_comp_copowerDesc (u : T → (K ⟶ L)) (h) (t : T) : cin A K t ≫ copowerDesc A u h = u t := by
  by_cases ht : t ∈ A
  · rw [copower_inclusion_eq_null_of_mem ht, h t ht, null_comp]
  · exact FinPt.hom_ext fun k => congrArg (Option.bind · (copowerDesc A u h).fn) (copower_inclusion_apply (A := A) (⟨t, ht⟩, k))

lemma cop_ext {f g : cop A K ⟶ L} (h : ∀ t, cin A K t ≫ f = cin A K t ≫ g) : f = g := FinPt.hom_ext fun x => by
  simpa only [FinPt.comp_fn, copower_inclusion_apply, Option.bind_some] using congrArg (FinPt.Hom.fn · x.2) (h x.1.1)

structure SimplicialEndofunctor : Type 1 where
  obj : SimplexCategoryᵒᵖ → FinPt → FinPt
  map {n m} {K L} : (n ⟶ m) → (K ⟶ L) → (obj n K ⟶ obj m L)
  map_id (n K) : map (𝟙 n) (𝟙 K) = 𝟙 _
  map_comp {n m l K L M} (θ : n ⟶ m) (η : m ⟶ l) (f : K ⟶ L) (g : L ⟶ M) : map θ f ≫ map η g = map (θ ≫ η) (f ≫ g)

attribute [simp] SimplicialEndofunctor.map_id SimplicialEndofunctor.map_comp

@[reducible] def sm {B : SSet.{0}} [B.Finite] (A : B.Subcomplex) : SimplicialEndofunctor where
  obj n K := cop (A.obj n) K
  map {n m K L} θ f := copowerDesc _ (fun t => f ≫ cin _ L (B.map θ t)) fun t h => by rw [copower_inclusion_eq_null_of_mem (A := A.obj m) (A.map θ h), comp_null]
  map_id n K := cop_ext (by simp)
  map_comp θ η f g := cop_ext (by simp)

@[reducible] def SimplicialEndofunctor.at (Φ : SimplicialEndofunctor) (n : SimplexCategoryᵒᵖ) (X : GammaSet₂) : GammaSet₂ where
  obj K := X.obj (Φ.obj n K)
  map f := X.map (Φ.map (𝟙 n) f)
  map_id K := by simp
  map_comp f g := by rw [← X.map_comp, Φ.map_comp, Category.id_comp]

@[reducible] def SimplicialEndofunctor.on (Φ : SimplicialEndofunctor) (X : GSp) : GSp where
  obj n := Φ.at n (X.obj n)
  map {n m} θ :=
    { app K := (X.map θ).app _ ≫ (X.obj m).map (Φ.map θ (𝟙 K))
      naturality K L f := by simp [← Functor.map_comp] }
  map_id n := NatTrans.ext (funext fun K => by simp)
  map_comp θ η := NatTrans.ext (funext fun K => by simp [← (X.obj _).map_comp, -Functor.map_comp, X.map_comp θ η])

@[reducible] def SimplicialEndofunctor.along (Φ : SimplicialEndofunctor) : GSp ⥤ GSp where
  obj := Φ.on
  map {X Y} f :=
    { app n := { app K := (f.app n).app _, naturality K L g := (f.app n).naturality _ }
      naturality n m θ := NatTrans.ext (funext fun K => by simp [NatTrans.naturality_app_assoc]) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (R : Type) [CommRing R]

def raise : ChainComplex (ModuleCat.{0} R) ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ where
  obj C := C.augment (X := ModuleCat.of R PUnit) 0 comp_zero
  map f :=
    { f i := Nat.casesOn i (𝟙 _) f.f
      comm' := by
        rintro _ (_ | j) rfl
        · rfl
        · exact f.comm (j + 1) j }
  map_id _ := HomologicalComplex.hom_ext _ _ fun i => by cases i <;> rfl
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun i => by cases i <;> rfl

def raises (N : ℕ) : ChainComplex (ModuleCat.{0} R) ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ := N.rec (𝟭 _) fun _ F => F ⋙ raise R

end StableRange

def deloop : GSp ⥤ GSp := (StableRange.sm (SSet.boundary 1)).along

def iteratedDeloop (N : ℕ) : GSp ⥤ GSp := N.rec (𝟭 _) fun _ F => F ⋙ deloop

variable (R : Type) [CommRing R]

def redLinRel (X : GammaSet₂) : Submodule R (X.obj .one →₀ R) :=
  .span R (Set.range fun x : X.obj .nil => Finsupp.single (X.map (FinPt.null .nil .one) x) 1)

lemma redLinRel_le {X Y : GammaSet₂} (f : X ⟶ Y) : redLinRel R X ≤ (redLinRel R Y).comap (Finsupp.lmapDomain R R (f.app .one)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨f.app _ x, by simp⟩

def redLin : GammaSet₂ ⥤ ModuleCat.{0} R where
  obj X := .of R ((X.obj .one →₀ R) ⧸ redLinRel R X)
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ _ (redLinRel_le R f))
  map_id X := by ext; simp
  map_comp f g := by ext; simp

def reducedChains : GSp ⥤ ChainComplex (ModuleCat.{0} R) ℕ := each _ (redLin R) ⋙ alternatingFaceMapComplex _

end ArtinAllFields.GammaSpaceModel
