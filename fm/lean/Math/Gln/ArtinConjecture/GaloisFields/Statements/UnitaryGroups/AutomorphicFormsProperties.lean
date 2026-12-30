import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
namespace ArtinGalois.UGrpF.N
open ArtinGalois.UGrp ArtinGalois.UGrpF

def SplitEmbeddingSpec : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)) (v : RamanujanSelberg.Pl Kp),
  Split D v → ∀ B : GL (Fin n) (Kv v), (∀ w, w ≠ v → loc D w (jSv D v B) = 1) ∧ locInf D (jSv D v B) = 1 ∧
    prS D v (loc D v (jSv D v B)) = B.val

def SplitEmbeddingMul : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)) (v : RamanujanSelberg.Pl Kp),
  Split D v → ∀ B B' : GL (Fin n) (Kv v), jSv D v (B * B') = jSv D v B * jSv D v B'

def RadXSet : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n))
  (X : Submodule (Q Kp D.d) (Fin n → Q Kp D.d)), IsoSub D X → ∀ g : UnitaryAdelicPoints₂ D,
    g ∈ stabilizerUnipotentRadical D X ↔ ((∀ x ∈ X, mA D g *ᵥ vA D x = vA D x) ∧
      (∀ y ∈ perp D X, mA D g *ᵥ vA D y - vA D y ∈ adelicSpan₂ D X) ∧ ∀ z, mA D g *ᵥ z - z ∈ adelicSpan₂ D (perp D X))

def SatUnique : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (D : AdelicGroupData Kp) (v : RamanujanSelberg.Pl Kp) (φ : D.H → ℂ)
  (a a' : Multiset ℂ), φ ≠ 0 → D.Sat v φ a → D.Sat v φ a' → a = a'

def PlaceOfRootUnique : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n))
  (K : Type) [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K) (v : RamanujanSelberg.Pl Kp) (s : Kv v),
    s * s = pv v (algebraMap Kp (A Kp) D.d) → ∃! w : RamanujanSelberg.Pl K, IsPlaceOfRoot D E v s w

def TopA : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)),
  @IsTopologicalGroup (UnitaryAdelicPoints₂ D) (topA D) _ ∧ @LocallyCompactSpace (UnitaryAdelicPoints₂ D) (topA D) ∧ @T2Space (UnitaryAdelicPoints₂ D) (topA D) ∧
    @DiscreteTopology (rat D).range (TopologicalSpace.induced Subtype.val (topA D))

def JRwSpec : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n))
  (K : Type) [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K), D.H = 1 → (∀ w : InfinitePlace K, w.IsComplex) →
  ∀ (w : {w : InfinitePlace Kp // w.IsReal}) (u : unitaryGroup (Fin n) ℂ), (∀ v, loc D v (realPlaceInclusion D E w u) = 1) ∧
    (∀ w' : InfinitePlace Kp, w' ≠ w.1 → ∀ i j, entInf D (realPlaceInclusion D E w u) w' i j = ((1 : Matrix (Fin n) (Fin n) _) i j, 0)) ∧
    ∀ i j, ((InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (entInf D (realPlaceInclusion D E w u) w i j).1 : ℝ) : ℂ) +
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (entInf D (realPlaceInclusion D E w u) w i j).2 : ℝ) * τOf (K := K) w.1 E.δ =
        (u : Matrix (Fin n) (Fin n) ℂ) i j

def ComplexPlaceEmbeddingSpec : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n))
  (K : Type) [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K)
  (w : {w : InfinitePlace Kp // w.IsComplex}) (B : GL (Fin n) ℂ), (∀ v, loc D v (complexPlaceInclusion D E w B) = 1) ∧
    (∀ w' : InfinitePlace Kp, w' ≠ w.1 → ∀ i j, entInf D (complexPlaceInclusion D E w B) w' i j = ((1 : Matrix (Fin n) (Fin n) _) i j, 0)) ∧
    ∀ i j, InfinitePlace.Completion.extensionEmbedding w.1 (entInf D (complexPlaceInclusion D E w B) w i j).1 +
      InfinitePlace.Completion.extensionEmbedding w.1 (entInf D (complexPlaceInclusion D E w B) w i j).2 * τOf (K := K) w.1 E.δ = B.val i j
end ArtinGalois.UGrpF.N
