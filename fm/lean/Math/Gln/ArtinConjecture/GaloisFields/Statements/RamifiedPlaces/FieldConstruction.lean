import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Krasner
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.SplitCompletely
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.GaloisTowerLayers
open DworkFamily.St ArtinGalois.DeepPlaceCyclicExtension

def IsPrimeDegreeGaloisStep (E E' : Fld) : Prop := ∃ (h : E ≤ E'), FiniteDimensional ℚ E' ∧
  (letI := ArtinGalois.alg h; IsGalois E E' ∧ (Module.finrank E E').Prime)

def NormalQ (N : Fld) : Prop := ∀ g : AbsGaloisRat, ∀ x ∈ N, g x ∈ N

def NormalFieldControllingCompletions : Prop := LocalCorrespondence.LLC → ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub → ∀ (k L : Fld) [NumberField k] (hkL : k ≤ L) (hL : FiniteDimensional ℚ L)
  (Z : Finset (RamanujanSelberg.Pl k)) (y : Z → LocalCorrespondence.LF) (jw : ∀ w : Z, LocalCorrespondence.Ext (LocalCorrespondence.lf w.1) (y w)),
    ∃ N : Fld, FiniteDimensional ℚ N ∧ L ≤ N ∧ NormalQ N ∧ ∀ (A : Fld) [NumberField A] (hA : k ≤ A) (w : Z)
      (v1 : RamanujanSelberg.Pl A), (letI := ArtinGalois.alg hA; v1.under (𝓞 k) = w.1) →
      (∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 A) = v1.asIdeal → DecompositionGroupAt Q ⊓ Gal A ≤ Gal N) →
      letI := ArtinGalois.alg hA; ∃ (j1 : LocalCorrespondence.Ext (LocalCorrespondence.lf w.1) (LocalCorrespondence.lf v1)) (i : LocalCorrespondence.Ext (y w) (LocalCorrespondence.lf v1)),
        j1.Over ∧ Compat (jw w) i j1

def Tower : Prop := ∀ (k : Fld) [NumberField k] (Z : Finset (RamanujanSelberg.Pl k)) (N : Fld) (hN : FiniteDimensional ℚ N)
    (hn : NormalQ N), ∃ F : Fld, FiniteDimensional ℚ F ∧ ArtinGalois.Data.TotReal F ∧ Relation.ReflTransGen IsPrimeDegreeGaloisStep ⊥ F ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (∃ w ∈ Z, Q.under (𝓞 k) = w.asIdeal) → DecompositionGroupAt Q ⊓ Gal F ≤ Gal N

def ChainAb : Prop := ∀ {k k' L K : Fld} [NumberField k] (hS : ArtinGalois.FieldTowers.Setting k k' L K), Relation.ReflTransGen IsPrimeDegreeGaloisStep k k'

def Layer : Prop := ∀ {k k' L K : Fld} (hS : ArtinGalois.FieldTowers.Setting k k' L K) [NumberField k] [IsCMField k] (F : Fld)
    (hF : FiniteDimensional ℚ F) (hc : Relation.ReflTransGen IsPrimeDegreeGaloisStep ⊥ F) (M'' : Fld) [NumberField M''],
    k' ⊔ F ≤ M'' → ArtinGalois.FieldTowers.ALayer (k' ⊔ F) (L ⊔ F) M'' →
      ∃ (M : Fld) (_ : NumberField M), ArtinGalois.FieldTowers.ALayer k' L M ∧ ArtinGalois.TopFieldSteps.StepsTC M M''

def FieldsC2 : Prop := NormalFieldControllingCompletions → Tower → ChainAb → Layer → ArtinGalois.KrasnerFieldConstruction.FieldsC
end ArtinGalois.GaloisTowerLayers
