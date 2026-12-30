import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.CountableModel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements

noncomputable section

namespace PadicSections
namespace G
namespace CountableModels

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections

def MarkedPlacesAuxiliaryStatement : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L], IsAlgClosed K → IsFunField K L →
    ∀ (T : Set (HPlace K L)), T.Finite → ∀ (Y : Set K), Y.Countable →
    ∃ cl : Finset (HPlace K L) → Set (HPlace K L), (∀ s, (cl s).Countable) ∧
      ∀ z : ℕ → HPlace K L, Function.Injective z → (∀ N, z N ∉ T) →
        (open Classical in ∀ N, cl ((Finset.range N).image z) ⊆ T ∪ Set.range z) →
        ∃ (k1 F1 : Type) (_ : Field k1) (_ : Field F1) (_ : Algebra k1 K) (_ : Algebra k1 F1)
          (_ : Algebra F1 L) (_ : Algebra k1 L) (_ : IsScalarTower k1 K L) (_ : IsScalarTower k1 F1 L),
          IsModel k1 K F1 L ∧ Countable k1 ∧ Y ⊆ Set.range (algebraMap k1 K) ∧
            ∀ V : HPlace K L, ¬ Off (F1 := F1) V ↔ V ∈ T ∪ Set.range z

structure Mod (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] where
  k1 : Type
  L1 : Type
  A1 : Type
  [fk1 : Field k1]
  [fL1 : Field L1]
  [fA1 : Field A1]
  [a1 : Algebra k1 K]
  [a2 : Algebra k1 L1]
  [a3 : Algebra L1 L]
  [a4 : Algebra k1 L]
  [t1 : IsScalarTower k1 K L]
  [t2 : IsScalarTower k1 L1 L]
  [a5 : Algebra L1 A1]
  model : IsModel k1 K L1 L
  cnt : Countable k1
  clA : IsAlgClosed A1 ∧ Algebra.IsAlgebraic L1 A1
  jA : A1 →+* A
  jOver : ∀ x : L1, jA (algebraMap L1 A1 x) = algebraMap L A (algebraMap L1 L x)
  e : HPlace k1 L1 → HPlace K L
  he : ∀ x, Over x (e x)

attribute [instance] Mod.fk1 Mod.fL1 Mod.fA1 Mod.a1 Mod.a2 Mod.a3 Mod.a4 Mod.t1 Mod.t2 Mod.a5

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A]

def IsModelRestriction (l : ℕ) (Md : Mod K L A) {T : Set (HPlace Md.k1 Md.L1)} {T' : Set (HPlace K L)}
    (rh : towerGaloisGroup₂ K L A l T' →* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T) : Prop :=
  ∀ (g : towerGaloisGroup₂ K L A l T') (y : twT Md.k1 Md.L1 Md.A1 l T) (y' : twT K L A l T'),
    (y' : A) = Md.jA (y : Md.A1) → ((g y' : twT _ _ _ _ _) : A) = Md.jA ((rh g y : twT _ _ _ _ _) : Md.A1)

def CountableModelHypotheses (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l : ℕ) : Prop :=
  IsAlgClosed K ∧ CharP K p ∧ p.Prime ∧ l.Prime ∧ l ≠ p ∧ IsFunField K L ∧ IsAlgClosed A ∧
    Algebra.IsAlgebraic L A

def ConstantExtensionRestrictionIso : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l : ℕ),
    CountableModelHypotheses K L A p l → Uncountable K → ∀ (Md : Mod K L A) (T : Set (HPlace Md.k1 Md.L1))
    (T' : Set (HPlace K L)), T.Finite → T' = Md.e '' T →
    (∀ y : twT Md.k1 Md.L1 Md.A1 l T, ∃ y' : twT K L A l T', (y' : A) = Md.jA (y : Md.A1)) ∧
    ∃ rh : towerGaloisGroup₂ K L A l T' ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T, Continuous rh ∧ Continuous rh.symm ∧
      IsModelRestriction l Md rh.toMonoidHom

def AuxiliaryStatementFifteen : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l m b n s : ℕ)
    (Q : Type) [Group Q], CountableModelHypotheses K L A p l → Uncountable K → ∀ (Md : Mod K L A)
    (S1 : Fin n → HPlace Md.k1 Md.L1) (P1 : Fin s → HPlace Md.k1 Md.L1) (ze1 : Md.k1)
    (nu : towerGaloisGroup₂ K L A l (Set.range (Md.e ∘ S1)) →* Q)
    (rh : towerGaloisGroup₂ K L A l (Set.range (Md.e ∘ S1)) ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l (Set.range S1)),
    IsModelRestriction l Md rh.toMonoidHom →
    FramedObjectHypotheses (A := A) l m b (Md.e ∘ S1) nu (algebraMap Md.k1 K ze1) (Md.e ∘ P1) →
    FramedObjectHypotheses (A := Md.A1) l m b S1 (nu.comp rh.symm.toMonoidHom) ze1 P1 ∧
    ∀ j, Same (dat K L A l m b j (Md.e ∘ S1) nu (algebraMap Md.k1 K ze1) (Md.e ∘ P1))
      (dat Md.k1 Md.L1 Md.A1 l m b j S1 (nu.comp rh.symm.toMonoidHom) ze1 P1)

end CountableModels
end G
end PadicSections
