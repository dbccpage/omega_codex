import Gln.Functoriality.Icosahedral.TotallyComplexTemperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
import Gln.Functoriality.Icosahedral.BaseChangeGL2Statement
import Gln.Functoriality.Icosahedral.BaseChangeCuspidalityStatement
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TotallyComplexBase
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
section
variable {F L : Fld} [NumberField F] [NumberField L]
def ExistsSplittingComplexTower (R B : Finset (AutomorphicTensorProduct.Pl F)) : Prop := ∀ (N : Fld) [NumberField N] (Z : Finset (AutomorphicTensorProduct.Pl Q0)), GalOver F N →
  ∃ (k : Fld) (_ : NumberField k) (_ : IsTotallyComplex k) (h : F ≤ k), RamifiedPrimeCyclicTower Z F k ∧ (∀ v ∈ B, SplitIn h v) ∧
    ∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ R → Dec P ⊓ Gal k ≤ Gal N
def GdS (π : CF F) (G : AutomorphicTensorProduct.Pl F → Prop) : Prop := (∀ v, G v → SphI {π} v) ∧ ∀ᶠ v in cofinite, G v
def TowersExistForFiniteSubsets (π : CF F) (G : AutomorphicTensorProduct.Pl F → Prop) : Prop :=
  ∀ R B : Finset (AutomorphicTensorProduct.Pl F), (∀ v, v ∈ R ↔ ¬ SphI {π} v) → (∀ v ∈ B, G v) → ExistsSplittingComplexTower R B
def HasBaseChangeTowerFamily (h : F ≤ L) (π : CF F) (G : AutomorphicTensorProduct.Pl F → Prop) : Prop :=
  ∀ (B : Finset (AutomorphicTensorProduct.Pl F)) (Z : Finset (AutomorphicTensorProduct.Pl Q0)), (∀ v ∈ B, G v) → ∃ (k : Fld) (_ : NumberField k) (_ : NumberField (L ⊔ k : Fld))
    (h' : F ≤ k) (A : Isob (L ⊔ k : Fld)), RamifiedPrimeCyclicTower Z F k ∧ (∀ v ∈ B, SplitIn h' v) ∧ IsBaseChangeExactAbove (h.trans le_sup_left) π (SphI {π}) A
def SphericalOverPlace (h : F ≤ L) (π : CF L) (v : AutomorphicTensorProduct.Pl L) : Prop := ∀ x, und h x = und h v → SphI {π} x
end
def ForAllExtensionsAndCuspForms (P : ∀ (F L : Fld) [NumberField F] [NumberField L], F ≤ L → CF F → Prop) : Prop :=
  ∀ (F L : Fld) [NumberField F] [NumberField L] (h : F ≤ L) (π : CF F), SolubleTowers.Adm F → π.rk = 2 → π.f.Unitary → P F L h π
def TotallyRealTranslatedTowers : Prop := ∀ (F₀ F : Fld) [NumberField F₀] [NumberField F] (h₀ : F₀ ≤ F) (R B : Finset (AutomorphicTensorProduct.Pl F)), IsTotallyReal F₀ →
  (∀ v ∈ B, ∀ r ∈ R, und h₀ v ≠ und h₀ r) → ExistsSplittingComplexTower R B
def GWp : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (d : ℕ) (R : Finset (AutomorphicTensorProduct.Pl k)) (η : ∀ v : AutomorphicTensorProduct.Pl k, Chr (ptV k v)),
  d.Prime → (∀ v ∈ R, Continuous (η v) ∧ η v ^ d = 1) → (∃ v ∈ R, η v ≠ 1) →
  ∃ (k' : Fld) (_ : NumberField k') (s σ ξ : _) (C : CycExt k k' d s σ ξ), ∀ v ∈ R, ξ.loc v = η v
def TowersOverBase : Prop := ∀ (F : Fld) [NumberField F] (R B : Finset (AutomorphicTensorProduct.Pl F)), Disjoint B R → ExistsSplittingComplexTower R B
def BaseChangeDatumOrCharacters : Prop := ForAllExtensionsAndCuspForms fun F L _ _ h π => ∃ (N : Fld) (_ : NumberField N) (R : Finset (AutomorphicTensorProduct.Pl F)), GalOver F N ∧ (∀ v, v ∈ R ↔ ¬ SphI {π} v) ∧
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [NumberField (L ⊔ k : Fld)] (h' : F ≤ k) n, SolubleTowers.PrimeCyclicTowerLe n F k →
    (∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ R → Dec P ⊓ Gal k ≤ Gal N) → ∃ A : Isob k, IsBaseChangeExactAbove h' π (SphI {π}) A ∧
      ((∃ D : Dat k, A = {D.π} ∧ ∀ v ∈ D.Sig, und h' v ∈ R ∧ SplitIn (le_sup_right : k ≤ L ⊔ k) v) ∨ ∀ a ∈ A, a.rk = 1)
def BaseFieldFamily : Prop := ForAllExtensionsAndCuspForms fun _ _ _ _ h π => ∀ G, TowersExistForFiniteSubsets π G → HasBaseChangeTowerFamily h π G
def TotallyComplexPatching : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L] (h : F ≤ L) (π : CF F) (G : AutomorphicTensorProduct.Pl F → Prop), π.rk = 2 → π.f.Unitary →
  GdS π G → IsTotallyComplex L → HasBaseChangeTowerFamily h π G → ∃ A, IsBaseChangeExactAbove h π G A
def TotallyComplexDescent : Prop := ∀ (F : Fld) [NumberField F] (π : CF F) (G : AutomorphicTensorProduct.Pl F → Prop), π.rk = 2 → π.f.Unitary → GdS π G →
  (∀ (L : Fld) [NumberField L] (h : F ≤ L), IsTotallyComplex L → ∃ A, IsBaseChangeExactAbove h π G A) →
  ∀ (L : Fld) [NumberField L] (h : F ≤ L), ∃ A, IsBaseChangeExactAbove h π G A
def BaseChangeGoodPairs : Prop := ForAllExtensionsAndCuspForms fun _ _ _ _ h π => ∀ G, GdS π G → TowersExistForFiniteSubsets π G → ∃ A, IsBaseChangeExactAbove h π G A
def BCw : Prop := ForAllExtensionsAndCuspForms fun F _ _ _ h π => ∀ (F₀ : Fld) [NumberField F₀] (h₀ : F₀ ≤ F), IsTotallyReal F₀ → ∃ A, IsBaseChangeExactAbove h π (SphericalOverPlace h₀ π) A
def BCs : Prop := ForAllExtensionsAndCuspForms fun _ _ _ _ h π => ∃ A, IsBaseChangeExactAbove h π (SphI {π}) A
def FamOf : Prop := BaseChangeDatumOrCharacters → SplittingBaseChange → BaseFieldFamily
def TowersOverBaseOf : Prop := GWp → TowersOverBase
def BrW : Prop := BCw → BaseChangeAndModularityGL2.AdmissibleFields₂.BaseChangeGL2Admissible
def BrS : Prop := BCs → BaseChangeAndModularityGL2.AdmissibleFields₂.BaseChangeGL2Sharp
def BrauerWeakCondition : Prop := BaseChangeAndModularityGL2.AdmissibleFields₂.BaseChangeGL2Admissible → BaseChangeAndModularityGL2.AdmissibleFields₂.BaseChangeGL2CuspidalAdmissible
def BrauerStrongCondition : Prop := BaseChangeAndModularityGL2.AdmissibleFields₂.BaseChangeGL2Sharp → BaseChangeAndModularityGL2.AdmissibleFields₂.BaseChangeGL2CuspidalSharp
end CyclicBaseChange.E.TotallyComplexBase
