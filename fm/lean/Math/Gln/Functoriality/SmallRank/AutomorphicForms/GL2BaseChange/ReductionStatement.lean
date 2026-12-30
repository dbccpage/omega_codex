import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
inductive RamifiedPrimeCyclicTower (Z : Finset (AutomorphicTensorProduct.Pl Q0)) : Fld → Fld → Prop
  | refl (k : Fld) : RamifiedPrimeCyclicTower Z k k
  | step (k k' k'' : Fld) [NumberField k'] [NumberField k''] (d : ℕ) (s σ η) (C : CycExt k' k'' d s σ η) :
      RamifiedPrimeCyclicTower Z k k' → d.Prime → (∃ p : AutomorphicTensorProduct.Pl k', und (rationals_le k') p ∉ Z ∧ ¬ η.Unr p) → RamifiedPrimeCyclicTower Z k k''
section
variable {F L : Fld} [NumberField F] [NumberField L]
def IsUnramifiedAtConjugates (π : CF F) (v : AutomorphicTensorProduct.Pl F) : Prop := SphI {π} v ∧ ∀ [IsCMField F], SphI {π} (AutomorphicTensorProduct.cv v)
def IsBaseChangeExactAbove (h : F ≤ L) (π : CF F) (G : AutomorphicTensorProduct.Pl F → Prop) (A : Isob L) : Prop := AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧
  (∀ w, G (und h w) → SphI A w ∧ satI A w = (satI {π} (und h w)).map (· ^ fd h w)) ∧ ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl h))
end
def ForAllExtensionsAndCuspForms₂ (P : ∀ (F L : Fld) [NumberField F] [NumberField L], F ≤ L → CF F → Prop) : Prop :=
  ∀ (F L : Fld) [NumberField F] [NumberField L] (h : F ≤ L) (π : CF F), IsTotallyRealOrCM₂ F → π.rk = 2 → π.f.Unitary → P F L h π
def Via {F : Fld} [NumberField F] (R : Finset (AutomorphicTensorProduct.Pl F)) (k : Fld) : Prop :=
  ∃ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl R ∧ Tower (ovr (↑R : Set (AutomorphicTensorProduct.Pl F))) Q.k k
def PrescribedDecompositionFields : Prop := ∀ (F N : Fld) [NumberField F] [NumberField N] (R B : Finset (AutomorphicTensorProduct.Pl F)) (Z : Finset (AutomorphicTensorProduct.Pl Q0)), IsTotallyRealOrCM₂ F → GalOver F N →
  (∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) → ∃ (k : Fld) (_ : NumberField k) (_ : IsCMField k) (h : F ≤ k), Base k ∧ RamifiedPrimeCyclicTower Z F k ∧
    (∀ v ∈ B, SplitIn h v) ∧ Via R k ∧ ∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ R → Dec P ⊓ Gal k ≤ Gal N
def TowerTranslation : Prop := ∀ (F k L : Fld) [NumberField F] [NumberField k] [NumberField L] (h : F ≤ L) (Z : Finset (AutomorphicTensorProduct.Pl Q0)),
  (∀ p ∉ Z, UnrIn (rationals_le L) p) → RamifiedPrimeCyclicTower Z F k → ∃ (h' : F ≤ k) (_ : NumberField (L ⊔ k : Fld)), RamifiedPrimeCyclicTower Z L (L ⊔ k) ∧ (∃ n, SolubleTowers.PrimeCyclicTowerLe n F k) ∧
    (∀ w, SplitIn h' (und h w) → SplitIn (le_sup_left : L ≤ L ⊔ k) w) ∧
    ∀ (M : Fld) [NumberField M], L ≤ M → (∀ p ∉ Z, UnrIn (rationals_le M) p) → M.relfinrank (M ⊔ k) = L.relfinrank (L ⊔ k)
def BaseChangeDichotomy : Prop := ForAllExtensionsAndCuspForms₂ fun F L _ _ h π => ∃ (N : Fld) (_ : NumberField N) (R : Finset (AutomorphicTensorProduct.Pl F)), GalOver F N ∧ (∀ v, v ∈ R ↔ ¬ SphI {π} v) ∧
  ∀ (k : Fld) [NumberField k] [IsCMField k] [NumberField (L ⊔ k : Fld)] (h' : F ≤ k) n, Base k → SolubleTowers.PrimeCyclicTowerLe n F k → Via R k →
    (∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ R → Dec P ⊓ Gal k ≤ Gal N) → ∃ A : Isob k, IsBaseChangeExactAbove h' π (SphI {π}) A ∧
      ((∃ D : Dat k, A = {D.π} ∧ ∀ v ∈ D.Sig, und h' v ∈ R ∧ SplitIn (le_sup_right : k ≤ L ⊔ k) v) ∨ ∀ a ∈ A, a.rk = 1)
def CharacterBaseChange₂ : Prop := ∀ (k M : Fld) [NumberField k] [NumberField M] (h : k ≤ M) (A : Isob k), AutomorphicTensorProduct.Unit A → (∀ a ∈ A, a.rk = 1) →
  ∃ A' : Isob M, AutomorphicTensorProduct.Unit A' ∧ rank A' = rank A ∧ (∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)) ∧
    ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))
def HasBaseChangeTowerFamily₂ {F L : Fld} [NumberField F] [NumberField L] (h : F ≤ L) (π : CF F) : Prop :=
  ∀ (B : Finset (AutomorphicTensorProduct.Pl F)) (Z : Finset (AutomorphicTensorProduct.Pl Q0)), (∀ v ∈ B, IsUnramifiedAtConjugates π v) → ∃ (k : Fld) (_ : NumberField k) (_ : NumberField (L ⊔ k : Fld))
    (h' : F ≤ k) (A : Isob (L ⊔ k : Fld)), RamifiedPrimeCyclicTower Z F k ∧ (∀ v ∈ B, SplitIn h' v) ∧ IsBaseChangeExactAbove (h.trans le_sup_left) π (SphI {π}) A
def BaseChangeFamilyExists : Prop := ForAllExtensionsAndCuspForms₂ fun _ _ _ _ h π => HasBaseChangeTowerFamily₂ h π
def TotallyComplexPatching₂ : Prop := ForAllExtensionsAndCuspForms₂ fun _ L _ _ h π => IsTotallyComplex L → HasBaseChangeTowerFamily₂ h π → ∃ A, IsBaseChangeExactAbove h π (IsUnramifiedAtConjugates π) A
def BaseChangeTotallyComplex : Prop := ForAllExtensionsAndCuspForms₂ fun _ L _ _ h π => IsTotallyComplex L → ∃ A, IsBaseChangeExactAbove h π (IsUnramifiedAtConjugates π) A
def BaseChangeGL2₂ : Prop := ForAllExtensionsAndCuspForms₂ fun _ _ _ _ h π => ∃ A, IsBaseChangeExactAbove h π (IsUnramifiedAtConjugates π) A
end CyclicBaseChange.E
