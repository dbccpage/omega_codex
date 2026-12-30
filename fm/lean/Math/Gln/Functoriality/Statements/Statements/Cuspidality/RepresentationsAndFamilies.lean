import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.RepresentationStatement
import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R
def Eig {F : Type} [Field F] [NumberField F] {n : ℕ} (ψ : AutomorphicRepresentation.Fam F n) (b : TransferCuspidality.Fam F) : Prop := ∀ᶠ v in cofinite,
  (ψ.fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((ψ.fin v).ρ Φ).charpoly.roots = b v
structure SatakeFamilyBasicsOver (F : Type) [Field F] [NumberField F] : Prop where
  ex : ∀ n (π : AutomorphicRepresentation.Rep F n), IsUnitaryCuspidal π → ∃ a, Par π a ∧ TransferCuspidality.IsCuspidalFamily a ∧ Rank a n
  form : ∀ n (π : AutomorphicRepresentation.Rep F n), IsUnitaryCuspidal π → ∃ f : Form F, f.n = n ∧ ∀ v a, π.HasSatakeParameters v a → Sat v f.φ a
  up : ∀ n (a : TransferCuspidality.Fam F), TransferCuspidality.IsCuspidalFamily a → Rank a n → ∃ π : AutomorphicRepresentation.Rep F n, IsUnitaryCuspidal π ∧ Par π a
  uniq : ∀ n (π : AutomorphicRepresentation.Rep F n) a a', IsUnitaryCuspidal π → Par π a → (Par π a' ↔ TransferCuspidality.Iso a a')
  same : ∀ n n' (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') a a', IsUnitaryCuspidal π → IsUnitaryCuspidal π' → Par π a → Par π' a' → (Same π π' ↔ TransferCuspidality.Iso a a')
  eq : ∀ n (π π' : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → IsUnitaryCuspidal π' → Par π a → Par π' a → π = π'
  temp : ∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a → (π.RepTemperedAlmostEverywhere ↔ IsTemperedFamily₂ a)
  one : ∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a → (IsOne π ↔ TransferCuspidality.Iso a triv)
  expo : ∀ n (π : AutomorphicRepresentation.Rep F n), π.HasCentralExponent₃ 0 ↔ π.Unitary
def SatakeFamilyBasics : Prop := All SatakeFamilyBasicsOver
def TWa : Prop := All fun F _ _ => ∀ n (π π' : AutomorphicRepresentation.Rep F n) (χ : AutomorphicRepresentation.Rep F 1) v a c, IsUnitaryCuspidal π → IsUnitaryCuspidal π' → Twist π χ π' →
  π.HasSatakeParameters v a → χ.HasSatakeParameters v {c} → π'.HasSatakeParameters v (a.map (c * ·))
def TWb : Prop := All fun F _ _ => ∀ n (π : AutomorphicRepresentation.Rep F n) (χ : AutomorphicRepresentation.Rep F 1), IsUnitaryCuspidal π → IsUnitaryCuspidal χ → ∃ π', IsUnitaryCuspidal π' ∧ Twist π χ π'
def TwistCriterion : Prop := All fun F _ _ => ∀ n (π π' : AutomorphicRepresentation.Rep F n) (χ : AutomorphicRepresentation.Rep F 1) a a' c, IsUnitaryCuspidal π → IsUnitaryCuspidal π' → IsUnitaryCuspidal χ →
  Par π a → Par π' a' → Par χ (sing c) → (Twist π χ π' ↔ TransferCuspidality.Iso a' (tw c a))
structure ParameterFamilyComparisonOver (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop where
  eigR : ∀ n (π : AutomorphicRepresentation.Rep F n) φ a, IsUnitaryCuspidal π → π.Rec rec φ → Par π a → Eig φ a
  eigU : ∀ n (ψ : AutomorphicRepresentation.Fam F n) b b', Eig ψ b → (Eig ψ b' ↔ TransferCuspidality.Iso b b')
  eigI : ∀ n (ψ ψ' : AutomorphicRepresentation.Fam F n) b, (∀ v, (ψ.fin v).Iso (ψ'.fin v)) → Eig ψ b → Eig ψ' b
  eigS : ∀ n r (m : Fin r → ℕ) (τ : ∀ i, AutomorphicRepresentation.Rep F (m i)) (ψ : AutomorphicRepresentation.Fam F n) (t : Fin r → TransferCuspidality.Fam F), ψ.IsIsobaricSum rec τ (fun _ => 0) →
    (∀ i, Par (τ i) (t i)) → Eig ψ (∑ i, t i)
  eigT : ∀ n n' (φ : AutomorphicRepresentation.Fam F n) (φ' : AutomorphicRepresentation.Fam F n') ψ a a', φ.IsTensorFamily φ' ψ → Eig φ a → Eig φ' a' → Eig ψ (tensorSatake a a')
  single : ∀ n r (m : Fin r → ℕ) (τ : ∀ i, AutomorphicRepresentation.Rep F (m i)) (ψ : AutomorphicRepresentation.Fam F n), ψ.IsIsobaricSum rec τ (fun _ => 0) → r = 1 → ∃ P, IsCuspidalWithParameters rec P ψ
def ParameterFamilyComparison : Prop := AutomorphicRepComparison.AllR fun rec => All (ParameterFamilyComparisonOver rec)
def USum (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {n : ℕ} (ψ : AutomorphicRepresentation.Fam F n) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ) (τ : ∀ i, AutomorphicRepresentation.Rep F (m i)), ψ.IsIsobaricSum rec τ fun _ => 0
structure TransferEigenvaluesOver (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop where
  sym : ∀ (π : AutomorphicRepresentation.Rep F 2) α β k, IsUnitaryCuspidal π → Par π (two α β) → (∃ ψ, SymOf rec k π ψ ∧ USum rec ψ) ∧
    ∀ ψ, SymOf rec k π ψ → Eig ψ (TransferCuspidality.sym α β k)
  ten : ∀ n n' (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n'), IsUnitaryCuspidal π → IsUnitaryCuspidal π' → n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere →
    ∃ ψ, TenOf rec π π' ψ ∧ USum rec ψ
  res : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a →
    (∃ ψ : AutomorphicRepresentation.Fam K n, ResOf rec π ψ ∧ USum rec ψ) ∧ ∀ ψ : AutomorphicRepresentation.Fam K n, ResOf rec π ψ → Eig ψ (bc K a)
  ind : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep K n) b, IsUnitaryCuspidal π → Par π b →
    (∃ ψ : AutomorphicRepresentation.Fam F (n * Module.finrank F K), IndOf rec π ψ ∧ USum rec ψ) ∧
    ∀ l (ψ : AutomorphicRepresentation.Fam F l), IndOf rec π ψ → Eig ψ (automorphicInductionSatake F b)
def TransferEigenvalues : Prop := AutomorphicRepComparison.ForAllAdmissibleFields TransferEigenvaluesOver
def UnitarySumMembersCuspidality : Prop := AutomorphicRepComparison.AllR fun rec => All fun F _ _ => ∀ n (ψ : AutomorphicRepresentation.Fam F n) b, USum rec ψ → Eig ψ b → Aut b ∧ Rank b n ∧
  (∀ l (D : AutomorphicRepresentation.Rep F l) d, IsUnitaryCuspidal D → Par D d → (Member rec D ψ ↔ IsCuspidalConstituent d b)) ∧
  (∀ l (D : AutomorphicRepresentation.Rep F l), Member rec D ψ → ∃ D' : AutomorphicRepresentation.Rep F l, IsUnitaryCuspidal D' ∧ D'.V = D.V ∧ Member rec D' ψ) ∧
  ∀ (P : AutomorphicRepresentation.Rep F n) p, IsUnitaryCuspidal P → Par P p → (IsCuspidalWithParameters rec P ψ ↔ TransferCuspidality.Iso p b)
structure SingleTransfersOver (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop where
  sym : ∀ (π : AutomorphicRepresentation.Rep F 2) α β k, IsUnitaryCuspidal π → Par π (two α β) → (∀ P p, IsUnitaryCuspidal P → Par P p → (IsSym rec k π P ↔ TransferCuspidality.Iso p (TransferCuspidality.sym α β k))) ∧
    ((∃ P, IsSym rec k π P) ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k)) ∧ (HasChar rec π k ↔ HasChr α β k)
  ten : ∀ n n' (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') a a', IsUnitaryCuspidal π → IsUnitaryCuspidal π' → Par π a → Par π' a' →
    (Fixes rec π' π → Aut (TransferCuspidality.tensorSatake a a') ∧ IsCuspidalConstituent a (TransferCuspidality.tensorSatake a a')) ∧ (n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere →
      (∀ P p, IsUnitaryCuspidal P → Par P p → (IsCuspidalTensorProduct rec π π' P ↔ TransferCuspidality.Iso p (TransferCuspidality.tensorSatake a a'))) ∧
      ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake a a')) ∧ (Fixes rec π' π ↔ IsCuspidalConstituent a (TransferCuspidality.tensorSatake a a')))
  res : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a →
    Aut (bc K a) ∧ (∀ (P : AutomorphicRepresentation.Rep K n) p, IsUnitaryCuspidal P → Par P p → (IsCuspidalBaseChange₂ rec π P ↔ TransferCuspidality.Iso p (bc K a))) ∧
    ((∃ P : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π P) ↔ TransferCuspidality.IsCuspidalFamily (bc K a)) ∧
    ((∃ (ψ : AutomorphicRepresentation.Fam K n) (o : AutomorphicRepresentation.Rep K 1), ResOf rec π ψ ∧ IsOne o ∧ Member rec o ψ) ↔ IsCuspidalConstituent triv (bc K a))
  ind : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → ∀ n (π : AutomorphicRepresentation.Rep K n) b, IsUnitaryCuspidal π → Par π b →
    Aut (automorphicInductionSatake F b) ∧ (∀ l (P : AutomorphicRepresentation.Rep F l) p, IsUnitaryCuspidal P → Par P p → (IsCuspidalAutomorphicInduction rec π P ↔ TransferCuspidality.Iso p (automorphicInductionSatake F b))) ∧
    ((∃ P : AutomorphicRepresentation.Rep F (n * Module.finrank F K), IsCuspidalAutomorphicInduction rec π P) ↔ TransferCuspidality.IsCuspidalFamily (automorphicInductionSatake F b))
def SingleTransfers : Prop := AutomorphicRepComparison.ForAllAdmissibleFields SingleTransfersOver
def IcosahedralCriterionRankThree₂ : Prop := GL2 fun _ _ _ _ α β => ¬ IsDihedral₂ α β → ¬ IsTetrahedral α β → ¬ IsOctahedral α β →
  (∃ D, TransferCuspidality.IsCuspidalFamily D ∧ Rank D 3 ∧ TransferCuspidality.Iso (TransferCuspidality.sym α β 5) (TransferCuspidality.tensorSatake D (two α β))) → IsQuasiIcosahedral α β
def SelfTwistTypeComparison : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => (∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a → (SelfTwist π ↔ SelfTw a)) ∧
  ∀ (π : AutomorphicRepresentation.Rep F 2) α β, IsUnitaryCuspidal π → Par π (two α β) →
    (IsTetrahedralType rec π ↔ IsTetrahedral α β) ∧ (IsOctahedralType rec π ↔ IsOctahedral α β) ∧ (IsQuasiIcosahedralType rec π ↔ IsQuasiIcosahedral α β)
def PoleCriterionForAll : Prop := AutomorphicRepComparison.AllR fun rec => All fun F _ _ => PoleCrit F rec
def SymmetricPowerCriterionForAll : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => SymCrit F rec
def TensorCriterionAdmissible : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => TensorRepresentationCriterion F rec
def SelfTwistCriterionForAll : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => SelfCrit F rec
def ExtensionCriteriaForAll : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K →
  BaseChangeCuspidalityCriterion F rec K ∧ BaseChangeCuspidalOfSymSixCuspidal F rec K ∧ AutomorphicInductionCriterion F rec K
end TransferCuspidality.R
