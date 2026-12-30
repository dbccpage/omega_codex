import Gln.Functoriality.Icosahedral.ArchimedeanEquationGL5GL2
import Gln.Functoriality.Icosahedral.SelfDualDescentGL3
import Gln.Functoriality.Icosahedral.StrongArtinStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂ Sol PrimeCyclicTowerLe)
open CMBaseChange (Unr Sys LocalBaseChangeRelation heckeCharIsobaric)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
structure Ico (Q : Type) [Group Q] where
  H2 : Subgroup Q
  H4 : Subgroup Q
  H12 : Subgroup Q
  ω : H12 →* ℂˣ
  card : Nat.card Q = 60
  l24 : H2 ≤ H4
  orderFour_le_orderTwelve : H4 ≤ H12
  c2 : Nat.card H2 = 2
  c4 : Nat.card H4 = 4
  c12 : Nat.card H12 = 12
  kω : ∀ h : H12, ω h = 1 ↔ (h : Q) ∈ H4
  ord : ∀ g : Q, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5
  ord4 : ∀ g ∈ H4, g * g = 1
  mean : ∀ F : ℕ → ℂ, ∑ᶠ g : Q, F (orderOf g) = F 1 + 15 * F 2 + 20 * F 3 + 24 * F 5
  perf : ∀ χ : Q →* ℂˣ, χ = 1
  rev : ∀ g : Q, g ≠ 1 → ∃ s : Q, s * g * s⁻¹ = g⁻¹ ∧ s ∉ Subgroup.zpowers g
  ind1 : ∀ g : Q, Nat.card {x : Q ⧸ H12 // g • x = x} = if orderOf g = 1 then 5 else if orderOf g = 2 then 1 else if orderOf g = 3 then 2 else 0
  indω : ∀ g : Q, ∑ᶠ x : Q ⧸ H12, (if h : x.out⁻¹ * g * x.out ∈ H12 then (ω ⟨_, h⟩ : ℂ) else 0) =
    if orderOf g = 1 then 5 else if orderOf g = 2 then 1 else if orderOf g = 3 then -1 else 0
def Klein : Prop := ∀ (Γ Q : Type) [Group Γ] [Group Q] [Finite Q] (ρ : Γ →* Mat 2 ℂ) (p : Γ →* Q), Function.Surjective p →
  (∀ g, p g = 1 ↔ ∃ c : ℂ, ρ g = c • 1) → ¬ Group.IsSolvable Q → Nonempty (Ico Q)
section defs
variable {k K : Fld}
def orderModFixingSubgroup (L : Fld) (g : G) : ℕ := sInf {n | 0 < n ∧ g ^ n ∈ Gal L}
def valueByOrder (a b c d : ℂ) (n : ℕ) : ℂ := if n = 1 then a else if n = 2 then b else if n = 3 then c else d
def res (h : k ≤ K) (ρ : Gal k →* Mat 2 ℂ) : Gal K →* Mat 2 ℂ :=
  ρ.comp (Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone h))
def IsIrreducibleNonsoluble (ρ : Gal k →* Mat 2 ℂ) : Prop := HasFiniteLevel₅ ρ ∧ Irred ρ ∧ ¬ Sol ρ
def ipG (k L : Fld) (θ θ' : G → ℂ) : ℂ := ∑ᶠ x : Gal k ⧸ (Gal L).subgroupOf (Gal k), θ (x.out : G) * θ' (x.out : G)⁻¹
def Per (k L : Fld) (θ : G → ℂ) : Prop := ∀ g ∈ Gal k, ∀ h ∈ Gal L, θ (g * h) = θ g
def adT (ρ : Gal k →* Mat 2 ℂ) (g : G) : ℂ := WeilDeligneTheory.ch ρ g * WeilDeligneTheory.ch ρ g⁻¹ - 2
def IsCyclicStep (E E' : Fld) [NumberField E] [NumberField E'] (d : ℕ) : Prop := ∃ s σ η, CycExt E E' d s σ η
end defs
structure IcosahedralFields (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ) where
  L : Fld
  K5 : Fld
  K15 : Fld
  K30 : Fld
  [numberFieldExtension : NumberField L]
  [n5 : NumberField K5]
  [n15 : NumberField K15]
  [n30 : NumberField K30]
  ω : Gal K5 →* ℂˣ
  gal : GalOver k L
  ker : ∀ g : Gal k, (g : G) ∈ Gal L ↔ ∃ c : ℂ, ρ g = c • 1
  l5 : k ≤ K5
  r5 : k.relfinrank K5 = 5
  rL : k.relfinrank L = 60
  s15 : IsCyclicStep K5 K15 3
  s30 : IsCyclicStep K15 K30 2
  sL : IsCyclicStep K30 L 2
  kω : ∀ g : Gal K5, ω g = 1 ↔ (g : G) ∈ Gal K15
  ord : ∀ g ∈ Gal k, orderModFixingSubgroup L g = 1 ∨ orderModFixingSubgroup L g = 2 ∨ orderModFixingSubgroup L g = 3 ∨ orderModFixingSubgroup L g = 5
  ord4 : ∀ g ∈ Gal K15, g * g ∈ Gal L
  dvd : ∀ g ∈ Gal k, ∀ n : ℤ, g ^ n ∈ Gal L ↔ (orderModFixingSubgroup L g : ℤ) ∣ n
  cj : ∀ g ∈ Gal k, ∀ s ∈ Gal k, ∀ h ∈ Gal L, orderModFixingSubgroup L (s * g * s⁻¹ * h) = orderModFixingSubgroup L g
  mean : ∀ F : ℕ → ℂ, ∑ᶠ x : Gal k ⧸ (Gal L).subgroupOf (Gal k), F (orderModFixingSubgroup L (x.out : G)) = F 1 + 15 * F 2 + 20 * F 3 + 24 * F 5
  perf : ∀ χ : Gal k →* ℂˣ, (∀ g : Gal k, (g : G) ∈ Gal L → χ g = 1) → χ = 1
  ind1 : ∀ g ∈ Gal k, induceCharacter (Gal k) (Gal K5) (restrictConjCharacter (Gal K5) 1 fun _ => 1) g = valueByOrder 5 1 2 0 (orderModFixingSubgroup L g)
  indω : ∀ g ∈ Gal k, induceCharacter (Gal k) (Gal K5) (restrictConjCharacter (Gal K5) 1 (subgroupExtendByZero₃ fun x => (ω x : ℂ))) g = valueByOrder 5 1 (-1) 0 (orderModFixingSubgroup L g)
  ex : ∀ n, n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 → ∃ g ∈ Gal k, orderModFixingSubgroup L g = n
  sylowFiveConj : ∀ g ∈ Gal k, ∀ g' ∈ Gal k, orderModFixingSubgroup L g = 5 → orderModFixingSubgroup L g' = 5 → ∃ s ∈ Gal k, ∃ n : ℕ, (s * g' * s⁻¹)⁻¹ * g ^ n ∈ Gal L
  eig : ∀ g ∈ Gal k, ∃ a : ℂ, IsPrimitiveRoot a (orderModFixingSubgroup L g) ∧ adT ρ g = a + a⁻¹
  cyc : ∀ g ∈ Gal k, orderModFixingSubgroup L g ≠ 1 → ∃ (E : Fld) (_ : NumberField E) (χ₁ χ₂ : Gal E →* ℂˣ) (s : G), k ≤ E ∧ IsCyclicStep E L (orderModFixingSubgroup L g) ∧ g ∈ Gal E ∧
    HasFiniteLevel₅ χ₁ ∧ HasFiniteLevel₅ χ₂ ∧ χ₁ ≠ χ₂ ∧ (∀ x : Gal E, WeilDeligneTheory.ch ρ x = χ₁ x + χ₂ x) ∧ (∀ x : Gal E, (x : G) ∈ Gal L → χ₁ x = χ₂ x) ∧ s ∈ Gal k ∧
    (∀ x, x ∈ Gal E ↔ s * x * s⁻¹ ∈ Gal E) ∧ ∀ x y : Gal E, (y : G) = s * x * s⁻¹ → χ₁ y = χ₂ x
  c30 : ∃ (χ₁ χ₂ : Gal K30 →* ℂˣ), HasFiniteLevel₅ χ₁ ∧ HasFiniteLevel₅ χ₂ ∧ χ₁ ≠ χ₂ ∧ (∀ x : Gal K30, WeilDeligneTheory.ch ρ x = χ₁ x + χ₂ x) ∧
    (∀ x : Gal K30, (x : G) ∈ Gal L → χ₁ x = χ₂ x) ∧ ∀ s ∈ Gal K15, s ∉ Gal K30 → ∀ x y : Gal K30, (y : G) = s * x * s⁻¹ → χ₁ y = χ₂ x
attribute [instance] IcosahedralFields.numberFieldExtension IcosahedralFields.n5 IcosahedralFields.n15 IcosahedralFields.n30
def AllR (P : ∀ (k : Fld) [NumberField k], (Gal k →* Mat 2 ℂ) → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ), IsIrreducibleNonsoluble ρ → P k ρ
def FieldProperties : Prop := AllR fun k _ ρ => Nonempty (IcosahedralFields k ρ)
def Res : Prop := AllR fun k _ ρ => ∀ (k' : Fld) [NumberField k'] d s σ η (C : CycExt k k' d s σ η), d.Prime → IsIrreducibleNonsoluble (res C.le ρ) ∧
  ∀ I : IcosahedralFields k ρ, ¬ (Gal I.L ≤ Gal k') ∧ ∀ g ∈ Gal k, ∃ g' ∈ Gal k', g⁻¹ * g' ∈ Gal I.L
def UnramifiedCMTower : Prop := AllR fun F _ ρ => IsTotallyRealOrCM₂ F → ∃ (k : Fld) (_ : NumberField k) (n : ℕ), IsCMField k ∧ PrimeCyclicTowerLe n F k ∧
  ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal F, (g : G) ∈ Ine P → (g : G) ∈ Gal k → ∃ c : ℂ, ρ g = c • 1
def QuinticAuxiliaryCondition : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (A B : Isob k) (θ θ' : G → ℂ), GalOver k L → Chf k θ → Chf k θ' →
  Per k L θ → Per k L θ' → MatchesAlmostEverywhere₂ A θ → MatchesAlmostEverywhere₂ B θ' → (k.relfinrank L : ℂ) * ipI A B = ipG k L θ θ'
def D2 : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (g : GalOver k L) (η : Hecke k), UH η →
  WBC g.1 (heckeCharIsobaric η) (heckeCharIsobaric (Hecke.one L)) → ∃ χ : Gal k →* ℂˣ, HasFiniteLevel₅ χ ∧ IsArt χ η ∧ ∀ x : Gal k, (x : G) ∈ Gal L → χ x = 1
def LowRankUnitarySumFacts : Prop := ∀ (k : Fld) [NumberField k],
  (∀ a : CF k, a.rk = 1 → a.f.Unitary → ∃ η : Hecke k, UH η ∧ ({a} : Isob k) = heckeCharIsobaric η) ∧
  (∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ η : Hecke k, UH η ∧ ∀ᶠ v in cofinite, satI (heckeCharIsobaric η) v = {(satI A v).prod}) ∧
  (∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∀ᶠ v in cofinite, SphI A v ∧ (satI A v).card = rank A ∧ 0 ∉ satI A v ∧ satI (dualI A) v = (satI A v).map (·⁻¹)) ∧
  (∀ (η : Hecke k) (A : Isob k), UH η → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit (twI η A) ∧ ∀ᶠ v in cofinite, ∃ c, satI (heckeCharIsobaric η) v = {c} ∧
    satI (twI η A) v = (satI A v).map (c * ·)) ∧
  (∀ η : Hecke k, IsOfFinOrder η.χ → ∀ φ, IsTotallyComplex k → isobaricInfinitesimalCharacter (heckeCharIsobaric η) φ = {0}) ∧
  (∀ (K : Fld) [NumberField K] (h : k ≤ K) (ν : Hecke K), UH ν → ∃ η : Hecke k, UH η ∧ ∀ᶠ v in cofinite,
    satI (heckeCharIsobaric η) v = {∏ w ∈ ov h v, (satI (heckeCharIsobaric ν) w).prod}) ∧
  ∀ (K : Fld) [NumberField K] (h : k ≤ K) (η : Hecke k), UH η → UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) ∧ WBC h (heckeCharIsobaric η) (heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η))
def NormFromSatakeQuotients : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k) (C : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit C →
  (∀ᶠ v in cofinite, tens (satI A v) ((satI B v).map (·⁻¹)) = satI C v) → ipI A B = ipI C (heckeCharIsobaric (Hecke.one k))
def NBt : Prop := ∀ (k L : Fld) [NumberField k] [IsTotallyComplex k] [NumberField L], GalOver k L → Unr k L →
  ∀ (K : Fld) [NumberField K] (h : k ≤ K) (A B : Isob k) (A' B' : Isob K) (w : AutomorphicTensorProduct.Pl K),
  K ≤ L → Sys L A → Sys L B → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.Unit B' → WBC h A A' → WBC h B B' → LocalBaseChangeRelation h A B A' B' w
def QuinticAutomorphicInduction : Prop := ∀ (k L K : Fld) [NumberField k] [IsCMField k] [NumberField L] [NumberField K] (h : k ≤ K) (ψ : Hecke K),
  GalOver k L → Unr k L → K ≤ L → k.relfinrank K = 5 → UH ψ → IsOfFinOrder ψ.χ → (∀ w, SphI (heckeCharIsobaric ψ) w) →
  (∀ v, (CMBaseChange.inducedEulerFactor h (heckeCharIsobaric ψ) v).coeff 5 = -1) →
  ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h (heckeCharIsobaric ψ) A
section
variable {k : Fld} [NumberField k] {ρ : Gal k →* Mat 2 ℂ}
def fo (k L : Fld) (P : Ideal Zb) : ℕ := orderModFixingSubgroup L (Phi k P)
def IsPrimitiveRootOfFrobeniusOrder (I : IcosahedralFields k ρ) (a : AutomorphicTensorProduct.Pl k → ℂ) : Prop := ∀ P hP, IsPrimitiveRoot (a (PolarisedDeformation.pt k P hP).v) (fo k I.L P)
def IsAutomorphicRankTwo (ρ : Gal k →* Mat 2 ℂ) : Prop := ∃ π : CF k, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ)
def IsAdjointTypeGL3 (A : Cusp k (Fin 3)) (a : AutomorphicTensorProduct.Pl k → ℂ) : Prop := A.Unitary ∧ A.dual = A ∧ ∀ v, (A.loc v).Sph ∧ sat (A.loc v) = {a v, 1, (a v)⁻¹}
end
def AllG (P : ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ), IcosahedralFields k ρ → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsCMField k] (ρ : Gal k →* Mat 2 ℂ) (I : IcosahedralFields k ρ), IsIrreducibleNonsoluble ρ → Unr k I.L → P k ρ I
def FormsOfRankFourFive : Prop := AllG fun k _ _ I => ∃ P4 P5 : CF k, P4.rk = 4 ∧ P5.rk = 5 ∧
  Chf k (fun g => valueByOrder 4 0 1 (-1) (orderModFixingSubgroup I.L g)) ∧ MatchesAlmostEverywhere₂ {P4} (fun g => valueByOrder 4 0 1 (-1) (orderModFixingSubgroup I.L g)) ∧
  Chf k (fun g => valueByOrder 5 1 (-1) 0 (orderModFixingSubgroup I.L g)) ∧ MatchesAlmostEverywhere₂ {P5} fun g => valueByOrder 5 1 (-1) 0 (orderModFixingSubgroup I.L g)
def Rest : Prop := AllG fun k _ _ I => ∃ A B : CF k, A ≠ B ∧ A.rk + B.rk = 6 ∧ ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 ∧
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) ∧
  ∀ P hP, SphI {A, B} (PolarisedDeformation.pt k P hP).v ∧ SolubleTowers.MatchesSatakeAt {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) P hP
def BothRankThree : Prop := AllG fun k _ _ I => ∀ A B : CF k, A.rk + B.rk = 6 → ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 →
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) → A.rk = 3
def S4 : Prop := AllG fun k _ _ I => ∃ (A B : Cusp k (Fin 3)) (a b : AutomorphicTensorProduct.Pl k → ℂ), IsAdjointTypeGL3 A a ∧ IsAdjointTypeGL3 B b ∧ IsPrimitiveRootOfFrobeniusOrder I a ∧ IsPrimitiveRootOfFrobeniusOrder I b ∧
  ∀ P hP, fo k I.L P = 5 → a (PolarisedDeformation.pt k P hP).v + (a (PolarisedDeformation.pt k P hP).v)⁻¹ ≠ b (PolarisedDeformation.pt k P hP).v + (b (PolarisedDeformation.pt k P hP).v)⁻¹
def SymL : Prop := AllG fun k _ _ I => ∀ a, IsPrimitiveRootOfFrobeniusOrder I a → (∃ v, a v = 1) ∧ (∀ v, ‖a v‖ = 1) ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ f 1 ≠ 0 ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : AutomorphicTensorProduct.Pl k => (symmetricSquareEulerFactor (a v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s / (s - 1))
def AdjointSquareDecomposition : Prop := AllG fun k _ _ I => ∀ A a, IsAdjointTypeGL3 A a → IsPrimitiveRootOfFrobeniusOrder I a → ∃ π : CF k, π.rk = 2 ∧ π.f.Unitary ∧
  ∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}
def TwistedBaseChangeDoubleCharacter : Prop := AllG fun k _ ρ I => ∀ a (π : CF k), IsPrimitiveRootOfFrobeniusOrder I a → π.rk = 2 → π.f.Unitary →
  (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}) → ∃ (π₀ : CF k) (A' : Isob I.L), π₀.rk = 2 ∧ π₀.f.Unitary ∧
    (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π₀} v = {x, a v * x}) ∧ WBC I.gal.1 {π₀} A' ∧ MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch ρ)
def PinB : Prop := AllG fun k _ ρ I => ∀ a (π : CF k) (A' : Isob I.L), IsPrimitiveRootOfFrobeniusOrder I a → π.rk = 2 → π.f.Unitary →
  (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}) → WBC I.gal.1 {π} A' → MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch ρ) →
  MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) ∨ ∃ B : Finset ℕ, ∀ P hP, Off B P → fo k I.L P = 5 →
    a (PolarisedDeformation.pt k P hP).v + (a (PolarisedDeformation.pt k P hP).v)⁻¹ ≠ adT ρ (Phi k P)
def Good : Prop := AllG fun _ _ ρ _ => IsAutomorphicRankTwo ρ
def DescentStep₃ : Prop := AllR fun k _ ρ => ∀ (k' : Fld) [NumberField k'] d s σ η (C : CycExt k k' d s σ η), d.Prime → IsTotallyRealOrCM₂ k → IsTotallyRealOrCM₂ k' →
  IsAutomorphicRankTwo (res C.le ρ) → IsAutomorphicRankTwo ρ
def InfinitesimalCharacterZero₂ : Prop := ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ) (π : CF k), IsTotallyRealOrCM₂ k → HasFiniteLevel₅ ρ → MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) →
  ∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate 2 0
def All2 : Prop := AllR fun k _ ρ => IsTotallyRealOrCM₂ k → IsAutomorphicRankTwo ρ
structure BaseChangeInputs : Prop where
  I : In
  mtA : SolubleTowers.MtA
  mtB : SolubleTowers.MtB
  art : SolubleTowers.ArtinReciprocityForCharacters
  exU : SolubleTowers.ExU
  twF : SolubleTowers.TwF
  cmp : SolubleTowers.Cmp
  ac : SolubleTowers.CyclicInductionAndBaseChange
  acT : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx
  tpu : SolubleTowers.TPu
  baseChangeInput : CyclicBaseChange.E.BaseChangeGL2₂
  fld : CyclicBaseChange.E.PrescribedDecompositionFields
  auxiliaryHypothesis₇ : CyclicBaseChange.E.TowerTranslation
  f1 : CMBaseChange.F1
  pole : PoleOrderAtOneComparison
  cheb : CharactersWithLocalConditions.Chebotarev
  mbx : ArchimedeanWhittakerTheory.MbX
def FieldsReduction : Prop := BaseChangeInputs → Klein → FieldProperties
def TRes : Prop := BaseChangeInputs → Res
def UnramifiedCMTowerReduction : Prop := BaseChangeInputs → FieldProperties → UnramifiedCMTower
def QuinticInductionFirstStatement : Prop := BaseChangeInputs → QuinticAuxiliaryCondition
def DegreeTwoReduction : Prop := BaseChangeInputs → LowRankUnitarySumFacts → D2
def TSm : Prop := BaseChangeInputs → LowRankUnitarySumFacts ∧ NormFromSatakeQuotients
def QuinticInductionSecondStatement : Prop := BaseChangeInputs → NBt
def QuinticInductionReduction : Prop := BaseChangeInputs → LowRankUnitarySumFacts → NBt → Cv.CuspidalTypeSupercuspidal → Cv.ArchimedeanEquationGL5GL2 → Cv.ConverseTheoremGL5 → QuinticAutomorphicInduction
def FormsOfRankFourFiveReduction : Prop := BaseChangeInputs → LowRankUnitarySumFacts → QuinticAuxiliaryCondition → QuinticAutomorphicInduction → FormsOfRankFourFive
def TRest : Prop := BaseChangeInputs → LowRankUnitarySumFacts → QuinticAuxiliaryCondition → FormsOfRankFourFive → Rest
def RankThreeTheorem : Prop := BaseChangeInputs → LowRankUnitarySumFacts → NormFromSatakeQuotients → QuinticAuxiliaryCondition → D2 → FormsOfRankFourFive → BothRankThree
def QuinticStepReduction : Prop := BaseChangeInputs → LowRankUnitarySumFacts → D2 → Rest → BothRankThree → S4
def TSymL : Prop := BaseChangeInputs → LowRankUnitarySumFacts → FormsOfRankFourFive → SymL
def TPi2 : Prop := BaseChangeInputs → LowRankUnitarySumFacts → NormFromSatakeQuotients → SymL → SelfDualDescentGL3 → AdjointSquareDecomposition
def TwistedBaseChangeDoubleCharacterTheorem : Prop := BaseChangeInputs → LowRankUnitarySumFacts → NormFromSatakeQuotients → D2 → TwistedBaseChangeDoubleCharacter
def TPinB : Prop := BaseChangeInputs → LowRankUnitarySumFacts → D2 → PinB
def TGood : Prop := BaseChangeInputs → S4 → AdjointSquareDecomposition → TwistedBaseChangeDoubleCharacter → PinB → Good
def DescentStepReduction : Prop := BaseChangeInputs → LowRankUnitarySumFacts → FieldProperties → Res → DescentStep₃
def InfinitesimalCharacterZeroTheorem : Prop := BaseChangeInputs → LowRankUnitarySumFacts → InfinitesimalCharacterZero₂
def TAll2 : Prop := BaseChangeInputs → FieldProperties → Res → UnramifiedCMTower → Good → DescentStep₃ → All2
def TEnd : Prop := BaseChangeInputs → SolubleTowers.ContragredientTransport → SolubleTowers.ModelsInAlgClosure → SolubleTowers.NonNormal → InfinitesimalCharacterZero₂ → All2 → StrongArtinStatements.StrongArtinRankTwo
end IcosahedralArtin.A
