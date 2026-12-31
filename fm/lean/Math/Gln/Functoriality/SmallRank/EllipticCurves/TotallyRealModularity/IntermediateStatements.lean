import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Defs
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
noncomputable section
namespace TotallyRealModularity
abbrev Pl (F : Type) [Field F] [NumberField F] : Type := IsDedekindDomain.HeightOneSpectrum (𝓞 F)
def GoodModelsExist : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
  (∀ v, (Good W v ↔ ∃ b, GoodM W v b) ∧ ∀ b, GoodM W v b → b = a W v) ∧ ∀ᶠ v in cofinite, Good W v
def GTr : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] (σ : k ≃+* F) (v : Pl F) (u : Pl k),
  (∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) → q u = q v ∧
  ∀ (W : WeierstrassCurve F) b, GoodM W v b → GoodM (W.map (σ.symm : F →+* k)) u b
def sE {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (v : Pl F) : Multiset ℂ :=
  (X ^ 2 - C ((a W v : ℂ) / (√(q v) : ℝ)) * X + 1 : ℂ[X]).roots
def IsModularRepresentationForm {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) : Prop := ∃ π : Cusp F (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π ∧
  ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v
def CentralCharacterFromSatake : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  (∀ᶠ v in cofinite, (RamanujanSelberg.satR π v).prod = 1) → π.IsCC (Hecke.one K)
def WeightTwoIffInfinitesimalCharacter : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (π : Cusp K (Fin 2)), π.Unitary →
  (QuaternionJacquetLanglands.IsWeightTwo π ↔ ∀ τ, π.inf τ = {1 / 2, -1 / 2})
section
variable {K : Fld} [NumberField K] {n : ℕ}
def hs (q : ℕ) (s : Multiset ℂ) : ℂ[X] := (s.map fun α : ℂ => X - C (((√q : ℝ) : ℂ) * α)).prod
def sI (A : Isob K) (P : Ideal Zb) (hP : P.IsMaximal) : Multiset ℂ := satI A (pt K P hP).v
def AlmostAllDegreeOnePlaces (K : Fld) (p : ∀ P : Ideal Zb, P.IsMaximal → Prop) : Prop :=
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Dec P ≤ Gal K → p P hP
def SphericalWithParameterAt (F : Fld) [NumberField F] (s : Pl F → Multiset ℂ) (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) : Prop :=
  Sph π P ∧ AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = s (pl F P hP)
def WeightTwoMatchingOverCM (F : Fld) [NumberField F] (s : Pl F → Multiset ℂ) (π : Cusp K (Fin 2)) : Prop := π.Unitary ∧
  IsTemperedAlmostEverywhere₃ {cf π two_pos} ∧ (∀ w, π.parC w = {(1, 0), (-1, 0)}) ∧ AlmostAllDegreeOnePlaces K (SphericalWithParameterAt F s π)
end
def UnitaryHeckeCharacterExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (K M : Fld) [NumberField M] (ι : Ql l ≃+* ℂ) θ σ (T : Rep 2 (Ol l)),
  DihedralInducedData K M θ σ T → ∃ χ : Cusp M (Fin 1), χ.Unitary ∧ (∀ w, χ.parC w = {(1, 0)} ∨ χ.parC w = {(-1, 0)}) ∧
    ∀ P hP, Sph χ P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι M P (c1 θ) (hp2 χ P hP))
def Seed : Prop := ∀ (l : ℕ) [Fact l.Prime] (K M : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) θ σ (T : Rep 2 (Ol l)),
  DihedralInducedData K M θ σ T → ∃ π : Cusp K (Fin 2), W2 π ∧ ∀ P hP, Sph π P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι K P T (hp2 π P hP))
def SeedOf : Prop := TotallyRealAndCMFunctoriality.FunctorialityTheorems → CentralCharacterFromSatake → UnitaryHeckeCharacterExists → Seed
def Chain : Prop := ∃ C : ℕ, ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (K E₀ : Fld) [NumberField K] (U : Set (Ideal Zb))
  (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')) (ι : Ql l ≃+* ℂ), CompatibleSystemChainData C K E₀ U R S → ∃ π : Cusp K (Fin 2), Lev U π ∧
    ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
def ChainOf : Prop := Lift → Seed → Chain
section
variable (F : Fld) [NumberField F] (good : Pl F → Prop) (s : Pl F → Multiset ℂ)
def HasIrreducibleReduction {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop := IsRep (Gal F) R ∧ Irr (Gal F) (red R) ∧
  ∃ B : Finset ℕ, ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (s (pl F P hP)))
def PotentialModularitySplitPlaces : Prop := ∀ Z : Finset (Ideal Zb), (∀ P ∈ Z, ∃ hP, good (pl F P hP)) →
  ∃ (K E₀ : Fld) (_ : NumberField K) (π : Cusp K (Fin 2)) (B : Finset ℕ), F ≤ K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ QuaternionJacquetLanglands.IsWeightTwo π ∧
    (∀ P hP, Off B P → Dec P ≤ Gal (K ⊔ E₀) → SphericalWithParameterAt F s π P hP) ∧
    ∀ P ∈ Z, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal (K ⊔ E₀) ∧ ∀ hP, SphericalWithParameterAt F s π (g • P) hP
def PotentialModularityGaloisCM : Prop := ∃ Y : Fld, FiniteDimensional ℚ Y ∧ GalOver F Y ∧ ∀ (X : Fld) (Z : Finset (Ideal Zb)),
  FiniteDimensional ℚ X → GalOver F X → (∀ P ∈ Z, ∃ hP, good (pl F P hP)) →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (π : Cusp K (Fin 2)), GalOver F K ∧ LinearlyDisjointFromGalois F K X ∧ WeightTwoMatchingOverCM F s π ∧
    (∀ P ∈ Z, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal K ∧ ∀ hP, SphericalWithParameterAt F s π (g • P) hP) ∧
    ∀ (K' : Fld) [NumberField K'] [IsCMField K'], K ≤ K' → LinearlyDisjointFromGalois F K' Y → ∃ π' : Cusp K' (Fin 2), WeightTwoMatchingOverCM F s π'
def IsModularAtGoodPlaces : Prop := ∃ π : Cusp F (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π ∧ ∀ P hP, good (pl F P hP) → SphericalWithParameterAt F s π P hP
end
def ChebotarevDegreeOne₂ : Prop := ∀ (K N : Fld), K ≤ N → FiniteDimensional ℚ N → ∀ g ∈ Gal K, ∀ B : Finset ℕ,
  ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ Dec P ≤ Gal K ∧ Ine P ≤ Gal N ∧ ∃ φ, IsFrob K P φ ∧ φ⁻¹ * g ∈ Gal N
def TrEq : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → IsTemperedAlmostEverywhere₃ A → IsTemperedAlmostEverywhere₃ B →
  AlmostAllDegreeOnePlaces k (fun P hP => (sI A P hP).sum = (sI B P hP).sum) → A = B
def BaseChangeInductionTraces : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K),
  (WBC h A A' → (IsTemperedAlmostEverywhere₃ A → IsTemperedAlmostEverywhere₃ A') ∧ AlmostAllDegreeOnePlaces K fun P hP => sI A' P hP = sI A P hP) ∧
  (IsWeakAutomorphicInduction h A' A → (IsTemperedAlmostEverywhere₃ A' → IsTemperedAlmostEverywhere₃ A) ∧ AutomorphicTensorProduct.rank A = k.relfinrank K * AutomorphicTensorProduct.rank A' ∧ (GalOver k K → ∀ t : Ideal Zb → ℂ,
    (∀ g ∈ Gal k, ∀ P, t (g • P) = t P) → AlmostAllDegreeOnePlaces K (fun P hP => (sI A' P hP).sum = t P) →
    AlmostAllDegreeOnePlaces k fun P hP => (sI A P hP).sum = if Dec P ≤ Gal K then (k.relfinrank K : ℂ) * t P else 0))
def CuspCM : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (A : Isob K)
  (R : Rep 2 (Ol l)), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 → (∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) → IsRep (Gal K) R →
  Irr (Gal K) (red R) → AlmostAllDegreeOnePlaces K (fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hs (GaloisComparison.qq K P) (sI A P hP))) →
  ∃ π : Cusp K (Fin 2), A = {cf π two_pos}
def CuspCMOf : Prop := ChebotarevDegreeOne₂ → CuspCM
def BcX : Prop := ∀ (k K : Fld) [NumberField k] [IsTotallyReal k] [NumberField K] [IsCMField K] (h : k ≤ K)
  (π : Cusp k (Fin 2)), QuaternionJacquetLanglands.IsWeightTwo π → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ IsTemperedAlmostEverywhere₃ A ∧ WBC h {cf π two_pos} A ∧
    (∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) ∧ ∀ P hP, Sph π P → loc k P ≤ Gal K →
      AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ sI A P hP = AutomorphicTensorProduct.sat (π.loc (pt k P hP).v)
def ExactBaseChangeOfInputs : Prop := TotallyRealAndCMFunctoriality.FunctorialityTheorems → BcX
def AllD (p : ∀ (F : Fld) [NumberField F], (Pl F → Prop) → (Pl F → Multiset ℂ) → Prop) : Prop :=
  ∀ (F : Fld) [NumberField F] [IsTotallyReal F] good s, (∀ᶠ v in cofinite, good v) → p F good s
def PotentialModularityCMOfInputs : Prop := ChebotarevDegreeOne₂ → CyclicBaseChange.TotallyRealGaloisClosure → BcX → CuspCM → AllD fun F _ good s =>
  ∀ (l : ℕ) [Fact l.Prime] ι (R : Rep 2 (Ol l)), HasIrreducibleReduction F s ι R → PotentialModularitySplitPlaces F good s → PotentialModularityGaloisCM F good s
def Pair : Prop := ∀ (F K₁ K₂ K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K₁] [IsCMField K₁] [NumberField K₂]
  [IsCMField K₂] [NumberField K] [IsCMField K] (s : Pl F → Multiset ℂ) (g₁ : GalOver F K₁) (g₂ : GalOver F K₂)
  (π₁ : Cusp K₁ (Fin 2)) (π₂ : Cusp K₂ (Fin 2)) (π : Cusp K (Fin 2)) (A₁ A₂ : Isob F), K = K₁ ⊔ K₂ → LinearlyDisjointFromGalois F K₂ K₁ →
  WeightTwoMatchingOverCM F s π₁ → WeightTwoMatchingOverCM F s π₂ → WeightTwoMatchingOverCM F s π → AutomorphicTensorProduct.Unit A₁ → AutomorphicTensorProduct.Unit A₂ → IsWeakAutomorphicInduction g₁.1 {cf π₁ two_pos} A₁ →
  IsWeakAutomorphicInduction g₂.1 {cf π₂ two_pos} A₂ → ipI A₁ A₂ = 1
def PairOf : Prop := TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → TrEq → BaseChangeInductionTraces → Pair
def Mem : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsCMField K] (s : Pl F → Multiset ℂ)
  (g : GalOver F K) (π : Cusp K (Fin 2)) (A : Isob F) (c : CF F), WeightTwoMatchingOverCM F s π → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction g.1 {cf π two_pos} A →
  A.count c = 1 → WBC g.1 {c} {cf π two_pos}
def MemOf : Prop := TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → CyclicBaseChange.BcF → TrEq → BaseChangeInductionTraces → Mem
def ExactnessAtSplitPlacesAndInfinity : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsCMField K] (g : GalOver F K)
  (π : Cusp K (Fin 2)) (A : Isob F) (c : CF F), π.Unitary → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction g.1 {cf π two_pos} A → c ∈ A →
  WBC g.1 {c} {cf π two_pos} → (∀ w, π.parC w = {(1, 0), (-1, 0)}) → ∃ ρ : Cusp F (Fin 2), c = cf ρ two_pos ∧ QuaternionJacquetLanglands.IsWeightTwo ρ ∧
    ∀ P hP, (∀ x ∈ Gal F, loc F (x • P) ≤ Gal K ∧ Sph π (x • P)) →
      Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)
def ExaOfMultiplicityOne : Prop := TotallyRealAndCMFunctoriality.FunctorialityTheorems → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → CyclicBaseChange.BcF → ExactnessAtSplitPlacesAndInfinity
def EGc : Prop := AllD fun F _ good s => PotentialModularityGaloisCM F good s → IsModularAtGoodPlaces F good s
def EGcOfInductionAndExactness : Prop := TotallyRealFunctoriality.WeakInductionRealOrCM → Pair → Mem → ExactnessAtSplitPlacesAndInfinity → EGc
def ModularOfPotentiallyModular : Prop := AllD fun F _ good s =>
  ∀ (l : ℕ) [Fact l.Prime] ι (R : Rep 2 (Ol l)), HasIrreducibleReduction F s ι R → PotentialModularitySplitPlaces F good s → IsModularAtGoodPlaces F good s
def ModularityTotallyRealSubfields : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic], IsModularRepresentationForm W
def ModFOf : Prop := GoodModelsExist → Setup → Chain → ModularOfPotentiallyModular → ModularityTotallyRealSubfields
def ModularityTotallyRealFields : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic], IsModularRepresentationForm W
def ModTOf : Prop := RamanujanSelberg.Tr → RamanujanSelberg.Mod → GoodModelsExist → GTr → WeightTwoIffInfinitesimalCharacter → ModularityTotallyRealSubfields → ModularityTotallyRealFields
end TotallyRealModularity
