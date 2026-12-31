import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.GaloisHypotheses
open NumberField IsDedekindDomain Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData

def PaddingLemma (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n N : ℕ) (b : ℝ), 0 ≤ b → n ≤ N → (2 * N + 1).Prime →
  ∃ L : ℕ, ∀ (v₀ : TotallyRealFieldFinitePlace K) (lam : TotallyRealFieldInfinitePlace K → Fin N → ℕ) (φ : W.Fam K), Dv v₀ 2 →
    (∀ v, Spread L (lam v)) → Datum n b φ → FamilyTwistsEntireWithFunctionalEq N lam v₀ φ →
    ∃ S : W.IsobaricSumRealShifts K, isobaricRank S = n ∧ ∀ v : TotallyRealFieldFinitePlace K, v ≠ v₀ → WeaklyMatchesAtPlace φ S v

def IsobaricSumUnitarityCriterion (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (S : W.IsobaricSumRealShifts K),
  (∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, ‖(sat (isobaricParameter S (.inl v))).prod‖ = 1) →
  (∀ᶠ S₀ : Finset (Pl K) in atTop, ∀ s : ℝ, 1 < s →
    Summable (term (fun v k => ((‖tr (isobaricParameter S) v k‖ ^ 2 : ℝ) : ℂ)) S₀ s)) → Unitary S

def IsobaricParameterComparison (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (b : ℝ) (φ : W.Fam K) (S : W.IsobaricSumRealShifts K),
  Datum n b φ → (∀ v : TotallyRealFieldFinitePlace K, sup (isobaricParameter S (.inl v)) = sup (φ (.inl v))) →
  (∀ μ : W.Cusp K, W.rank μ = 1 → HasMeromorphicFunctionalEq (tensorFamily₂ φ (W.par μ))) →
  ∀ v : TotallyRealFieldInfinitePlace K, realPlaceExponents (isobaricParameter S) v = realPlaceExponents φ v ∧
    (Unitary S → Small (φ (.inr v)) → isobaricParameter S (.inr v) = φ (.inr v))

def RamifiedQuadraticUnramifiedDescent (W : AutomorphicData) : Prop := ∀ {F F' : TotallyRealSubfield} (h : F ≤ F') (S : W.IsobaricSumRealShifts F) (w₁ : TotallyRealFieldFinitePlace F'),
  rk F F' = 2 → placeRamificationIdx h w₁ = 2 → Unr (isobaricParameter S (.inl (finitePlaceBelow h w₁))) →
  ∃ bc : W.Cusp F → W.Cusp F',
    (∀ p ∈ S, ∀ w, deg h w = 1 → W.par (bc p.1) w = RestrictFamily h (W.par p.1) w) ∧
    ∀ S' : W.IsobaricSumRealShifts F', (∀ᶠ w : TotallyRealFieldFinitePlace F' in cofinite, isobaricParameter S' (.inl w) = RestrictFamily h (isobaricParameter S) (.inl w)) →
      S' = S.map fun p => (bc p.1, p.2)

def C1 (W : AutomorphicData) : Prop := ∀ {F K : TotallyRealSubfield} (h : F ≤ K) (ρ : W.Cusp K),
  ∃ S : W.IsobaricSumRealShifts F, Unitary S ∧ isobaricParameter S = InduceFamily h (W.par ρ)

def Gap {W : AutomorphicData} {K : TotallyRealSubfield} (c : ℝ) (τ τ' : W.Cusp K) : Prop := ∀ v, ∀ a ∈ realPlaceExponents (W.par τ) v,
  ∀ p ∈ realPlaceExponents (W.par τ') v, ∀ p' ∈ realPlaceExponents (W.par τ') v, p ≠ p' → c * ‖a‖ < ‖p - p'‖

def TensorTransferPrimeRanks (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (m m' : ℕ) (τ τ' : W.Cusp K), m.Prime → Odd m →
  m'.Prime → Odd m' → InRegularSelfDualClass m τ → InRegularSelfDualClass m' τ' → Gap 2 τ τ' →
  ∃ ρ : W.Cusp K, W.par ρ = tensorFamily₂ (W.par τ) (W.par τ')

def UnitaryTensorTransferOddPrimeRank (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (m : ℕ) (π τ : W.Cusp K), m.Prime → Odd m → InRegularSelfDualClass m τ →
  ∃ S : W.IsobaricSumRealShifts K, Unitary S ∧ isobaricParameter S = tensorFamily₂ (W.par π) (W.par τ)

def WeakTensorProductTransfer (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π₁ π₂ : W.Cusp K), ∃ S : W.IsobaricSumRealShifts K,
  isobaricRank S = W.rank π₁ * W.rank π₂ ∧ (∀ v, WeaklyMatchesAtPlace (tensorFamily₂ (W.par π₁) (W.par π₂)) S v) ∧
  (TemperedAlmostEverywhere π₁ ∨ TemperedAlmostEverywhere π₂ → Unitary S) ∧
  ∀ v : TotallyRealFieldInfinitePlace K, realPlaceExponents (isobaricParameter S) v = realPlaceExponents (tensorFamily₂ (W.par π₁) (W.par π₂)) v ∧
    (Unitary S → Small (tensorFamily₂ (W.par π₁) (W.par π₂) (.inr v)) →
      isobaricParameter S (.inr v) = tensorFamily₂ (W.par π₁) (W.par π₂) (.inr v))

def UniformSatakeMaxModulus (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π : W.Cusp K), ∃ δ : ℝ, ∀ v : TotallyRealFieldFinitePlace K,
  Unr (W.par π (.inl v)) → DirichletSeriesPositivity.IsMaxMod (sat (W.par π (.inl v))) ((qv v : ℝ) ^ δ)

def TemperedAECriterion (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π : W.Cusp K),
  (W.rank π ≤ 5 ∨ (∃ v : TotallyRealFieldFinitePlace K, IsTemperedParameter₂ (sup (W.par π (.inl v)))) ∨
    (∃ v : TotallyRealFieldInfinitePlace K, ∀ a ∈ reP (W.par π) v, a.1.isLeft ∧ a.2 = 0) → TemperedAlmostEverywhere π) ∧
  (TemperedAlmostEverywhere π → ∀ v : TotallyRealFieldFinitePlace K, IsTemperedAt π (.inl v))

def ArchimedeanTemperedOfTemperedAE (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π : W.Cusp K), TemperedAlmostEverywhere π → ∀ v : TotallyRealFieldInfinitePlace K, IsTemperedAt π (.inr v)

def C2 (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π₁ π₂ : W.Cusp K), TemperedAlmostEverywhere π₁ ∨ TemperedAlmostEverywhere π₂ →
  ∃ S : W.IsobaricSumRealShifts K, Unitary S ∧ isobaricParameter S = tensorFamily₂ (W.par π₁) (W.par π₂)

def RamanujanRankLeFive₂ (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π : W.Cusp K), W.rank π ≤ 5 → ∀ v, IsTemperedAt π v

def RamanujanSelbergRankTwo (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π : W.Cusp K), W.rank π = 2 →
  (∀ v : TotallyRealFieldFinitePlace K, Unr (W.par π (.inl v)) → ‖tr (W.par π) v 1‖ ≤ 2) ∧
  ∀ (v : TotallyRealFieldInfinitePlace K) (ε ε' : Bool) (s₁ s₂ : ℂ), toRealWeilRep (reP (W.par π) v) = ({(ε, s₁), (ε', s₂)}, 0) →
    ∃ x : ℝ, 1 / 4 ≤ x ∧ 1 / 4 - ((s₁ - s₂) / 2) ^ 2 = x

end SymmetricPowerDeduction
