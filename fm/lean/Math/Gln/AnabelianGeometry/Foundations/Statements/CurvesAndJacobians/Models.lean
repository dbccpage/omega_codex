import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

structure CurveModelData (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (Fk : Type) [Field Fk] [Algebra k Fk] where
  C : Cv k Ω
  j : Fk →+* C.F
  e : B.HPlace k Fk → C.CurvePlace₂

namespace CurveModelData

variable {k Ω Fk : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Algebra k Fk]

def ok (M : CurveModelData k Ω Fk) : Prop := B.IsFunField k Fk ∧ M.C.IsCurveModelWithThetaCharacteristic ∧ ZarhinThetaJacobians.CarriesFunctionFieldToCurve M.C (k0 k k Ω) M.C.g M.j M.e

def md (M : CurveModelData k Ω Fk) (D : B.HDiv k Fk) : M.C.Dv := Finsupp.mapDomain M.e D

end CurveModelData

namespace T2

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def IsOrdinaryCharacter (𝒯 : T2 K k) (p l : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] (χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ) : Prop :=
  ∀ (a : ℕ) (M : CurveModelData k Ω (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))) (Δ : CoordinateDerivation₂ M.C) (D : B.HDiv k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))),
    ¬ l ∣ a → M.ok → IsKummerClass₂ l 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) (χ ^ a) (QuotientAddGroup.mk D) →
    Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F)

def IsAdmissibleNormalLevel (𝒯 : T2 K k) (p l : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] (N : Subgroup 𝒯.Pg) : Prop :=
  N.Normal ∧
  (∃ χ : Fin 4 → ((Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ), (∀ i (g : (Sab 𝒯.d 𝒯.ρ' ∅)), (g : 𝒯.Pg) ∈ N → χ i g = 1) ∧
    (∀ i, χ i ≠ 1) ∧ (∀ i j, orderOf (χ i) = orderOf (χ j) → i = j) ∧ ∀ i, 𝒯.IsOrdinaryCharacter p l Ω (χ i)) ∧
  ∃ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) ∧
    ∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g → 2 * g ^ 2 < orderOf χ

def HasLevelFieldEmbedding (𝒯 : T2 K k) (p l : ℕ) (N : Subgroup 𝒯.Pg) : Prop :=
  NHk k (fx k 𝒯.ρ' N) ∧ ∃ (e : ℕ) (ψ : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ N) (ε : ℤˣ),
    (∀ c : k, ψ (algebraMap k (fx k 𝒯.ρ' N) c) = algebraMap k (fx k 𝒯.ρ N) c ^ p ^ e) ∧
    ∀ (n : ℕ) (f : fx k 𝒯.ρ' N) (D : B.HDiv k (fx k 𝒯.ρ' N)) (D₁ : B.HDiv k (fx k 𝒯.ρ N)), f ≠ 0 →
      B.IsDivOf k (fx k 𝒯.ρ' N) f (l ^ n • D) → B.IsDivOf k (fx k 𝒯.ρ N) (ψ f) (l ^ n • D₁) →
      ∀ x : B.Pic k (fx k 𝒯.ρ N), 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D) x →
        (QuotientAddGroup.mk D₁ : B.Pic k (fx k 𝒯.ρ N)) = (ε : ℤ) • (p ^ e • x)

def twL (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] : T2 K k :=
  { 𝒯 with iT := ((algebraMap k 𝒯.T).comp (frobenius k p)).toAlgebra }

def twR (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] : T2 K k :=
  { 𝒯 with iT' := ((algebraMap k 𝒯.T').comp (frobenius k p)).toAlgebra }

end T2

def DpE : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ J' : Finset 𝒯.T', ∃ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N ∧ N ≤ Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T') ∧ 𝒯.IsAdmissibleNormalLevel p l Ω N

def Star : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → 𝒯.HasLevelFieldEmbedding p l N

def TwT : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ [CharP k p], (𝒯.twL p).IsValidTowerPair l ∧ (𝒯.twR p).IsValidTowerPair l ∧
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
    ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N →
      ((𝒯.twL p).IsAdmissibleNormalLevel p l Ω N ↔ 𝒯.IsAdmissibleNormalLevel p l Ω N) ∧ ((𝒯.twR p).IsAdmissibleNormalLevel p l Ω N ↔ 𝒯.IsAdmissibleNormalLevel p l Ω N) ∧
      ((𝒯.twL p).HasLevelFieldEmbedding p l N → 𝒯.HasLevelFieldEmbedding p l N) ∧ ((𝒯.twR p).HasLevelFieldEmbedding p l N → 𝒯.HasLevelFieldEmbedding p l N)

structure Fr {K k : Type} [Field K] [Field k] [Algebra K k] (𝒯 : T2 K k) (Ω : Type) [Field Ω]
    [Algebra k Ω] (l : ℕ) [Fact l.Prime] (N : Subgroup 𝒯.Pg) where
  M : CurveModelData k Ω (fx k 𝒯.ρ' N)
  T₀ : ThetaVarietyData k Ω
  Φ : M.C.Frm
  dd : M.C.Dv → Ω
  η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ
  i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)
  r : ℕ
  T : ThetaVarietyData k Ω
  ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T
  pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀
  ζ : ℕ → Ω
  ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀
  Ψ : Matrix (Fin (2 * M.C.g)) (Fin (2 * M.C.g)) ℤ_[l]
  c : Fin (r + 1) → ℤ_[l]
  n : ℕ
  Z : IntermediateField k 𝒯.T
  Zm : CurveModelData k Ω Z
  π' : Zm.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T

def Fr.IsValidLevelFrame {K k : Type} [Field K] [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω]
    [Algebra k Ω] (p : ℕ) {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) : Prop :=
  𝓕.M.ok ∧ 𝓕.M.C.IsJacobianData (k0 k k Ω) 𝓕.T₀ 𝓕.Φ 𝓕.dd 𝓕.η 𝓕.i ∧ 𝓕.T₀.IsThetaVariety p k 𝓕.M.C.g ∧
  𝓕.T.IsThetaVariety p k ((𝓕.r + 1) * 𝓕.M.C.g) ∧ T8 𝓕.T p ((𝓕.r + 1) * 𝓕.M.C.g) (k0 k k Ω) ∧
  TorsionZeroCountBound 𝓕.T p ((𝓕.r + 1) * 𝓕.M.C.g) (k0 k k Ω) ∧ Pw k 𝓕.T₀ 𝓕.T 𝓕.ι 𝓕.pr ∧ PwK k 𝓕.T₀ 𝓕.T 𝓕.ι 𝓕.pr ∧
  ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l 𝓕.ζ ∧ ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l 𝓕.T₀ 𝓕.ζ 𝓕.ι₀ 𝓕.Ψ ∧ 𝓕.c 0 = 1 ∧ 𝓕.n ≠ 0 ∧ Dns k 𝓕.T₀ 𝓕.T 𝓕.ι 𝓕.ι₀ 𝓕.c ∧
  𝓕.Z ≤ fx k 𝒯.ρ N ∧ 𝓕.Zm.ok ∧ Mor k 𝓕.Zm.C 𝓕.T 𝓕.π' ∧ I1 k 𝓕.Zm.C 𝓕.T 𝓕.π' ∧
  (∀ g ∈ 𝒯.d.ker, ∃ γ ∈ RationalAutomorphisms k 𝓕.M.C, ∃ γ' ∈ RationalAutomorphisms k 𝓕.Zm.C,
    (∀ x x₁ : fx k 𝒯.ρ' N, (x₁ : 𝒯.T') = 𝒯.ρ' g x → γ (𝓕.M.j x) = 𝓕.M.j x₁) ∧
    (∀ z : 𝓕.Z, ∃ z₁ : 𝓕.Z, (z₁ : 𝒯.T) = 𝒯.ρ g z ∧ γ' (𝓕.Zm.j z) = 𝓕.Zm.j z₁) ∧
    ∀ (t : Fin (𝓕.r + 1)) (V V' : 𝓕.Zm.C.CurvePlace₂) (X X₁ : 𝓕.T₀.M),
      𝓕.pr t (𝓕.π' V - 𝓕.π' V') = ZarhinThetaJacobians.cl 𝓕.T₀ X →
      (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka γ) (𝓕.i X : 𝓕.M.C.Dv) →
      𝓕.pr t (𝓕.π' (B.HPlace.push (ka γ') V) - 𝓕.π' (B.HPlace.push (ka γ') V')) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁) ∧
  ∀ (hle : 𝓕.Z ≤ fx k 𝒯.ρ N) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M) (D : B.HDiv k 𝓕.Z)
    (X : 𝓕.T₀.M) (D₀ : B.HDiv k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)),
    ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v → HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) → ZarhinThetaJacobians.cl 𝓕.T₀ X = 𝓕.ι₀ v →
    (𝓕.i X : 𝓕.M.C.Dv) = 𝓕.M.md D₀ → 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₀) x →
    pu (IntermediateField.inclusion hle) (QuotientAddGroup.mk D) = 𝓕.n • x

def FrE : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal → ∃ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p

def CurveModelFirstProperty : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → NHk k (fx k 𝒯.ρ' N)

def CurveModelSecondProperty : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → NonzeroMultipleCondition 𝓕.Zm.C 𝓕.T 𝓕.π'

def LevelFrameFirstProperty : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ Δ' : CoordinateDerivation₂ 𝓕.Zm.C, R4 k p Δ' 𝓕.T 𝓕.π'

def FmE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk) (F₀ : Subfield Fk), M.ok →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → ∃ (L : Subfield k) (F₁ : Subfield M.C.F), SL p L ∧ IsSeparableOverFinitelyGenerated L ∧ IsFormOver₂ M.C L F₁

def LpE : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [CharP k p], p.Prime → ∀ L L' : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L → SL p L' →
    ∃ i : ℕ, Lpw p i L ≤ L'

def FrU : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∃ 𝓕' : Fr (𝒯.twL p) Ω l N, 𝓕'.M = 𝓕.M ∧ 𝓕'.IsValidLevelFrame p ∧ ∃ j : 𝓕.Zm.C.F →ₐ[Ω] 𝓕'.Zm.C.F, IsFrobeniusTwistMap k p 1 𝓕.Zm.C 𝓕'.Zm.C j

def LevelFrameSecondProperty : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
    ∃ 𝓕' : Fr 𝒯 Ω l N, 𝓕'.M = 𝓕.M ∧ 𝓕'.IsValidLevelFrame p ∧
      ∃ j : 𝓕'.Zm.C.F →ₐ[Ω] 𝓕.Zm.C.F, IsFrobeniusTwistMap k p i 𝓕'.Zm.C 𝓕.Zm.C j

def EquivariantJacobianMapProperty : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ τ : Finset (Fin (2 * 𝓕.M.C.g) → ℤ_[l]), 0 ∉ τ →
      EigenfunctionDivisorCondition p l 𝓕.M.C 𝓕.Zm.C 𝓕.T₀ 𝓕.T 𝓕.i 𝓕.ι 𝓕.ι₀ 𝓕.c 𝓕.n 𝓕.π' τ

def MoU : Prop :=
  ∀ (p : ℕ) (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [IsGalois F E] [CharP k p], p.Prime → IsAlgClosed k → B.IsFunField k F →
    B.IsFunField k E → ∀ g : ℕ, B.IsGenus k F g → 2 ≤ g → IsNonIsotrivial k F → IsNonIsotrivial k E

end PadicSections.G.Mv
