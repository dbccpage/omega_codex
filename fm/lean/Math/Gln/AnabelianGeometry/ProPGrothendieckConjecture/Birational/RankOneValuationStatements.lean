import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.CurveOverAlgebraicNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
def T3 : Prop := ForAllAutomorphismsWithValuation fun l _ _ g V => ∀ W, PreservesValuationSubring₂ V g → PreservesValuationSubring₂ W g → V.valuation l < 1 → W.valuation l < 1 → (∀ a ≠ 0, IsUnitAwayFromPrime l V a ∧ IsUnitAwayFromPrime l W a) →
  (∀ a, (V.valuation a < 1 → ∃ n : ℕ, V.valuation (a ^ n) ≤ V.valuation l) ∧ (W.valuation a < 1 → ∃ n : ℕ, W.valuation (a ^ n) ≤ W.valuation l)) → V = W ∨ ∀ a, IterateFixesPowerRoots l g a
def SubnormalCentralizerTrivial : Prop := ForAllPrimesAndFieldExtensions fun l _ F Ω _ _ _ => Ba l F → ∀ n (B : Subgroup (Ω ≃ₐ[F] Ω)) c, IsSubnormalUpToFiniteIndex n B → B ≠ ⊥ → (∀ g ∈ B, Commute c g) → c = 1
def ForAllPadicGaloisSubgroups (T : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k], ℕ → Subgroup (k ≃ₐ[ℚ_[p]] k) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k] [IsAlgClosure ℚ_[p] k] n B, IsSubnormalUpToFiniteIndex n B → B ≠ ⊥ → T p k n B
def FaithfulOnAlgebraicNumbersTower : Prop := ForAllPadicGaloisSubgroups fun p _ k _ _ n B => (∀ g : k ≃ₐ[ℚ_[p]] k, FixesAlgebraicNumbers g → g = 1) ∧ ∀ M : Subfield k, (∀ z, z ∈ M ↔ IsAlgebraic ℤ z ∧ ∀ g ∈ B, g z = z) → HyperbolicCurves.IsGaloisTowerOverSubPadic p n M ∧ ¬ IsAlgClosed M
def EquivariantMapExtendsLinearly : Prop := ForAllPadicGaloisSubgroups fun p _ k _ _ _ B => ∀ (k' : Type) [Field k'] [Algebra ℚ_[p] k'] [IsAlgClosure ℚ_[p] k'] (M : Subfield k) [IsAlgClosed M] (τ : M →+* k'),
  (∀ g ∈ B, ∃ h : k' ≃ₐ[ℚ_[p]] k', ∀ x : M, ∃ y : M, (y : k) = g x ∧ τ y = h (τ x)) → ∃ σ : k ≃ₐ[ℚ_[p]] k', ∀ x : M, σ x = τ x
def OpenCurveGroupBaseChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (X Y : Fd) C D (J : X.Ω →+* Y.Ω), p ≠ 2 → HyperbolicCurves.Cn' X.F C 2 → X.d = 1 → Y.d = 1 → Set.Finite C → Set.Finite D → Nonempty (Y.kb →+* PadicAlgCl p) → (∀ x, J x ∈ Y.kb ↔ x ∈ X.kb) → Y.F ⊔ Y.kb = adjoin Y.L (J '' X.F) ⊔ Y.kb →
  (∀ V, IsPlaceTrivialOnConstants Y.L V → (V.comap (algebraMap Y.F Y.Ω) ∈ D ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap X.F X.Ω) ∈ C)) →
  ∃ r : Ge Y.F →* Ge X.F, Function.Surjective r ∧ (∀ u x, u.1 (J x) = J ((r u).1 x)) ∧ (NuS X.F C Set.univ).comap r = NuS Y.F D Set.univ
def ForAllPadicTowerCurves (T : CurveDefinedOverAlgebraicNumbers → Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X : CurveDefinedOverAlgebraicNumbers), p ≠ 2 → IsGaloisOrFiniteTower ℚ_[p] n X.L → T X
def IsModelOverAlgebraicNumbers (X : CurveDefinedOverAlgebraicNumbers) (U : OpenSubgroup X.P) (Z : Bd) (i : Z.T →+* X.T) (r : U ≃ₜ* Z.P) : Prop := Z.HasOddPrimeBaseCondition ∧ (∀ g z, i (r g z) = g.1 (i z)) ∧ (∀ z, IsAlgebraic X.L (i z : X.Ω) → IsAlgebraic ℤ z) ∧
  Subfield.closure (Set.range i ∪ {z | IsAlgebraic X.L (z : X.Ω)}) = ⊤
def P0 : Prop := ∀ X : CurveDefinedOverAlgebraicNumbers, IsGalois X.F X.T ∧ ∀ z ∈ X.kb, z ∈ X.T
def ModelOverAlgebraicNumbersExists : Prop := ForAllPadicTowerCurves fun X => ∃ S : Finset X.T, ∀ U : OpenSubgroup X.P, (∀ g ∈ U, ∀ x ∈ S, g x = x) → ∃ Z i r, IsModelOverAlgebraicNumbers X U Z i r
def GluingOnCompositum : Prop := ∀ (T T' A A' : Type) [Field T] [CharZero T] [Field T'] [Field A] [Field A'] (k : Subfield T) (k' : Subfield T') [IsAlgClosed k] (i : A →+* T) (i' : A' →+* T') (θ : A ≃+* A') (σ : k ≃+* k'),
  (∀ z, IsAlgebraic ℤ z → z ∈ i.range) → (∀ z, IsAlgebraic ℤ z → z ∈ i'.range) → (∀ u v : A, ¬ AlgebraicIndependent ℤ ![u, v]) → (∀ z, i z ∈ k → IsAlgebraic ℤ z) → (∀ z, i' z ∈ k' → IsAlgebraic ℤ z) →
  Subfield.closure (Set.range i ∪ k) = ⊤ → Subfield.closure (Set.range i' ∪ k') = ⊤ → (∀ z (c : k), i z = c → i' (θ z) = σ c) → ∃ Θ : T ≃+* T', (∀ z, Θ (i z) = i' (θ z)) ∧ ∀ c : k, Θ c = σ c
def Z3 : Prop := ForAllPadicTowerCurves fun X => ∀ (c : X.T ≃+* X.T) (U : OpenSubgroup X.P), (∀ g ∈ U, ∀ z, c (g z) = g (c z)) → ∀ z, c z = z
def PadicTowerIsoGeometricElements : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : CurveDefinedOverAlgebraicNumbers) (α : X.P ≃ₜ* Y.P), IsGaloisOrFiniteTower ℚ_[p] n X.L → IsGaloisOrFiniteTower ℚ_[p] n Y.L → ¬ IsGaloisOrFiniteTower ℚ_[p] 0 Y.L → ∀ g : X.P, X.FixesConstants₃ g → Y.FixesConstants₃ (α g)
def OfL : Prop := (T3 → FaithfulOnAlgebraicNumbersTower → EquivariantMapExtendsLinearly) ∧ (P0 → PadicTowerIsoGeometricElements ∧ (FaithfulOnAlgebraicNumbersTower → OpenCurveGroupBaseChange → ModelOverAlgebraicNumbersExists) ∧ (SubnormalCentralizerTrivial → EquivariantMapExtendsLinearly → Z3) ∧ (W0 → GrothendieckOverSubPadicTowers → FaithfulOnAlgebraicNumbersTower → EquivariantMapExtendsLinearly → ModelOverAlgebraicNumbersExists → GluingOnCompositum → Z3 → PadicTowerIsoGeometricElements → IsomorphismsOverPadicTowers))
end ProPGrothendieck.Birational₂
