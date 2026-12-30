import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.LiftAlongSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianQuasiRetractionOntoProperSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
abbrev SquareMatrix₄ (n : ℕ) (A : Type) : Type := Matrix (Fin n) (Fin n) A
def zq (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l := (algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom
def up {l n : ℕ} [Fact l.Prime] (ρ : Rep n ℤ_[l]) : Rep n (Ql l) := fun g => Matrix.GeneralLinearGroup.map (zq l) (ρ g)
structure Sys where
  ρ : ∀ (l : ℕ) [Fact l.Prime], Rep 4 ℤ_[l]
  B : Finset ℕ
  Q : Ideal Zb → ℤ[X]
  E : Type
  [rg : Ring E]
  τ : ∀ (l : ℕ) [Fact l.Prime], E →+* SquareMatrix₄ 4 ℤ_[l]
  a : G → E → E
attribute [instance] Sys.rg
structure Sys.Ok (S : Sys) : Prop where
  hom : ∀ (l : ℕ) [Fact l.Prime], IsHom ⊤ (S.ρ l)
  cont : ∀ (l : ℕ) [Fact l.Prime] (n : ℕ), ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ Gal N, ∀ i j, (l : ℤ_[l]) ^ n ∣ ((S.ρ l g).val - 1) i j
  pol : ∀ P : Ideal Zb, P.IsMaximal → Off S.B P → (S.Q P).Monic ∧ (S.Q P).natDegree = 4 ∧ Pure (normOfPlaceUnder ⊥ P) (S.Q P) ∧
    (S.Q P).coeff 0 = (normOfPlaceUnder ⊥ P : ℤ) ^ 2
  frob : ∀ (l : ℕ) [Fact l.Prime] (P : Ideal Zb), P.IsMaximal → Off S.B P → (l : Zb) ∉ P → Unram ⊥ P (S.ρ l) ∧
    ∀ φ, IsFrob ⊥ P φ → (S.ρ l φ).val.charpoly = (S.Q P).map (Int.castRingHom _)
  ord : ∀ (l : ℕ) [Fact l.Prime] (P : Ideal Zb), P.IsMaximal → Off S.B P → (l : Zb) ∈ P →
    ∃ (r : ℕ) (π : Matrix (Fin r) (Fin 4) ℤ_[l]) (Φ : SquareMatrix₄ r ℤ_[l]), Function.Surjective π.mulVec ∧
      4 ≤ r + ((S.Q P).map (Int.castRingHom (ZMod l))).rootMultiplicity 0 ∧ aeval Φ (S.Q P) = 0 ∧ IsUnit Φ ∧
      (∀ s ∈ Ine P, π * (S.ρ l s).val = π) ∧ ∀ φ, IsFrob ⊥ P φ → π * (S.ρ l φ).val = Φ * π
  inj : ∀ (l : ℕ) [Fact l.Prime], Function.Injective (S.τ l)
  eqv : ∀ (l : ℕ) [Fact l.Prime] g x, S.τ l (S.a g x) * (S.ρ l g).val = (S.ρ l g).val * S.τ l x
  opn : ∀ x, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, S.a g x = x
  rat : ∀ x (P : Ideal Zb) φ (k : ℕ), P.IsMaximal → Off S.B P → IsFrob ⊥ P φ → ∃ t : ℤ, ∀ (l : ℕ) [Fact l.Prime],
    (l : Zb) ∉ P → (S.τ l x * (S.ρ l φ).val ^ (k + 1)).trace = t
structure Sys.SystemConsequences (S : Sys) : Prop extends S.Ok where
  chp : ∀ x, ∃ f : ℤ[X], ∀ (l : ℕ) [Fact l.Prime], (S.τ l x).charpoly = f.map (Int.castRingHom _)
  frk : ∀ (k : Fld) (P : Ideal Zb) φ, FiniteDimensional ℚ k → P.IsMaximal → Off S.B P → IsFrob k P φ →
    ∃ (f : ℕ) (φ₀ : G), 0 < f ∧ IsFrob ⊥ P φ₀ ∧ normOfPlaceUnder k P = normOfPlaceUnder ⊥ P ^ f ∧
      ∀ (l : ℕ) [Fact l.Prime], (l : Zb) ∉ P → S.ρ l φ = S.ρ l φ₀ ^ f
  cts : ∀ (l : ℕ) [Fact l.Prime], Continuous fun g => (S.ρ l g).val
  dual : ∀ (l : ℕ) [Fact l.Prime] g, (S.ρ l g).val.trace = ez l g * (S.ρ l g⁻¹).val.trace
  det : ∀ (l : ℕ) [Fact l.Prime] g, (S.ρ l g).val.det = (ez l g : ℤ_[l]) ^ 2
  sym : ∀ (l : ℕ) [Fact l.Prime] g, (up (S.ρ l) g).val.charpoly.roots.map (fun z => eps l g / z) =
    (up (S.ρ l) g).val.charpoly.roots
  cc : ∀ (l : ℕ) [Fact l.Prime] c, IsComplexConjugation₄ c → (S.ρ l c).val.trace = 0
def Sys.Ord (S : Sys) (l : ℕ) : Prop := l ∉ S.B ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ (l : ℤ) ∣ (S.Q P).coeff 2
def Sys.IsDistinguishedAt₂ (S : Sys) (l : ℕ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
  ¬ (l : ℤ) ∣ (S.Q P).eval 1 * (S.Q P).eval (-1)
def Bdd (B : Finset ℕ) (c l : ℕ) : Prop := ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1
variable {l n : ℕ} [Fact l.Prime]
structure IsContinuousFinitelyRamified (k : Fld) (r : Rep n (Ql l)) : Prop where
  hom : IsHom (Gal k) r
  cont : ContinuousOn (fun g => (r g).val) (Gal k)
  fin : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P r
def IsPureOfWeight₅ (w : ℕ) (k : Fld) (r : Rep n (Ql l)) : Prop := ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P →
  ∀ φ, IsFrob k P φ → ∀ z ∈ (r φ).val.charpoly.roots, ∀ ι : Ql l ≃+* ℂ, ‖ι z‖ = √(normOfPlaceUnder k P) ^ w
def InertiaEigenvaluesOneOrCyclotomic (k : Fld) (r : Rep n (Ql l)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal k,
  ∀ z ∈ (r g).val.charpoly.roots, z = 1 ∨ z = eps l g
def HasInertiaType (k : Fld) (χ : G → (Ql l)ˣ) (m : Ideal Zb → ℤ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
  ∀ g ∈ Ine P ⊓ Gal k, (χ g : Ql l) = eps l g ^ m P
def PAb (k : Fld) (r : Rep n (Ql l)) : Prop := ∃ (N : Fld) (χ : Fin n → G → (Ql l)ˣ), k ≤ N ∧ FiniteDimensional ℚ N ∧
  (∀ i, IsHom (Gal N) (χ i) ∧ ContinuousOn (fun g => (χ i g : Ql l)) (Gal N)) ∧
  ∀ g ∈ Gal N, (r g).val.charpoly = ∏ i, (X - C (χ i g : Ql l))
def Mod (w : ℕ) (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (r : Rep n (Ql l)) : Prop := ∃ S : RamanujanSelberg.RealIsobaricSum k, S.Unitary ∧
  S.rank = n ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → ∀ φ, IsFrob k P φ → ∃ a, S.HasIsobaricSatakeParameters (TotallyRealModularity.pl k P hP) a ∧
    a.map (fun z : ℂ => ((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w * z) = ((r φ).val.charpoly.map ι.toRingHom).roots
def IsInd {n' : ℕ} (k k' : Fld) (r' : Rep n' (Ql l)) (r : Rep n (Ql l)) : Prop := ∃ (d : ℕ) (σ : Fin d → G),
  (∀ i, σ i ∈ Gal k) ∧ (∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k') ∧ ∀ g ∈ Gal k,
    (r g).val.trace = ∑ i, if (σ i)⁻¹ * g * σ i ∈ Gal k' then (r' ((σ i)⁻¹ * g * σ i)).val.trace else 0
def IsCMSubfield₂ (k : Fld) : Prop := ∃ F, TR F ∧ IsQuadraticExtensionFld F k ∧ ∀ c, IsComplexConjugation₄ c → c ∉ Gal k
instance : NumberField (⊥ : Fld) := { to_finiteDimensional := inferInstance }
namespace T
def SystemFromGeometry : Prop := ∀ (A : AV ℚ 2), ∃ (S : Sys) (b : ∀ (l : ℕ) [Fact l.Prime],
    Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb))) (i : S.E →+* Module.End ℤ (A.Pt Qb)), S.Ok ∧
  Function.Injective i ∧ (∀ φ, A.IsAlg Qb φ ↔ φ ∈ i.range) ∧ (∀ g x, i (S.a g x) * A.act g = A.act g * i x) ∧
  ∀ (l : ℕ) [Fact l.Prime], (∀ g, (S.ρ l g).val = mat (b l) (A.act g)) ∧ ∀ x, S.τ l x = mat (b l) (i x)
def NilpotentGivesRealProjector : Prop := ∀ (A : AV ℚ 2) (c : G) φ, IsComplexConjugation₄ c → A.IsAlg Qb φ → φ * A.act c = A.act c * φ → (∀ m : ℤ, φ ≠ m) →
  ∃ ψ, A.IsAlg Qb ψ ∧ ψ * A.act c = A.act c * ψ ∧ ∀ m : ℤ, ¬ IsNilpotent (ψ - m)
def SystemConsequencesHold : Prop := ∀ S : Sys, S.Ok → S.SystemConsequences
def OrdinaryDistinguishedPrimes : Prop := ∀ (S : Sys) (N : Fld) (B : Finset ℕ), S.SystemConsequences → FiniteDimensional ℚ N → ∃ c : ℕ, ∀ b : ℕ, ∃ l : ℕ,
  l.Prime ∧ b < l ∧ SplC l N ∧ Bdd B c l ∧ S.Ord l ∧ S.IsDistinguishedAt₂ l
def ORD : Prop := ∀ (S : Sys) (l : ℕ) [Fact l.Prime], S.SystemConsequences → (IsContinuousFinitelyRamified ⊥ (up (S.ρ l)) ∧ IsPureOfWeight₅ 1 ⊥ (up (S.ρ l))) ∧ (S.Ord l →
  InertiaEigenvaluesOneOrCyclotomic ⊥ (up (S.ρ l)) ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P,
    (S.ρ l g).val.charpoly = (X - 1) ^ 2 * (X - C (ez l g : ℤ_[l])) ^ 2)
def CharacterTypesAndWeights : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (χ : G → (Ql l)ˣ) (m : Ideal Zb → ℤ) (w : ℕ), FiniteDimensional ℚ k →
  IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ) → HasInertiaType k χ m → IsPureOfWeight₅ w k (WeilDeligneTheory.r1 χ) → ∀ c, IsComplexConjugation₄ c → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    m P + m (c • P) = w
def UnramifiedAtLFiniteOrder : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (χ : G → (Ql l)ˣ), FiniteDimensional ℚ k →
  (IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ) → HasInertiaType k χ 0 → IsOpenKernelHom (Gal k) χ) ∧
  (∀ m m', HasInertiaType k χ m → HasInertiaType k χ m' → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m P = m' P) ∧
  (IsHom (Gal k) χ → ∀ m, HasInertiaType k χ m → ∀ g ∈ Gal k, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m (g • P) = m P) ∧
  (IsHom (Gal k) χ → InertiaEigenvaluesOneOrCyclotomic k (WeilDeligneTheory.r1 χ) → ∃ m, HasInertiaType k χ m ∧ ∀ P, m P = 0 ∨ m P = 1)
def CMTypeCharacterExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (m : Ideal Zb → ℤ), IsCMSubfield₂ k →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (m P = 0 ∨ m P = 1) ∧ (∀ g ∈ Gal k, m (g • P) = m P) ∧
    ∀ c, IsComplexConjugation₄ c → m P + m (c • P) = 1) →
  ∃ ψ : G → (Ql l)ˣ, IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 ψ) ∧ HasInertiaType k ψ m ∧ IsPureOfWeight₅ 1 k (WeilDeligneTheory.r1 ψ)
def M1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (χ : G → (Ql l)ˣ) m (w : ℕ),
  IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ) → HasInertiaType k χ m → IsPureOfWeight₅ w k (WeilDeligneTheory.r1 χ) → Mod w ι k (WeilDeligneTheory.r1 χ)
def ModularSumInduction : Prop := ∀ (l n n' : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (w : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ql l))
  (r' : Rep n' (Ql l)), (n = 0 → Mod w ι k r) ∧ (∀ (n'' : ℕ) (r'' : Rep n'' (Ql l)), Mod w ι k r' → Mod w ι k r'' →
    (∀ g ∈ Gal k, (r g).val.charpoly = (r' g).val.charpoly * (r'' g).val.charpoly) → Mod w ι k r) ∧
  ∀ (k' : Fld) [NumberField k'], TR k → k ≤ k' → TR k' ∨ IsCMSubfield₂ k' → IsContinuousFinitelyRamified k r → IsContinuousFinitelyRamified k' r' → IsInd k k' r' r →
    Mod w ι k' r' → Mod w ι k r
def TensorProductModularity : Prop := ∀ (l n n' n'' : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (w w' : ℕ) (k : Fld) [NumberField k]
  (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (r'' : Rep n'' (Ql l)), TR k ∨ IsCMSubfield₂ k → IsHom (Gal k) r → IsHom (Gal k) r' →
  IsHom (Gal k) r'' → IsPureOfWeight₅ w' k r'' → (∀ g ∈ Gal k, (r g).val.trace = (r' g).val.trace * (r'' g).val.trace) →
  Mod w ι k r' → Mod w' ι k r'' → Mod (w + w') ι k r
def SolubleArtinModularity : Prop := ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (r : Rep n (Ql l)),
  TR k ∨ IsCMSubfield₂ k → 0 < n → IsOpenKernelHom (Gal k) r → Irr (Gal k) r →
  Group.IsSolvable (Subgroup.closure (r '' (Gal k : Set G))) → Mod 0 ι k r
def RationalProjTraceSoluble : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (H : Subgroup (GL (Fin 2) K)), Finite H →
  (∀ h ∈ H, ∃ t : ℚ, h.val.trace ^ 2 = t * h.val.det) → Group.IsSolvable H
def CliffordInducedFromType : Prop := ∀ (l n : ℕ) [Fact l.Prime] (r : Rep n (Ql l)), 0 < n → IsContinuousFinitelyRamified ⊥ r → Irr (Gal ⊥) r → InertiaEigenvaluesOneOrCyclotomic ⊥ r → IsPureOfWeight₅ 1 ⊥ r →
  PAb ⊥ r → ∃ (k N : Fld) (n' : ℕ) (r' : Rep n' (Ql l)) (m : Ideal Zb → ℤ) (χ : Fin n' → G → (Ql l)ˣ), IsCMSubfield₂ k ∧
    2 * n' ≤ n ∧ (2 * n' = n → IsQuadraticExtensionFld ⊥ k) ∧ (¬ IsQuadraticExtensionFld ⊥ k → 4 * n' ≤ n) ∧ IsContinuousFinitelyRamified k r' ∧ Irr (Gal k) r' ∧ IsInd ⊥ k r' r ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (m P = 0 ∨ m P = 1) ∧ (∀ g ∈ Gal k, m (g • P) = m P) ∧
      ∀ c, IsComplexConjugation₄ c → m P + m (c • P) = 1) ∧
    k ≤ N ∧ FiniteDimensional ℚ N ∧ (∀ i, IsContinuousFinitelyRamified N (WeilDeligneTheory.r1 (χ i)) ∧ HasInertiaType N (χ i) m) ∧
    ∀ g ∈ Gal N, (r' g).val = Matrix.diagonal fun i => (χ i g : Ql l)
def RationalProjectiveTraces₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (r : Rep 4 (Ql l)) (r₀ r' : Rep 2 (Ql l)) (ψ : G → (Ql l)ˣ) m,
  IsQuadraticExtensionFld ⊥ k → IsCMSubfield₂ k → IsContinuousFinitelyRamified ⊥ r → IsOpenKernelHom (Gal k) r₀ → IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 ψ) → HasInertiaType k ψ m → IsPureOfWeight₅ 1 k (WeilDeligneTheory.r1 ψ) →
  (∀ g ∈ Gal k, (r' g).val = (ψ g : Ql l) • (r₀ g).val) → IsInd ⊥ k r' r →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob ⊥ P φ → ∃ f : ℤ[X],
    (r φ).val.charpoly = f.map (Int.castRingHom _)) →
  ∀ g ∈ Gal k, ∃ t : ℚ, (r₀ g).val.trace ^ 2 = t * (r₀ g).val.det
def JordanHolderCharpoly : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Fld) (r : Rep n (Ql l)), IsContinuousFinitelyRamified k r → 0 < n → Irr (Gal k) r ∨
  ∃ (n₁ n₂ : ℕ) (r₁ : Rep n₁ (Ql l)) (r₂ : Rep n₂ (Ql l)), 0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ = n ∧ IsContinuousFinitelyRamified k r₁ ∧ IsContinuousFinitelyRamified k r₂ ∧
    (∀ g ∈ Gal k, (r g).val.charpoly = (r₁ g).val.charpoly * (r₂ g).val.charpoly) ∧ (PAb k r → PAb k r₁ ∧ PAb k r₂)
def PotentiallyAbelianCriterion : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Fld) (r : Rep n (Ql l)), IsContinuousFinitelyRamified k r → FiniteDimensional ℚ k →
  ((∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N ⊓ Gal k, ∀ h ∈ Gal N ⊓ Gal k, r g * r h = r h * r g) → PAb k r) ∧
  (n = 2 → ∀ (k' K : Fld) (B : Finset ℕ), k ≤ k' → IsQuadraticExtensionFld k' K → (∀ P : Ideal Zb, P.IsMaximal → Off B P →
    ¬ loc k' P ≤ Gal K → ∀ φ, IsFrob k' P φ → (r φ).val.trace = 0) → PAb k r)
def PotentiallyAbelianCase : Prop := ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep n (Ql l)), IsContinuousFinitelyRamified ⊥ r → InertiaEigenvaluesOneOrCyclotomic ⊥ r → IsPureOfWeight₅ 1 ⊥ r →
  PAb ⊥ r → (n ≤ 3 ∨ n = 4 ∧ ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob ⊥ P φ →
    ∃ f : ℤ[X], (r φ).val.charpoly = f.map (Int.castRingHom _)) → Mod 1 ι ⊥ r
end T
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions
open GoodReductionJacobian.RelativeGroupLaw hiding mul_assoc nsmul_zero one_mul mul_one
noncomputable section
namespace AbelianSurfaceModularity
namespace EndomorphismImageProjector
theorem geo {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (ab : AbelianSchemePropertyBundle K f)
    (β : SchemeHomOver f f) (hβ : IsHomE L β) : ∃ (n : ℕ) (e : SchemeHomOver f f), 0 < n ∧ IsHomE L e ∧
    β.1 ≫ e.1 = β.1 ≫ L.schemeNsmul n ∧ ∀ y : Spec (CommRingCat.of K) ⟶ X, ∃ z, z ≫ β.1 = y ≫ e.1 := by
  have := ab.smooth
  have := ab.proper
  have := ab.isIntegral_of_field
  have h0 : β.1.toImage ≫ β.1.imageι ≫ f = f := by rw [Scheme.Hom.toImage_imageι_assoc, β.2]
  have : IsProper (β.1 ≫ f) := by rwa [β.2]
  have : IsProper β.1 := .of_comp _ f
  have : IsProper (β.1.toImage ≫ β.1.imageι) := by simpa
  have : IsProper β.1.toImage := .of_comp _ β.1.imageι
  have : ConnectedSpace β.1.image := β.1.toImage.surjective.connectedSpace β.1.toImage.continuous
  obtain ⟨LB, hj, -⟩ := exists_relativeGroupLaw_image_of_homomorphism_of_flat L L β hβ
  have := smooth_of_charZero K _ LB
  obtain ⟨n, π, hn, hπ, h⟩ :=
    exists_schemeHomOverComp_schemeHomOverComp_eq_nsmul_of_isProper_of_isCommutative_of_isAlgClosed K f L hc
      β.1.imageι LB hj
  set j : SchemeHomOver (β.1.imageι ≫ f) f := ⟨β.1.imageι, rfl⟩
  have h1 (x : SchemeHomOver f _) (m : ℕ) : NeronModelInfra.schemeHomOverComp (LB.nsmul f m x) j =
      L.nsmul f m (NeronModelInfra.schemeHomOverComp x j) := by
    induction m with
    | zero =>
      have := hj f (LB.one f) (LB.one f)
      rw [LB.one_mul] at this
      rw [L.nsmul_zero, LB.nsmul_zero, ← L.one_mul f (NeronModelInfra.schemeHomOverComp _ j),
        ← L.inv_mul_cancel f (NeronModelInfra.schemeHomOverComp (LB.one f) j), L.mul_assoc, ← this]
    | succ m ih => rw [nsmul_succ, nsmul_succ, hj, ih]
  refine ⟨n, NeronModelInfra.schemeHomOverComp π j, hn, fun t x y => ?_, ?_, fun y => ?_⟩
  · have a (x : SchemeHomOver t f) : NeronModelInfra.schemeHomOverComp x (NeronModelInfra.schemeHomOverComp π j) =
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp x π) j :=
      Subtype.ext (Category.assoc _ _ _).symm
    rw [a, a, a, hπ, hj]
  · have := congrArg Subtype.val (h1 ⟨_, h0⟩ n)
    rw [← h, coe_nsmul_eq_comp_schemeNsmul] at this
    simpa [j] using this
  · obtain ⟨z, hz⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed β.1.toImage (y ≫ π.1)
    exact ⟨z, by simpa [j] using hz =≫ β.1.imageι⟩
theorem nil {M : Type} [AddCommGroup M] (hd : ∀ n : ℕ, n ≠ 0 → ∀ y : M, ∃ x, n • x = y) {u t : Module.End ℤ M}
    {a : ℤ} (hu : IsNilpotent u) (h : u * t = a * t) (ha : a ≠ 0) : t = 0 := by
  obtain ⟨k, hk⟩ := hu
  have h1 (k : ℕ) : u ^ k * t = (a ^ k : ℤ) * t := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← Int.cast_comm, mul_assoc, h, ← mul_assoc]; simp [pow_succ]
  ext y
  obtain ⟨x, rfl⟩ := hd (a ^ k).natAbs (by simp [ha]) y
  have := congr($(h1 k) x)
  simp only [hk, zero_mul, LinearMap.zero_apply, Module.End.mul_apply, Module.End.intCast_apply] at this
  rw [map_nsmul, natAbs_nsmul_eq_zero.2 this.symm]; rfl
end EndomorphismImageProjector
open EndomorphismImageProjector
theorem prj (hB : T.AbelianBaseChangeBasics) : T.PoincareProjector := by
  rintro R _ g A K _ _ _ _ φ ⟨β, hβ, hφ⟩
  obtain ⟨hc, ab, -, -, -, -, -, hI, -⟩ := hB R g A K
  obtain ⟨n, e, hn, he, h1, h2⟩ := geo _ hc ab β hβ
  obtain ⟨ε, hε⟩ := hI e he
  have l (x : A.Pt K) : ∃ y : Spec (CommRingCat.of K) ⟶ baseChangeScheme (AV.sp R K) A.f, y ≫ A.fK K = 𝟙 _ ∧
      y ≫ pullback.fst _ _ = (AlgPoints.toPoint x).1 :=
    ⟨pullback.lift (AlgPoints.toPoint x).1 (𝟙 _) (by simpa using (AlgPoints.toPoint x).2),
      pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  refine ⟨ε, ⟨e, he, hε⟩, n, hn, LinearMap.ext fun x => AlgPoints.ext (Subtype.ext ?_), fun x => ?_⟩
  · obtain ⟨y, a, b⟩ := l x
    have c := hφ x y a b
    have d := hε (φ x) (y ≫ β.1) (by rw [Category.assoc, β.2, a]) (by rw [Category.assoc, c])
    rw [Category.assoc, reassoc_of% h1, (baseChange_schemeNsmul_comp_fst_and_eq_pullback_map _ _ _).1,
      reassoc_of% c] at d
    rw [Module.End.mul_apply, ← d, LinearMap.smul_apply, AlgPoints.toPoint_nsmul, coe_nsmul_eq_comp_schemeNsmul]
  · obtain ⟨y, a, b⟩ := l x
    obtain ⟨z, hz⟩ := h2 y
    have hz1 : z ≫ A.fK K = 𝟙 _ := by rw [← β.2, reassoc_of% hz, e.2, a]
    refine ⟨AlgPoints.ofPoint ⟨z ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, reassoc_of% hz1]⟩,
      AlgPoints.ext (Subtype.ext ?_)⟩
    rw [← hε x y a b, ← hφ _ z hz1 rfl, reassoc_of% hz]
theorem nilpotentGivesRealProjector_of_projector (hB : T.AbelianBaseChangeBasics) (hP : T.PoincareProjector) : T.NilpotentGivesRealProjector := by
  rintro A c φ ⟨ι, hι⟩ hφ hc hm
  by_contra H
  push Not at H
  obtain ⟨-, -, -, hd, -, ⟨E, hE⟩, -, -, hs, -⟩ := hB ℚ 2 A Qb
  replace hd := fun n h => (hd n h).1
  obtain ⟨m, hn⟩ := H φ hφ hc
  have h2 : c.symm = c := AlgEquiv.ext fun z => c.injective (ι.injective (by simp [hι]))
  have hC : A.act c * A.act c = 1 := by
    have : c * c = 1 := AlgEquiv.ext fun z => ι.injective (by simp [hι])
    exact LinearMap.ext fun x => (mul_smul c c x).symm.trans (by rw [this, one_smul]; rfl)
  have ht : (φ - m) * A.act c = A.act c * (φ - m) := by rw [sub_mul, mul_sub, hc, Int.cast_comm]
  have h0 : φ - m ≠ 0 := sub_ne_zero.2 (hm m)
  obtain ⟨e, he, n, n0, h3, h4⟩ := hP ℚ 2 A Qb _ ((hE _).1 (sub_mem ((hE _).2 hφ) (intCast_mem E m)))
  have h5 : A.IsAlg Qb (A.act c * e * A.act c) := by
    have := hs c e he
    rwa [h2] at this
  generalize φ - m = t at *
  generalize A.act c = C at *
  obtain ⟨j, hj⟩ := H (e + C * e * C) ((hE _).1 (add_mem ((hE _).2 he) ((hE _).2 h5))) (by
    rw [add_mul, mul_add, mul_assoc _ C C, hC, ← mul_assoc, ← mul_assoc, hC, mul_one, one_mul, add_comm])
  have h6 : (e + C * e * C) * t = (2 * n : ℤ) * t := by
    rw [add_mul, mul_assoc _ C, ← ht, mul_assoc C, ← mul_assoc e, h3, smul_mul_assoc, mul_smul_comm, ht,
      ← mul_assoc, hC]
    simp [two_mul, add_mul]
  have h7 (x) : ∃ y, (e + C * e * C) x = t y := by
    obtain ⟨y, hy⟩ := h4 x
    obtain ⟨z, hz⟩ := h4 (C x)
    exact ⟨y + C z, by simp [hy, hz, show t (C z) = C (t z) from congr($ht z)]⟩
  generalize e + C * e * C = ψ at *
  obtain rfl : j = 2 * n := by
    by_contra h
    exact h0 (nil hd hj (a := 2 * n - j) (by rw [sub_mul, h6, Int.cast_sub, sub_mul]) (by omega))
  have h8 : ψ * ψ = (2 * n : ℤ) * ψ := LinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := h7 x
    rw [Module.End.mul_apply, Module.End.mul_apply, hy]
    exact congr($h6 y)
  have h9 := sub_eq_zero.1 (nil hd hj (t := ψ - (2 * n : ℤ)) (a := -(2 * n)) (by
    rw [sub_mul, mul_sub, h8, Int.cast_comm _ ψ, sub_self, Int.cast_neg, zero_sub, neg_mul]) (by omega))
  have hs : Function.Surjective t := fun x => by
    obtain ⟨x, rfl⟩ := hd (2 * n) (by omega) x
    obtain ⟨y, hy⟩ := h7 x
    exact ⟨y, by rw [← hy, h9, Module.End.intCast_apply, ← natCast_zsmul]; simp⟩
  obtain ⟨k, hk⟩ := hn
  refine h0 (LinearMap.ext fun x => ?_)
  obtain ⟨y, hy⟩ := hs.iterate k (t x)
  rw [← hy, ← Module.End.pow_apply, hk]; rfl
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSurfaceGaloisSystem
variable {l : ℕ} [Fact l.Prime] {M M' : Type} [AddCommGroup M] [AddCommGroup M']

def tm (r : M →+ M') : TateModule l M →ₗ[ℤ_[l]] TateModule l M' where
  toFun x := ⟨fun n => r ((x : ℕ → M) n), fun n =>
    ⟨by rw [← map_zsmul, TateModule.torsion, map_zero], by rw [← map_zsmul, TateModule.compat]⟩⟩
  map_add' x y := Subtype.ext (funext fun n => map_add r _ _)
  map_smul' a x := Subtype.ext (funext fun n => map_zsmul r _ _)

lemma tm_comp_tateModule_rep {r : M →+ M'} {φ : Module.End ℤ M} {φ' : Module.End ℤ M'} (h : ∀ x, r (φ x) = φ' (r x)) :
    (tm r).comp (TateModule.rep l M (Module.End ℤ M) φ) =
      (TateModule.rep l M' (Module.End ℤ M') φ').comp (tm r) :=
  LinearMap.ext fun x => Subtype.ext (funext fun n => h _)

def mh {n : ℕ} (b : Module.Basis (Fin n) ℤ_[l] (TateModule l M)) : Module.End ℤ M →+* SquareMatrix₄ n ℤ_[l] where
  toFun := mat b
  map_one' := by simp only [mat, map_one, LinearMap.toMatrix_one]
  map_mul' φ ψ := by simp only [mat, map_mul, LinearMap.toMatrix_mul]
  map_zero' := by
    have : TateModule.rep l M (Module.End ℤ M) 0 = 0 := LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)
    simp only [mat, this, map_zero]
  map_add' φ ψ := by
    have : TateModule.rep l M (Module.End ℤ M) (φ + ψ) = TateModule.rep l M _ φ + TateModule.rep l M _ ψ :=
      LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)
    simp only [mat, this, map_add]

lemma tateMatrixHom_apply {n : ℕ} (b : Module.Basis (Fin n) ℤ_[l] (TateModule l M)) (φ) : mh b φ = mat b φ := rfl

lemma tateModuleMap_injective {r : M →+ M'} (hi : ∀ (n : ℕ) x, l ^ n • x = 0 → r x = 0 → x = 0) :
    Function.Injective (tm (l := l) r) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (funext fun n => ?_)
  refine hi n _ ?_ (congrFun (congrArg Subtype.val hx) n)
  have := TateModule.torsion x n
  rwa [natCast_zsmul] at this

lemma tm_surjective_of_torsion_bijective {r : M →+ M'} (hi : ∀ (n : ℕ) x, l ^ n • x = 0 → r x = 0 → x = 0)
    (hs : ∀ (n : ℕ) y, l ^ n • y = 0 → ∃ x, l ^ n • x = 0 ∧ r x = y) : Function.Surjective (tm (l := l) r) := by
  intro y
  choose f hf hr using fun n => hs n ((y : ℕ → M') n) (by
    have := TateModule.torsion y n
    rwa [natCast_zsmul] at this)
  refine ⟨⟨f, fun n => ⟨by rw [natCast_zsmul]; exact hf n, ?_⟩⟩, Subtype.ext (funext hr)⟩
  have h1 : ((l : ℕ) : ℤ) • (y : ℕ → M') (n + 1) = (y : ℕ → M') n := TateModule.compat y n
  rw [natCast_zsmul] at h1 ⊢
  refine sub_eq_zero.1 (hi n _ ?_ ?_)
  · rw [smul_sub, hf n, sub_zero, smul_smul, ← pow_succ, hf]
  · rw [map_sub, map_nsmul, hr, hr, h1, sub_self]

lemma nakayama_tm_surjective_of_torsion_surjective {r : M →+ M'} (hT : ∀ (n : ℕ) (m : M), ((l ^ n : ℕ) : ℤ) • m = 0 → ∃ x : TateModule l M, (x : ℕ → M) n = m)
    (hf : Module.Finite ℤ_[l] (TateModule l M'))
    (hs : ∀ y : M', l • y = 0 → ∃ x, l • x = 0 ∧ r x = y) : Function.Surjective (tm (l := l) r) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal ℤ_[l]) hf.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) fun y _ => ?_
  have h1 : l • (y : ℕ → M') 1 = 0 := by
    have := TateModule.torsion y 1
    rwa [pow_one, natCast_zsmul] at this
  obtain ⟨x, hx, hrx⟩ := hs _ h1
  obtain ⟨X, hX⟩ := hT 1 x (by rw [pow_one, natCast_zsmul]; exact hx)
  have hz : TateModule.proj l M' 1 (y - tm r X) = 0 := by
    show (y : ℕ → M') 1 - r ((X : ℕ → M) 1) = 0
    rw [hX, hrx, sub_self]
  have := (TateModule.proj_eq_zero_iff 1 _).1 hz
  rw [pow_one] at this
  rw [← sub_add_cancel y (tm r X), add_comm]
  exact Submodule.add_mem_sup ⟨X, rfl⟩ this

lemma mat_map {r : M →+ M'} (hb : Function.Bijective (tm (l := l) r)) {n : ℕ}
    (b : Module.Basis (Fin n) ℤ_[l] (TateModule l M)) {φ : Module.End ℤ M} {φ' : Module.End ℤ M'}
    (h : ∀ x, r (φ x) = φ' (r x)) : mat (b.map (LinearEquiv.ofBijective (tm r) hb)) φ' = mat b φ := by
  ext i j
  have := LinearMap.congr_fun (tm_comp_tateModule_rep (l := l) h) (b j)
  simp only [LinearMap.comp_apply] at this
  simp only [mat, LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, ← this]
  have e := (LinearEquiv.ofBijective (tm r) hb).symm_apply_apply (TateModule.rep l M (Module.End ℤ M) φ (b j))
  rw [LinearEquiv.ofBijective_apply] at e
  rw [e]

lemma pi_mul {r : M →+ M'} {n m : ℕ} (b : Module.Basis (Fin n) ℤ_[l] (TateModule l M))
    (b' : Module.Basis (Fin m) ℤ_[l] (TateModule l M')) {φ : Module.End ℤ M} {φ' : Module.End ℤ M'}
    (h : ∀ x, r (φ x) = φ' (r x)) :
    LinearMap.toMatrix b b' (tm r) * mat b φ = mat b' φ' * LinearMap.toMatrix b b' (tm r) := by
  simp only [mat]
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, tm_comp_tateModule_rep h]

lemma tateModule_matrix_surjective {r : M →+ M'} {n m : ℕ} (b : Module.Basis (Fin n) ℤ_[l] (TateModule l M))
    (b' : Module.Basis (Fin m) ℤ_[l] (TateModule l M')) (hs : Function.Surjective (tm (l := l) r)) :
    Function.Surjective (LinearMap.toMatrix b b' (tm r)).mulVec := by
  intro w
  obtain ⟨x, hx⟩ := hs (b'.equivFun.symm w)
  refine ⟨b.repr x, ?_⟩
  rw [LinearMap.toMatrix_mulVec_repr, hx, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

lemma dvd_fix {k : ℕ} (b : Module.Basis (Fin k) ℤ_[l] (TateModule l M)) (φ : Module.End ℤ M) (n : ℕ)
    (h : ∀ j, φ ((b j : ℕ → M) n) = (b j : ℕ → M) n) (i j : Fin k) : (l : ℤ_[l]) ^ n ∣ (mat b φ - 1) i j := by
  have hz : TateModule.proj l M n (TateModule.rep l M (Module.End ℤ M) φ (b j) - b j) = 0 := by
    show φ ((b j : ℕ → M) n) - (b j : ℕ → M) n = 0
    rw [h, sub_self]
  have e : (mat b φ - 1) i j = b.repr (TateModule.rep l M (Module.End ℤ M) φ (b j) - b j) i := by
    simp only [mat, Matrix.sub_apply, LinearMap.toMatrix_apply, map_sub, Finsupp.sub_apply, Module.Basis.repr_self,
      Matrix.one_apply, Finsupp.single_apply]
    simp only [eq_comm]
  rw [e, ← TateModule.pow_smul_shiftOfProjEqZero n _ hz, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

lemma kill {k : ℕ} (b : Module.Basis (Fin k) ℤ_[l] (TateModule l M)) {φ : Module.End ℤ M}
    (hT : ∀ (n : ℕ) (m : M), ((l ^ n : ℕ) : ℤ) • m = 0 → ∃ x : TateModule l M, (x : ℕ → M) n = m)
    (h : mat b φ = 0) (n : ℕ) (x : M) (hx : l ^ n • x = 0) : φ x = 0 := by
  have h0 : TateModule.rep l M (Module.End ℤ M) φ = 0 :=
    (LinearMap.toMatrix b b).injective (by rw [map_zero]; exact h)
  obtain ⟨X, rfl⟩ := hT n x (by rw [natCast_zsmul]; exact hx)
  exact congrFun (congrArg Subtype.val (LinearMap.congr_fun h0 X)) n

end AbelianSurfaceGaloisSystem
end AbelianSurfaceModularity
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.GaloisSystemConsequences
open AutomorphicRepresentationsGL.GaloisRepresentationBasics
section
variable {R : Type} [CommRing R]
def q4 (u v w t : R) : R[X] := X ^ 4 + C u * X ^ 3 + C v * X ^ 2 + C w * X + C t
lemma q4c (u v w t : R) : (q4 u v w t).coeff 3 = u ∧ (q4 u v w t).coeff 2 = v ∧ (q4 u v w t).coeff 1 = w ∧
    (q4 u v w t).coeff 0 = t := by
  simp [q4, coeff_X, coeff_one, coeff_X_pow]
lemma f4 {f : R[X]} (m : f.Monic) (d : f.natDegree = 4) :
    f = q4 (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  have c4 : f.coeff 4 = 1 := by rw [← d]; exact m
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, d]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c4, q4]
  simp
  ring
lemma p4 (a b c d : R) : (X - C a) * ((X - C b) * ((X - C c) * (X - C d))) =
    q4 (-(a + b + c + d)) (a * b + a * c + a * d + b * c + b * d + c * d)
      (-(a * b * c + a * b * d + a * c * d + b * c * d)) (a * b * c * d) := by
  simp only [q4, C_add, C_neg, C_mul]
  ring
end
variable {R E : Type} [CommRing R] [Field E] [IsAlgClosed E]
lemma pl (a b c d : E) : pol ({a, b, c, d} : Multiset E) = (X - C a) * ((X - C b) * ((X - C c) * (X - C d))) := by
  simp [pol]
lemma r4p {f : E[X]} (m : f.Monic) (n : f.natDegree = 4) : ∃ a b c d, f = pol ({a, b, c, d} : Multiset E) := by
  have h : f = pol f.roots := by
    have := (IsAlgClosed.splits f).eq_prod_roots
    rwa [m.leadingCoeff, C_1, one_mul] at this
  have c : f.roots.card = 4 := by
    have := congrArg natDegree h
    rw [pol, natDegree_multiset_prod_X_sub_C_eq_card, n] at this
    exact this.symm
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (c ▸ (by norm_num : 0 < 4))
  obtain ⟨M, e⟩ := Multiset.exists_cons_of_mem ha
  rw [e, Multiset.card_cons] at c
  obtain ⟨x, y, z, r⟩ := Multiset.card_eq_three.1 (by omega : M.card = 3)
  exact ⟨a, x, y, z, by rw [h, e, r]; rfl⟩
lemma tp {A : SquareMatrix₄ 4 E} {a b c d : E} (h : A.charpoly = pol ({a, b, c, d} : Multiset E)) (k : ℕ) :
    (A ^ k).trace = a ^ k + b ^ k + c ^ k + d ^ k := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_pow₂ h k, pol, roots_multiset_prod_X_sub_C]
  simp
  ring
lemma ro {i : R →+* E} (M : SquareMatrix₄ 4 R) : ∃ a b c d : E, (M.map i).charpoly = pol ({a, b, c, d} : Multiset E) ∧
    i (M.charpoly.coeff 3) = -(a + b + c + d) ∧ i (M.charpoly.coeff 2) = a * b + a * c + a * d + b * c + b * d + c * d ∧
    i (M.charpoly.coeff 1) = -(a * b * c + a * b * d + a * c * d + b * c * d) ∧ i (M.charpoly.coeff 0) = a * b * c * d ∧
    ∀ k, i (M ^ k).trace = a ^ k + b ^ k + c ^ k + d ^ k := by
  obtain ⟨a, b, c, d, h⟩ := r4p (M.map i).charpoly_monic (by simp [Matrix.charpoly_natDegree_eq_dim])
  have co : ∀ n, i (M.charpoly.coeff n) = (pol ({a, b, c, d} : Multiset E)).coeff n := fun n => by
    rw [← h, Matrix.charpoly_map, coeff_map]
  have q := q4c (-(a + b + c + d)) (a * b + a * c + a * d + b * c + b * d + c * d)
      (-(a * b * c + a * b * d + a * c * d + b * c * d)) (a * b * c * d)
  rw [← p4, ← pl] at q
  refine ⟨a, b, c, d, h, (co 3).trans q.1, (co 2).trans q.2.1, (co 1).trans q.2.2.1, (co 0).trans q.2.2.2, fun k => ?_⟩
  rw [← tp h k, ← i.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, ]
  simp [Matrix.trace, map_sum]
lemma nw {i : R →+* E} (hi : Function.Injective i) (M : SquareMatrix₄ 4 R) :
    24 * M.charpoly.coeff 3 = -24 * (M ^ 1).trace ∧
    24 * M.charpoly.coeff 2 = 12 * ((M ^ 1).trace ^ 2 - (M ^ 2).trace) ∧
    24 * M.charpoly.coeff 1 = -4 * ((M ^ 1).trace ^ 3 - 3 * (M ^ 1).trace * (M ^ 2).trace + 2 * (M ^ 3).trace) ∧
    24 * M.charpoly.coeff 0 = (M ^ 1).trace ^ 4 - 6 * (M ^ 1).trace ^ 2 * (M ^ 2).trace + 3 * (M ^ 2).trace ^ 2 +
      8 * (M ^ 1).trace * (M ^ 3).trace - 6 * (M ^ 4).trace := by
  obtain ⟨a, b, c, d, -, h3, h2, h1, h0, hp⟩ := ro (i := i) M
  refine ⟨hi ?_, hi ?_, hi ?_, hi ?_⟩ <;> simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, hp, h3, h2, h1, h0] <;> ring
lemma rv0 {e a b c d : E} (he : e ≠ 0) (h1 : a * b * c * d = e ^ 2)
    (h2 : a * b * c + a * b * d + a * c * d + b * c * d = e * (a + b + c + d)) :
    pol ((({a, b, c, d} : Multiset E).map (·⁻¹)).map (· * e)) = pol ({a, b, c, d} : Multiset E) := by
  have n : a * b * c * d ≠ 0 := h1 ▸ pow_ne_zero 2 he
  have na : a ≠ 0 := by rintro rfl; simp at n
  have nb : b ≠ 0 := by rintro rfl; simp at n
  have nc : c ≠ 0 := by rintro rfl; simp at n
  have nd : d ≠ 0 := by rintro rfl; simp at n
  obtain ⟨u, hu⟩ : ∃ u, e * u = 1 := ⟨e⁻¹, mul_inv_cancel₀ he⟩
  have A : a⁻¹ * e = b * c * d * u := mul_left_cancel₀ na (by rw [← mul_assoc, mul_inv_cancel₀ na]; linear_combination -e * hu - u * h1)
  have B : b⁻¹ * e = a * c * d * u := mul_left_cancel₀ nb (by rw [← mul_assoc, mul_inv_cancel₀ nb]; linear_combination -e * hu - u * h1)
  have C' : c⁻¹ * e = a * b * d * u := mul_left_cancel₀ nc (by rw [← mul_assoc, mul_inv_cancel₀ nc]; linear_combination -e * hu - u * h1)
  have D : d⁻¹ * e = a * b * c * u := mul_left_cancel₀ nd (by rw [← mul_assoc, mul_inv_cancel₀ nd]; linear_combination -e * hu - u * h1)
  have hv : a * b * c * d * u ^ 2 = 1 := by rw [h1]; linear_combination (e * u + 1) * hu
  have hw : (a * b * c * d) ^ 2 * u ^ 3 = e := by rw [h1]; linear_combination e * (e ^ 2 * u ^ 2 + e * u + 1) * hu
  have hz : (a * b * c * d) ^ 2 * u ^ 4 = 1 := by linear_combination (a * b * c * d * u ^ 2 + 1) * hv
  have l : ((({a, b, c, d} : Multiset E).map (·⁻¹)).map (· * e)) = {a⁻¹ * e, b⁻¹ * e, c⁻¹ * e, d⁻¹ * e} := by simp
  rw [l, pl, pl, p4, p4, A, B, C', D]
  congr 1
  · linear_combination -u * h2 - (a + b + c + d) * hu
  · linear_combination (a * b + a * c + a * d + b * c + b * d + c * d) * hv
  · linear_combination -(a + b + c + d) * hw + h2
  · linear_combination (a * b * c * d) * hz
lemma rv {i : R →+* E} (hi : Function.Injective i) {M B : SquareMatrix₄ 4 R} {e : R} (h : M * B = 1) (he : i e ≠ 0)
    (hd : M.det = e ^ 2) (hc : M.charpoly.coeff 1 = e * M.charpoly.coeff 3) : (e • B).charpoly = M.charpoly := by
  obtain ⟨a, b, c, d, hp, h3, -, h1, h0, -⟩ := ro (i := i) M
  apply Polynomial.map_injective i hi
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hp]
  have e1 : (M.map i) * (B.map i) = 1 := by
    rw [← Matrix.map_mul, h]; simp
  have e2 : (e • B).map i = i e • B.map i := by ext x y; simp
  have d0 : M.charpoly.coeff 0 = e ^ 2 := by
    have := Matrix.det_eq_sign_charpoly_coeff M
    rw [hd, Fintype.card_fin] at this
    linear_combination -this
  rw [e2, charpoly_smul₂ (charpoly_inv₂ hp e1) (i e)]
  refine rv0 he ?_ ?_
  · rw [← h0, d0]; simp
  · have := congrArg i hc
    rw [map_mul, h1, h3] at this
    linear_combination -this
lemma ps {q : ℕ} {Q : ℤ[X]} (q0 : 0 < q) (m : Q.Monic) (n : Q.natDegree = 4) (p : Pure q Q)
    (h0 : Q.coeff 0 = (q : ℤ) ^ 2) : Q.coeff 1 = q * Q.coeff 3 := by
  let i := Int.castRingHom ℂ
  obtain ⟨a, b, c, d, h⟩ := r4p (f := Q.map i) (m.map i) (by rw [m.natDegree_map, n])
  have co : ∀ k, ((Q.coeff k : ℤ) : ℂ) = (pol ({a, b, c, d} : Multiset ℂ)).coeff k := fun k => by
    rw [← h, coeff_map]; simp [i]
  have q' := q4c (-(a + b + c + d)) (a * b + a * c + a * d + b * c + b * d + c * d)
      (-(a * b * c + a * b * d + a * c * d + b * c * d)) (a * b * c * d)
  rw [← p4, ← pl] at q'
  have c3 := (co 3).trans q'.1
  have c1 := (co 1).trans q'.2.2.1
  have c0 := (co 0).trans q'.2.2.2
  rw [h0] at c0
  have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have cj : ∀ z : ℂ, z ∈ ({a, b, c, d} : Multiset ℂ) → z * (starRingEnd ℂ) z = q := fun z hz => by
    have : aeval z Q = 0 := by
      rw [aeval_def, eval₂_eq_eval_map (f := algebraMap ℤ ℂ)]
      have : Q.map (algebraMap ℤ ℂ) = pol ({a, b, c, d} : Multiset ℂ) := h
      rw [this, pol_eval]
      exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, hz, sub_self z⟩)
    rw [Complex.mul_conj', p z this]
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg q)
  have ha := cj a (by simp)
  have hb := cj b (by simp)
  have hc := cj c (by simp)
  have hd := cj d (by simp)
  have r : (starRingEnd ℂ) (-(a + b + c + d)) = (Q.coeff 3 : ℤ) := by rw [← c3]; simp
  simp only [map_neg, map_add] at r
  generalize (starRingEnd ℂ) a = a' at *
  generalize (starRingEnd ℂ) b = b' at *
  generalize (starRingEnd ℂ) c = c' at *
  generalize (starRingEnd ℂ) d = d' at *
  push_cast at c0
  have A : q * a' = b * c * d := mul_left_cancel₀ qc (by linear_combination a' * c0 + (b * c * d) * ha)
  have B : q * b' = a * c * d := mul_left_cancel₀ qc (by linear_combination b' * c0 + (a * c * d) * hb)
  have C' : q * c' = a * b * d := mul_left_cancel₀ qc (by linear_combination c' * c0 + (a * b * d) * hc)
  have D : q * d' = a * b * c := mul_left_cancel₀ qc (by linear_combination d' * c0 + (a * b * c) * hd)
  have : ((Q.coeff 1 : ℤ) : ℂ) = ((q * Q.coeff 3 : ℤ) : ℂ) := by
    push_cast
    rw [c1, ← r]
    linear_combination A + B + C' + D
  exact_mod_cast this
lemma eg {K : Type} [Field K] {r : ℕ} {A : SquareMatrix₄ 4 K} {π : Matrix (Fin r) (Fin 4) K} {σ : Matrix (Fin 4) (Fin r) K}
    (h1 : π * σ = 1) (h2 : π * A = π) : r ≤ A.charpoly.rootMultiplicity 1 := by
  let f : Module.End K (Fin 4 → K) := Matrix.toLin' Aᵀ
  have hc : f.charpoly = A.charpoly := by
    rw [← LinearMap.charpoly_toMatrix f (Pi.basisFun K _)]
    simp [f, Matrix.charpoly_transpose]
  let L : (Fin r → K) →ₗ[K] (Fin 4 → K) := Matrix.toLin' πᵀ
  have mem : ∀ x, L x ∈ f.eigenspace 1 := fun x => by
    rw [Module.End.mem_eigenspace_iff]
    simp [f, L, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h2]
  have inj : Function.Injective (L.codRestrict _ mem) := fun x y e => by
    have e' : L x = L y := congrArg Subtype.val e
    have := congrArg (σᵀ *ᵥ ·) e'
    simpa [L, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h1] using this
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fin_fun] at this
  rw [← hc]
  exact this.trans (LinearMap.finrank_eigenspace_le f 1)
end AbelianSurfaceModularity.GaloisSystemConsequences
end
end
section
open Polynomial
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
variable {R : Type} [CommRing R]
abbrev M4 (R : Type) : Type := Matrix (Fin 4) (Fin 4) R

lemma cf3 (M : M4 R) : M.charpoly.coeff 3 = -M.trace := by
  have := M.trace_eq_neg_charpoly_coeff
  simp only [Fintype.card_fin] at this
  rw [this]; simp
lemma cf0 (M : M4 R) : M.charpoly.coeff 0 = M.det := by
  simp [Matrix.det_eq_sign_charpoly_coeff, show ((-1 : R) ^ 4) = 1 by ring]
lemma cf1 (M N : M4 R) (h : M * N = 1) : M.charpoly.coeff 1 = -M.det * N.trace := by
  have e : M.charmatrix = (M.map C) * (-1 + (X : R[X]) • N.map C) := by
    have : (M.map C) * (N.map C) = (1 : M4 R[X]) := by
      rw [← Matrix.map_mul, h]; simp
    rw [mul_add, Matrix.mul_smul, this, Matrix.charmatrix]
    simp [sub_eq_add_neg, add_comm, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have e2 : (-1 + (X : R[X]) • N.map C) = -(1 + (X : R[X]) • (-N).map C) := by
    have : (-N).map C = -(N.map C) := by ext i j; simp
    rw [this, smul_neg, neg_add, neg_neg]
  have d : (M.map C).det = C M.det := by
    simpa using (RingHom.map_det C M).symm
  rw [Matrix.charpoly, e, Matrix.det_mul, e2, Matrix.det_neg, d]
  simp only [Fintype.card_fin, show ((-1 : R[X]) ^ 4) = 1 by ring, one_mul, coeff_C_mul,
    Matrix.coeff_det_one_add_X_smul_one, Matrix.trace_neg]
  ring
lemma ev1 [Nontrivial R] (M : M4 R) :
    (1 - M).det = 1 + M.charpoly.coeff 3 + M.charpoly.coeff 2 + M.charpoly.coeff 1 + M.charpoly.coeff 0 := by
  have h := M.eval_charpoly 1
  have m := M.charpoly_monic.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range] at h
  rw [M.charpoly_natDegree_eq_dim] at h m
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h m
  rw [m] at h
  simp at h
  rw [← h]; ring

lemma near [Nontrivial R] (A : M4 R) (π e : R) (hd : (1 + π • A).det = e ^ 2)
    (h1 : (1 + π • A).charpoly.coeff 1 = e * (1 + π • A).charpoly.coeff 3) :
    ∃ a D w : R, (1 + π • A).charpoly.coeff 3 = -4 - π * a ∧
      1 + (1 + π • A).charpoly.coeff 3 + (1 + π • A).charpoly.coeff 2 + e * (1 + π • A).charpoly.coeff 3 + e ^ 2 = π ^ 4 * D ∧
      e ^ 2 = 1 + π * a + π ^ 2 * w := by
  refine ⟨A.trace, A.det, (Matrix.det (1 + (X : R[X]) • A.map C)).divX.divX.eval π, ?_, ?_, ?_⟩
  rotate_left 2
  · rw [← hd, Matrix.det_one_add_smul, mul_comm A.trace, mul_comm _ (π ^ 2)]
  · rw [cf3, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]; simp; ring
  · have := ev1 (1 + π • A)
    rw [h1, cf0, hd, show (1 : M4 R) - (1 + π • A) = (-π) • A by simp, Matrix.det_smul] at this
    simp only [Fintype.card_fin, show (-π) ^ 4 = π ^ 4 by ring] at this
    rw [this]

instance instFactPrimeOfNatNat : Fact (13 : ℕ).Prime := ⟨by norm_num⟩

def Gd (M : M4 ℤ_[13]) (e : ℤ_[13]) : Prop := ∀ j : ℤ, -7 ≤ j → j ≤ 7 →
  (j ≠ 6 → M.charpoly.coeff 2 - j * e ≠ 0) ∧ 1 + M.charpoly.coeff 3 + M.charpoly.coeff 2 - j * e ≠ 0 ∧
    1 - M.charpoly.coeff 3 + M.charpoly.coeff 2 - j * e ≠ 0

lemma nz (t : ℤ) (h : ¬ (169 : ℤ) ∣ t) : (t : ZMod (13 ^ 2)) ≠ 0 := fun e =>
  h (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd t (13 ^ 2)).1 e)

lemma gd0 {c2 c3 e π a D w : ℤ_[13]} (eu : IsUnit e) (ek : PadicInt.toZModPow 2 e = 1) (k0 : PadicInt.toZModPow 2 π = 0)
    (hn : ¬ π ^ 2 ∣ e - 1) (e3 : c3 = -4 - π * a) (e2 : 1 + c3 + c2 + e * c3 + e ^ 2 = π ^ 4 * D)
    (ed : e ^ 2 = 1 + π * a + π ^ 2 * w) (j : ℤ) (j0 : -7 ≤ j) (j1 : j ≤ 7) :
    (j ≠ 6 → c2 - j * e ≠ 0) ∧ 1 + c3 + c2 - j * e ≠ 0 ∧ 1 - c3 + c2 - j * e ≠ 0 := by
  have k3 : PadicInt.toZModPow 2 c3 = -4 := by
    rw [e3, map_sub, map_neg, map_mul, k0, zero_mul, sub_zero, map_ofNat]
  have k2 : PadicInt.toZModPow 2 c2 = 6 := by
    have := congrArg (PadicInt.toZModPow 2) e2
    simp only [map_add, map_mul, map_pow, map_one, k3, ek, k0] at this
    have z : (0 : ZMod (13 ^ 2)) ^ 4 = 0 := by decide
    rw [z, zero_mul] at this
    linear_combination this
  have T : ∀ (x : ℤ_[13]) (t : ℤ), PadicInt.toZModPow 2 x = t → ¬ (169 : ℤ) ∣ t → x ≠ 0 := fun x t h n c =>
    nz t n (by rw [← h, c, map_zero])
  refine ⟨fun h6 => T _ (6 - j) (by simp only [map_sub, map_add, map_mul, map_one, map_intCast, k2, k3, ek]; push_cast; ring) (by omega), ?_,
    T _ (11 - j) (by simp only [map_sub, map_add, map_mul, map_one, map_intCast, k2, k3, ek]; push_cast; ring) (by omega)⟩
  by_cases h : j = 3
  · subst h
    intro c
    refine hn ((IsUnit.dvd_mul_left (eu.pow 2)).1 ⟨e * w - π ^ 2 * D, ?_⟩)
    push_cast at c
    linear_combination e * ed + c - e2 + e * e3
  · exact T _ (3 - j) (by simp only [map_sub, map_add, map_mul, map_one, map_intCast, k2, k3, ek]; push_cast; ring) (by omega)

theorem good (A : M4 ℤ_[13]) (s : ℕ) (e : ℤ_[13]) (hs : 2 ≤ s) (hd : (1 + ((13 : ℤ_[13]) ^ s) • A).det = e ^ 2)
    (h1 : (1 + ((13 : ℤ_[13]) ^ s) • A).charpoly.coeff 1 = e * (1 + ((13 : ℤ_[13]) ^ s) • A).charpoly.coeff 3)
    (eu : IsUnit e) (ek : PadicInt.toZModPow 2 e = 1) (hn : ¬ ((13 : ℤ_[13]) ^ s) ^ 2 ∣ e - 1) :
    Gd (1 + ((13 : ℤ_[13]) ^ s) • A) e := by
  obtain ⟨a, D, w, e3, e2, ed⟩ := near A _ e hd h1
  have k0 : PadicInt.toZModPow 2 ((13 : ℤ_[13]) ^ s) = 0 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [pow_add, map_mul, map_pow, map_ofNat, show (13 : ZMod (13 ^ 2)) ^ 2 = 0 by decide, zero_mul]
  exact fun j j0 j1 => gd0 eu ek k0 hn e3 e2 ed j j0 j1

def IsOneModThirteenPow (s : ℕ) (M : M4 ℤ_[13]) : Prop := ∃ A : M4 ℤ_[13], M = 1 + ((13 : ℤ_[13]) ^ s) • A

lemma IsOneModThirteenPow.pw {M : M4 ℤ_[13]} (h : IsOneModThirteenPow 1 M) (i : ℕ) : IsOneModThirteenPow 1 (M ^ i) := by
  obtain ⟨A, rfl⟩ := h
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + A + (13 : ℤ_[13]) • (B * A), ?_⟩
    rw [pow_succ, hB]; simp only [pow_one, mul_add, add_mul, smul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
    abel

lemma IsOneModThirteenPow.up {M : M4 ℤ_[13]} {s : ℕ} (h : IsOneModThirteenPow (s + 1) M) : IsOneModThirteenPow (s + 2) (M ^ 13) := by
  have h1 : IsOneModThirteenPow 1 M := by
    obtain ⟨A, rfl⟩ := h
    exact ⟨(13 : ℤ_[13]) ^ s • A, by rw [smul_smul, pow_one, pow_succ' _ s]⟩
  choose B hB using h1.pw
  obtain ⟨A, hA⟩ := h
  refine ⟨A * (1 + ∑ i ∈ Finset.range 13, B i), ?_⟩
  have g := mul_geom_sum M 13
  have e : ∑ i ∈ Finset.range 13, M ^ i = (13 : ℤ_[13]) • (1 + ∑ i ∈ Finset.range 13, B i) := by
    simp only [hB, Finset.sum_add_distrib, pow_one, ← Finset.smul_sum, smul_add]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℤ_[13]]
    norm_num
  have m : M - 1 = ((13 : ℤ_[13]) ^ (s + 1)) • A := sub_eq_of_eq_add' hA
  rw [e, m, smul_mul_smul_comm, ← pow_succ] at g
  exact eq_add_of_sub_eq' g.symm

lemma IsOneModThirteenPow.pows {M : M4 ℤ_[13]} (h : IsOneModThirteenPow 2 M) (n : ℕ) : IsOneModThirteenPow (n + 2) (M ^ 13 ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := IsOneModThirteenPow.up (s := n + 1) ih
    rwa [← pow_mul, ← pow_succ] at this
end AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
end
end
section
open Polynomial
noncomputable section
namespace AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
variable {l : ℕ} {Q : ℤ[X]}

lemma cb (hm : Q.Monic) (hd : Q.natDegree = 4) (hP : Pure l Q) (i : ℕ) :
    |(Q.coeff i : ℝ)| ≤ √l ^ (4 - i) * (Nat.choose 4 i : ℝ) := by
  have := coeff_le_of_roots_le (f := Int.castRingHom ℂ) (B := √l) i hm (IsAlgClosed.splits _) (fun z hz => by
    refine (hP z ?_).le
    have := (mem_roots'.1 hz).2
    rw [IsRoot.def, eval_map] at this
    rwa [aeval_def, show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _])
  rw [hd, coeff_map] at this
  simpa [Complex.norm_intCast] using this

lemma qe (hm : Q.Monic) (hd : Q.natDegree = 4) (z : ℂ) : aeval z Q = z ^ 4 + (Q.coeff 3 : ℂ) * z ^ 3 + (Q.coeff 2 : ℂ) * z ^ 2 +
    (Q.coeff 1 : ℂ) * z + (Q.coeff 0 : ℂ) := by
  have m := hm.coeff_natDegree
  rw [aeval_eq_sum_range, hd]
  rw [hd] at m
  simp [Finset.sum_range_succ, m]
  ring

lemma disc (lp : l.Prime) (hm : Q.Monic) (hd : Q.natDegree = 4) (hP : Pure l Q) (h0 : Q.coeff 0 = (l : ℤ) ^ 2)
    (h1 : Q.coeff 1 = l * Q.coeff 3) : 4 * (Q.coeff 2 - 2 * l) ≤ Q.coeff 3 ^ 2 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ Q (by rw [degree_eq_natDegree hm.ne_zero, hd]; norm_num)
  have n := hP z hz
  rw [qe hm hd, h0, h1] at hz
  have z0 : z ≠ 0 := fun c => by
    rw [c, norm_zero] at n
    exact (Real.sqrt_pos.2 (by exact_mod_cast lp.pos)).ne n
  have zz : z * (starRingEnd ℂ) z = l := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n, Real.sq_sqrt (by positivity)]; simp
  have y : z + (starRingEnd ℂ) z = ((2 * z.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  generalize 2 * z.re = t at y
  have e : ((t ^ 2 + (Q.coeff 3 : ℝ) * t + (Q.coeff 2 : ℝ) - 2 * l : ℝ) : ℂ) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 z0)
    push_cast
    rw [← y]
    push_cast at hz
    rw [← zz] at hz ⊢
    linear_combination hz
  have e' : t ^ 2 + (Q.coeff 3 : ℝ) * t + (Q.coeff 2 : ℝ) - 2 * l = 0 := by exact_mod_cast e
  have : (4 * ((Q.coeff 2 : ℝ) - 2 * l)) ≤ (Q.coeff 3 : ℝ) ^ 2 := by nlinarith [sq_nonneg (2 * t + Q.coeff 3)]
  exact_mod_cast this

lemma b3 (hm : Q.Monic) (hd : Q.natDegree = 4) (hP : Pure l Q) : Q.coeff 3 ^ 2 ≤ 16 * l := by
  have := cb hm hd hP 3
  simp only [show 4 - 3 = 1 by norm_num, pow_one, show Nat.choose 4 3 = 4 by decide] at this
  have s : √(l : ℝ) ^ 2 = l := Real.sq_sqrt (by positivity)
  have : (Q.coeff 3 : ℝ) ^ 2 ≤ 16 * l := by
    have h := sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2
    push_cast at h; nlinarith
  exact_mod_cast this

lemma b2 (hm : Q.Monic) (hd : Q.natDegree = 4) (hP : Pure l Q) : |Q.coeff 2| ≤ 6 * l := by
  have := cb hm hd hP 2
  simp only [show 4 - 2 = 2 by norm_num, show Nat.choose 4 2 = 6 by decide] at this
  rw [Real.sq_sqrt (by positivity)] at this
  have : (|Q.coeff 2| : ℝ) ≤ 6 * l := by push_cast at this ⊢; linarith
  exact_mod_cast this

lemma coeff_two_eq_small_mul_of_dvd (lp : l.Prime) (l16 : 16 < l) (hm : Q.Monic) (hd : Q.natDegree = 4) (hP : Pure l Q) (h0 : Q.coeff 0 = (l : ℤ) ^ 2)
    (h1 : Q.coeff 1 = l * Q.coeff 3) (dv : (l : ℤ) ∣ Q.coeff 2) : ∃ j : ℤ, -7 ≤ j ∧ j ≤ 7 ∧ j ≠ 6 ∧ Q.coeff 2 = j * l := by
  obtain ⟨j, hj⟩ := dv
  have L : (16 : ℤ) < l := by exact_mod_cast l16
  have B := abs_le.1 (b2 hm hd hP)
  rw [hj] at B
  have D := disc lp hm hd hP h0 h1
  have E := b3 hm hd hP
  refine ⟨j, by nlinarith, by nlinarith, fun c => ?_, by rw [hj]; ring⟩
  subst c
  have e : Q.coeff 3 ^ 2 = 16 * l := by rw [hj] at D; nlinarith
  obtain ⟨t, ht⟩ := (Nat.prime_iff_prime_int.1 lp).dvd_of_dvd_pow (n := 2) ⟨16, by rw [e]; ring⟩
  rw [ht] at e
  have t0 : t ≠ 0 := fun c => by simp [c] at e; omega
  have : (l : ℤ) * t ^ 2 = 16 := mul_left_cancel₀ (show (l : ℤ) ≠ 0 by omega) (by linear_combination e)
  nlinarith [sq_pos_of_ne_zero t0]

lemma disj (l16 : 16 < l) (hm : Q.Monic) (hd : Q.natDegree = 4) (hP : Pure l Q) (s y : ℤ) (hs : s = 1 ∨ s = -1)
    (hy : y = 1 + s * Q.coeff 3 + Q.coeff 2) (dv : (l : ℤ) ∣ y) : ∃ j : ℤ, -7 ≤ j ∧ j ≤ 7 ∧ y = j * l := by
  obtain ⟨j, hj⟩ := dv
  have L : (16 : ℤ) < l := by exact_mod_cast l16
  have B := abs_le.1 (b2 hm hd hP)
  have E := b3 hm hd hP
  have c3 : |Q.coeff 3| ≤ l := abs_le_of_sq_le_sq' (by nlinarith) (by omega) |> abs_le.2
  have C := abs_le.1 c3
  have y1 : y < 8 * l := by rcases hs with rfl | rfl <;> rw [hy] <;> linarith [C.1, C.2, B.1, B.2]
  have y2 : -(8 * l : ℤ) < y := by rcases hs with rfl | rfl <;> rw [hy] <;> linarith [C.1, C.2, B.1, B.2]
  rw [hj] at y1 y2
  exact ⟨j, by nlinarith, by nlinarith, by rw [hj]; ring⟩
end AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AbelianSurfaceModularity
namespace ModularSumsAndInduction
section
variable {F : Type} [Field F] [NumberField F] {m : ℕ}
def cat (T : Fin m → RamanujanSelberg.RealIsobaricSum F) : RamanujanSelberg.RealIsobaricSum F where
  r := ∑ i, (T i).r
  f j := (T (finSigmaFinEquiv.symm j).1).f (finSigmaFinEquiv.symm j).2
  x j := (T (finSigmaFinEquiv.symm j).1).x (finSigmaFinEquiv.symm j).2
theorem cat_rank (T : Fin m → RamanujanSelberg.RealIsobaricSum F) : (cat T).rank = ∑ i, (T i).rank := by
  have := Equiv.sum_comp (finSigmaFinEquiv (n := fun i => (T i).r)).symm (fun p => ((T p.1).f p.2).n)
  simp only [RamanujanSelberg.RealIsobaricSum.rank]
  exact this.trans (Fintype.sum_sigma _)
theorem cat_unitary (T : Fin m → RamanujanSelberg.RealIsobaricSum F) (h : ∀ i, (T i).Unitary) : (cat T).Unitary := fun j => h _ _
theorem cat_sat (T : Fin m → RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (a : Fin m → Multiset ℂ) (h : ∀ i, (T i).HasIsobaricSatakeParameters v (a i)) :
    (cat T).HasIsobaricSatakeParameters v (∑ i, a i) := by
  choose b hb ha using h
  refine ⟨fun j => b (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2, fun j => hb _ _, ?_⟩
  have := Equiv.sum_comp (finSigmaFinEquiv (n := fun i => (T i).r)).symm
    (fun p => (b p.1 p.2).map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-(T p.1).x p.2) : ℝ))
  refine Eq.trans ?_ this.symm
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => ha i
end
variable {l n n' n'' : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {w : ℕ} {k : Fld} [NumberField k]
theorem mod_zero (r : Rep n (Ql l)) (h : n = 0) : Mod w ι k r := by
  subst h
  refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, fun i => i.elim0, rfl, ∅, fun P hP _ φ _ => ⟨0, ⟨Fin.elim0, fun i => i.elim0, rfl⟩, ?_⟩⟩
  simp [Matrix.charpoly, Matrix.det_isEmpty]
theorem off_l {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P := fun p hp => h p (Finset.mem_union_left _ hp)
theorem off_r {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B' P := fun p hp => h p (Finset.mem_union_right _ hp)
theorem mod_sum (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (r'' : Rep n'' (Ql l)) (h' : Mod w ι k r') (h'' : Mod w ι k r'')
    (hc : ∀ g ∈ Gal k, (r g).val.charpoly = (r' g).val.charpoly * (r'' g).val.charpoly) : Mod w ι k r := by
  obtain ⟨S', u', k', B', H'⟩ := h'
  obtain ⟨S'', u'', k'', B'', H''⟩ := h''
  have hn : n = n' + n'' := by
    have := congrArg natDegree (hc 1 (one_mem _))
    rwa [(Matrix.charpoly_monic _).natDegree_mul (Matrix.charpoly_monic _), Matrix.charpoly_natDegree_eq_dim,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
  refine ⟨cat ![S', S''], cat_unitary _ ?_, ?_, B' ∪ B'', fun P hP ho φ hφ => ?_⟩
  · intro i; fin_cases i
    exacts [u', u'']
  · rw [cat_rank, Fin.sum_univ_two]; simp [k', k'', hn]
  · obtain ⟨a', s', e'⟩ := H' P hP (off_l ho) φ hφ
    obtain ⟨a'', s'', e''⟩ := H'' P hP (off_r ho) φ hφ
    refine ⟨∑ i, ![a', a''] i, cat_sat _ _ _ ?_, ?_⟩
    · intro i; fin_cases i
      exacts [s', s'']
    · rw [Fin.sum_univ_two, hc φ hφ.1, Polynomial.map_mul, roots_mul
        (mul_ne_zero ((Matrix.charpoly_monic _).map _).ne_zero ((Matrix.charpoly_monic _).map _).ne_zero), ← e', ← e'']
      simp
end ModularSumsAndInduction
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.PotentiallyAbelianModularity
variable {l : ℕ} [Fact l.Prime]

theorem r1_val (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val = Matrix.diagonal fun _ => (χ g : Ql l) := rfl

theorem r1_hom {H : Subgroup G} {χ : G → (Ql l)ˣ} : IsHom H (WeilDeligneTheory.r1 χ) ↔ IsHom H χ := by
  constructor
  · intro h a ha b hb
    apply Units.ext
    have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (h a ha b hb)
    simpa [r1_val] using this
  · intro h a ha b hb
    apply Units.ext
    simp [r1_val, h a ha b hb, Matrix.diagonal_mul_diagonal]

theorem r1_one {χ : G → (Ql l)ˣ} {g : G} : WeilDeligneTheory.r1 χ g = 1 ↔ χ g = 1 := by
  constructor
  · intro h
    apply Units.ext
    have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) h
    simpa [r1_val] using this
  · intro h
    apply Units.ext
    simp [r1_val, h]

theorem r1_cont {H : Set G} {χ : G → (Ql l)ˣ} :
    ContinuousOn (fun g => (WeilDeligneTheory.r1 χ g).val) H ↔ ContinuousOn (fun g => (χ g : Ql l)) H := by
  constructor
  · intro h
    have := (continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).comp_continuousOn h
    simpa [Function.comp_def, r1_val] using this
  · intro h
    have c : Continuous fun a : Ql l => (Matrix.diagonal fun _ : Fin 1 => a) :=
      (continuous_pi fun _ => continuous_id).matrix_diagonal
    exact c.comp_continuousOn h

theorem isContinuousFinitelyRamified_mono {n : ℕ} {k N : Fld} {r : Rep n (Ql l)} (hk : k ≤ N) (h : IsContinuousFinitelyRamified k r) : IsContinuousFinitelyRamified N r :=
  have a : Gal N ≤ Gal k := IntermediateField.fixingSubgroup_le hk
  ⟨fun x hx y hy => h.hom x (a hx) y (a hy), h.cont.mono a, by
    obtain ⟨B, hB⟩ := h.fin
    exact ⟨B, fun P hP hO g hg => hB P hP hO g ⟨hg.1, a hg.2⟩⟩⟩

theorem isContinuousFinitelyRamified_mul_inv {N : Fld} {χ ψ : G → (Ql l)ˣ} (h : IsContinuousFinitelyRamified N (WeilDeligneTheory.r1 χ)) (h' : IsContinuousFinitelyRamified N (WeilDeligneTheory.r1 ψ)) :
    IsContinuousFinitelyRamified N (WeilDeligneTheory.r1 fun g => χ g * (ψ g)⁻¹) := by
  have a := r1_hom.1 h.hom
  have b := r1_hom.1 h'.hom
  refine ⟨r1_hom.2 fun x hx y hy => ?_, r1_cont.2 ?_, ?_⟩
  · simp only [a x hx y hy, b x hx y hy, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · have c := r1_cont.1 h.cont
    have d := r1_cont.1 h'.cont
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    exact c.mul (d.inv₀ fun g _ => Units.ne_zero _)
  · obtain ⟨B, hB⟩ := h.fin
    obtain ⟨B', hB'⟩ := h'.fin
    refine ⟨B ∪ B', fun P hP hO g hg => r1_one.2 ?_⟩
    have e := r1_one.1 (hB P hP (fun p hp => hO p (Finset.mem_union_left _ hp)) g hg)
    have e' := r1_one.1 (hB' P hP (fun p hp => hO p (Finset.mem_union_right _ hp)) g hg)
    simp [e, e']

theorem tw_val {n : ℕ} (r : Rep n (Ql l)) (θ : G → (Ql l)ˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = (θ g : Ql l) • (r g).val := by
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]

theorem tw_hom {n : ℕ} {H : Subgroup G} {r : Rep n (Ql l)} {θ : G → (Ql l)ˣ} (hr : IsHom H r)
    (hθ : IsHom H θ) : IsHom H (TensorProductLifting.tw r θ) := by
  intro a ha b hb
  apply Units.ext
  simp only [Units.val_mul, tw_val, hr a ha b hb, hθ a ha b hb]
  rw [smul_mul_smul_comm]

theorem inv_hom {H : Subgroup G} {ψ : G → (Ql l)ˣ} (h : IsHom H ψ) : IsHom H fun g => (ψ g)⁻¹ := by
  intro a ha b hb
  simp only [h a ha b hb, mul_inv]

theorem tw_irr {n : ℕ} {H : Subgroup G} {r : Rep n (Ql l)} {θ : G → (Ql l)ˣ} (h : Irr H r) :
    Irr H (TensorProductLifting.tw r θ) := fun V hV => h V fun g hg v hv => by
  have := V.smul_mem (((θ g)⁻¹ : (Ql l)ˣ) : Ql l) (hV g hg v hv)
  rwa [tw_val, Matrix.smul_mulVec, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at this

theorem tw_fz {n : ℕ} {k N : Fld} {r : Rep n (Ql l)} {ψ : G → (Ql l)ˣ} {χ : Fin n → G → (Ql l)ˣ}
    (hN : FiniteDimensional ℚ N) (hr : IsHom (Gal k) r) (hψ : IsHom (Gal k) ψ)
    (hd : ∀ g ∈ Gal N, (r g).val = Matrix.diagonal fun i => (χ i g : Ql l))
    (hθ : ∀ i, IsOpenKernelHom (Gal N) fun g => χ i g * (ψ g)⁻¹) : IsOpenKernelHom (Gal k) (TensorProductLifting.tw r fun g => (ψ g)⁻¹) := by
  refine ⟨tw_hom hr (inv_hom hψ), ?_⟩
  choose M hM hM1 using fun i => (hθ i).2
  refine ⟨N ⊔ ⨆ i, M i, inferInstance, fun g hg => ?_⟩
  have gN : g ∈ Gal N := IntermediateField.fixingSubgroup_le le_sup_left hg.2
  have e : ∀ i, (χ i g : Ql l) = ψ g := fun i => by
    have gi : g ∈ Gal (M i) :=
      IntermediateField.fixingSubgroup_le (le_sup_right.trans' (le_iSup M i)) hg.2
    rw [mul_inv_eq_one.1 (hM1 i g ⟨gN, gi⟩)]
  apply Units.ext
  rw [tw_val, hd g gN]
  ext i j
  by_cases h : i = j <;> simp [e, h]

theorem fz_sol2 (hS : T.RationalProjTraceSoluble) {k : Fld} {r : Rep 2 (Ql l)} (hF : IsOpenKernelHom (Gal k) r)
    (hT : ∀ g ∈ Gal k, ∃ t : ℚ, (r g).val.trace ^ 2 = t * (r g).val.det) :
    Group.IsSolvable (Subgroup.closure (r '' (Gal k : Set G))) := by
  obtain ⟨hh, N, hN, h1⟩ := hF
  let f : Gal k →* GL (Fin 2) (Ql l) := MonoidHom.mk' (fun g => r g) fun a b => hh a a.2 b b.2
  have e : Subgroup.closure (r '' (Gal k : Set G)) = f.range := by
    rw [← Subgroup.closure_eq f.range]
    congr 1
    ext x
    simp [f]
  rw [e]
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal k))
    fun g hg => h1 g ⟨g.2, hg⟩
  have : Finite f.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  refine hS (Ql l) f.range this ?_
  rintro _ ⟨g, rfl⟩
  exact hT g g.2

theorem sol1 {k : Fld} (r : Rep 1 (Ql l)) :
    Group.IsSolvable (Subgroup.closure (r '' (Gal k : Set G))) :=
  Group.isSolvable_of_comm fun a b => by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]

theorem rt {P P₁ P₂ : (Ql l)[X]} (h : P = P₁ * P₂) (hP : P ≠ 0) {z : Ql l} (hz : z ∈ P₁.roots) :
    z ∈ P.roots := by
  have := isRoot_of_mem_roots hz
  rw [IsRoot.def] at this
  rw [mem_roots hP, IsRoot.def, h, eval_mul, this, zero_mul]

theorem or_l {n a b : ℕ} {k : Fld} {r : Rep n (Ql l)} {s : Rep a (Ql l)} {t : Rep b (Ql l)}
    (h : ∀ g ∈ Gal k, (r g).val.charpoly = (s g).val.charpoly * (t g).val.charpoly) (ho : InertiaEigenvaluesOneOrCyclotomic k r) :
    InertiaEigenvaluesOneOrCyclotomic k s := fun P hP hl g hg z hz =>
  ho P hP hl g hg z (rt (h g hg.2) (Matrix.charpoly_monic _).ne_zero hz)

theorem wt_l {n a b : ℕ} {k : Fld} {r : Rep n (Ql l)} {s : Rep a (Ql l)} {t : Rep b (Ql l)}
    (h : ∀ g ∈ Gal k, (r g).val.charpoly = (s g).val.charpoly * (t g).val.charpoly) (ho : IsPureOfWeight₅ 1 k r) :
    IsPureOfWeight₅ 1 k s := by
  obtain ⟨B, hB⟩ := ho
  exact ⟨B, fun P hP hO φ hφ z hz => hB P hP hO φ hφ z
    (rt (h φ (hφ.1)) (Matrix.charpoly_monic _).ne_zero hz)⟩
end AbelianSurfaceModularity.PotentiallyAbelianModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSurfaceGaloisSystem
variable {R : Type} [CommRing R] {g : ℕ} (A : AV R g)

lemma mp_comp {K : Type} [Field K] [Algebra R K] (a b : K →ₐ[R] K) : A.mp (b.comp a) = A.mp b * A.mp a :=
  LinearMap.ext fun x => DFunLike.congr_fun (GoodReductionJacobian.RelativeGroupLaw.AlgPoints.map_comp a b) x

lemma mp_id {K : Type} [Field K] [Algebra R K] : A.mp (AlgHom.id R K) = 1 :=
  LinearMap.ext fun x => DFunLike.congr_fun GoodReductionJacobian.RelativeGroupLaw.AlgPoints.map_id x

lemma act_eq [Algebra R Qb] [MapsIntoRat R] (s : G) (h) : A.act s = A.mp ⟨(s : Qb →+* Qb), h⟩ := rfl

lemma act_one [Algebra R Qb] [MapsIntoRat R] : A.act 1 = 1 := by
  rw [← mp_id A]; exact congrArg A.mp (AlgHom.ext fun _ => rfl)

lemma act_mul [Algebra R Qb] [MapsIntoRat R] (s t : G) : A.act (s * t) = A.act s * A.act t := by
  rw [AV.act, AV.act, AV.act, ← mp_comp]; exact congrArg A.mp (AlgHom.ext fun _ => rfl)

lemma act_inv [Algebra R Qb] [MapsIntoRat R] (s : G) : A.act s * A.act s⁻¹ = 1 := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_inv' [Algebra R Qb] [MapsIntoRat R] (s : G) : A.act s⁻¹ * A.act s = 1 := by
  rw [← act_mul, inv_mul_cancel, act_one]

lemma mp_unit {K : Type} [Field K] [IsAlgClosed K] [Algebra R K] {p q : ℕ} {σ : K →ₐ[R] K} (h : IsFr p q σ) :
    IsUnit (A.mp σ) := by
  obtain ⟨hp, -, ⟨n, hn, rfl⟩, hs⟩ := h
  have sj : Function.Surjective σ := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos hp.pos n)
    exact ⟨z, by rw [hs, hz]⟩
  let τ := AlgEquiv.ofBijective σ ⟨σ.toRingHom.injective, sj⟩
  have h1 : σ.comp τ.symm.toAlgHom = AlgHom.id R K := AlgHom.ext fun x => τ.apply_symm_apply x
  have h2 : τ.symm.toAlgHom.comp σ = AlgHom.id R K := AlgHom.ext fun x => τ.symm_apply_apply x
  exact ⟨⟨A.mp σ, A.mp τ.symm.toAlgHom, by rw [← mp_comp, h1, mp_id], by rw [← mp_comp, h2, mp_id]⟩, rfl⟩

lemma aeval_mat_eq_mat_aeval {l n : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] (b : Module.Basis (Fin n) ℤ_[l] (TateModule l M))
    (φ : Module.End ℤ M) (f : ℤ[X]) : aeval (mat b φ) f = mat b (aeval φ f) := by
  rw [← tateMatrixHom_apply, ← tateMatrixHom_apply, aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

lemma cnt_zmod {K : Type} [Field K] {M : Type} [AddCommGroup M] {p : ℕ} [Fact p.Prime] (hp : (p : K) = 0)
    {φ : Module.End ℤ M} {P : ℤ[X]} (h : Cnt K φ P) : Cnt (ZMod p) φ P := fun Q hQ h0 => h Q hQ (fun c => h0 (by
  have : CharP K p := (CharP.ringChar_of_prime_eq_zero (Fact.out) hp) ▸ ringChar.charP K
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((CharP.intCast_eq_zero_iff K p _).1 c)))

variable {R : Subalgebra ℤ ℚ}
def W (A₀ : AV R 2) (P : Ideal Zb) [P.IsMaximal] (f : ℤ[X]) : Prop :=
  ∃ (p : ℕ) (_ : IsAlgClosed (UnitarySimilitudeShimura.primeResidueField P)) (_ : Algebra R (UnitarySimilitudeShimura.primeResidueField P)) (σ : UnitarySimilitudeShimura.primeResidueField P →ₐ[R] UnitarySimilitudeShimura.primeResidueField P)
    (r : A₀.Pt Qb →+ A₀.Pt (UnitarySimilitudeShimura.primeResidueField P)), p.Prime ∧ (p : Zb) ∈ P ∧ IsFr p p σ ∧ Red A₀ P σ r ∧ IsRed A₀ P r ∧ f.Monic ∧
    f.natDegree = 4 ∧ Cnt (UnitarySimilitudeShimura.primeResidueField P) (A₀.mp σ) f ∧ aeval (A₀.mp σ) f = 0 ∧ Pure p f ∧ f.coeff 0 = (p : ℤ) ^ 2 ∧
    ∀ (l : ℕ) [Fact l.Prime] (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l (A₀.Pt (UnitarySimilitudeShimura.primeResidueField P)))), l ≠ p →
      (mat b (A₀.mp σ)).charpoly = f.map (Int.castRingHom _)

lemma exW (hF : T.AbelianFiniteFieldFacts) (hB : T.AbelianBaseChangeBasics) (A₀ : AV R 2) {B : Finset ℕ} (hR : ∀ (p : ℕ) (P : Ideal Zb)
  [P.IsMaximal], Off B P → p.Prime → (p : Zb) ∈ P → IsAlgClosed (UnitarySimilitudeShimura.primeResidueField P) ∧ ∃ (_ : Algebra R (UnitarySimilitudeShimura.primeResidueField P))
    (σ : UnitarySimilitudeShimura.primeResidueField P →ₐ[R] UnitarySimilitudeShimura.primeResidueField P) (r : A₀.Pt Qb →+ A₀.Pt (UnitarySimilitudeShimura.primeResidueField P)), IsFr p p σ ∧ Red A₀ P σ r ∧ IsRed A₀ P r)
    (P : Ideal Zb) [hP : P.IsMaximal] (hO : Off B P) : ∃ f, W A₀ P f := by
  obtain ⟨p, hp, hpP⟩ := EllipticTateModule.NonDihedralAuxiliaryChoice.exP hP
  obtain ⟨ic, ia, σ, r, h1, h2, h3⟩ := hR p P hO hp hpP
  obtain ⟨E, hE⟩ := (hB R 2 A₀ (UnitarySimilitudeShimura.primeResidueField P)).2.2.2.2.2.1
  obtain ⟨f, m, d, c, a, u, ch⟩ := hF R 2 A₀ (UnitarySimilitudeShimura.primeResidueField P) p p σ h1 1 ((hE 1).1 E.one_mem)
  obtain ⟨u1, u2⟩ := u rfl
  rw [one_mul] at c a
  refine ⟨f, p, ic, ia, σ, r, hp, hpP, h1, h2, h3, m, d, c, a, u1, u2, fun l _ b hl => ?_⟩
  have := ch l b hl
  rwa [one_mul] at this

end AbelianSurfaceGaloisSystem
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSurfaceGaloisSystem
variable {R : Subalgebra ℤ ℚ}

def rr {l : ℕ} [Fact l.Prime] (A : AV ℚ 2) (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb))) (g : G) :
    GL (Fin 4) ℤ_[l] :=
  ⟨mat b (A.act g), mat b (A.act g⁻¹), by rw [← tateMatrixHom_apply, ← tateMatrixHom_apply, ← map_mul, act_inv, map_one],
    by rw [← tateMatrixHom_apply, ← tateMatrixHom_apply, ← map_mul, act_inv', map_one]⟩

abbrev mkS (A : AV ℚ 2) (E : Subring (Module.End ℤ (A.Pt Qb)))
    (hc : ∀ (g : G) (x : Module.End ℤ (A.Pt Qb)), x ∈ E → A.act g * x * A.act g⁻¹ ∈ E)
    (b : ∀ (l : ℕ) [Fact l.Prime], Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb)))
    (B : Finset ℕ) (Q : Ideal Zb → ℤ[X]) : Sys where
  ρ l _ g := rr A (b l) g
  B := B
  Q := Q
  E := E
  τ l _ := (mh (b l)).comp E.subtype
  a g x := ⟨_, hc g x x.2⟩

variable {A : AV ℚ 2} {A₀ : AV R 2} (e : A.Pt Qb ≃+ A₀.Pt Qb)

def cj (x : Module.End ℤ (A.Pt Qb)) : Module.End ℤ (A₀.Pt Qb) :=
  ((e : A.Pt Qb →+ A₀.Pt Qb).comp (x.toAddMonoidHom.comp (e.symm : A₀.Pt Qb →+ A.Pt Qb))).toIntLinearMap

lemma conjEnd_apply (x : Module.End ℤ (A.Pt Qb)) (y) : e (x y) = cj e x (e y) := by simp [cj]

variable (he : ∀ s x, e (A.act s x) = A₀.act s (e x))
include he

omit he in
lemma gal_iSup_le {ι : Type} (N : ι → Fld) (i) : Gal (⨆ j, N j) ≤ Gal (N i) := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (le_iSup N i hx)

lemma exists_field_pow_dvd_tateMatrix_sub_one {l : ℕ} [Fact l.Prime] (hO : ∀ x : A₀.Pt Qb, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ s ∈ Gal N, A₀.act s x = x)
    (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb))) (n : ℕ) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ Gal N, ∀ i j, (l : ℤ_[l]) ^ n ∣ (mat b (A.act g) - 1) i j := by
  choose N hN hs using fun j => hO (e ((b j : ℕ → A.Pt Qb) n))
  refine ⟨⨆ j, N j, IntermediateField.finiteDimensional_iSup_of_finite, fun g hg i j => dvd_fix b _ n (fun j => ?_) i j⟩
  refine e.injective ?_
  rw [show (A.act g) ((b j : ℕ → A.Pt Qb) n) = _ from rfl, he]
  exact hs j g (gal_iSup_le N j hg)

lemma open_stabilizer_of_conj (x : Module.End ℤ (A.Pt Qb)) (h : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ s ∈ Gal N, A₀.act s * cj e x = cj e x * A₀.act s) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, A.act g * x * A.act g⁻¹ = x := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, fun g hg => ?_⟩
  have : A.act g * x = x * A.act g := LinearMap.ext fun y => e.injective (by
    have := LinearMap.congr_fun (h g hg) (e y)
    simp only [Module.End.mul_apply] at this ⊢
    rw [he, conjEnd_apply, this, ← he, ← conjEnd_apply])
  rw [this, mul_assoc, act_inv, mul_one]

variable {P : Ideal Zb} [hP : P.IsMaximal] [Algebra R (UnitarySimilitudeShimura.primeResidueField P)] {σ : UnitarySimilitudeShimura.primeResidueField P →ₐ[R] UnitarySimilitudeShimura.primeResidueField P}
  {r : A₀.Pt Qb →+ A₀.Pt (UnitarySimilitudeShimura.primeResidueField P)}

omit he in
lemma bij (h : Red A₀ P σ r) {l : ℕ} [hl' : Fact l.Prime] (hl : (l : Zb) ∉ P) :
    Function.Bijective (tm (l := l) (r.comp (e : A.Pt Qb →+ A₀.Pt Qb))) := by
  have hn : ∀ n : ℕ, ((l ^ n : ℕ) : Zb) ∉ P := fun n c => hl (hP.isPrime.mem_of_pow_mem n (by exact_mod_cast c))
  have hi : ∀ (n : ℕ) x, l ^ n • x = 0 → (r.comp (e : A.Pt Qb →+ A₀.Pt Qb)) x = 0 → x = 0 := fun n x hx h0 =>
    (map_eq_zero_iff e e.injective).1 (h.inj (l ^ n) (hn n) (e x) (by rw [← map_nsmul, hx, map_zero]) h0)
  refine ⟨tateModuleMap_injective hi, tm_surjective_of_torsion_bijective hi fun n y hy => ?_⟩
  obtain ⟨x, hx, rx⟩ := h.sur (l ^ n) (pow_ne_zero _ hl'.out.ne_zero) y hy
  exact ⟨e.symm x, e.injective (by rw [map_nsmul, AddEquiv.apply_symm_apply, hx, map_zero]),
    by simpa using rx⟩

lemma rf (h : Red A₀ P σ r) {φ : G} (hφ : IsFrob ⊥ P φ) (x) :
    (r.comp (e : A.Pt Qb →+ A₀.Pt Qb)) (A.act φ x) = A₀.mp σ ((r.comp (e : A.Pt Qb →+ A₀.Pt Qb)) x) := by
  show r (e _) = A₀.mp σ (r (e x))
  rw [he, h.frob φ hφ]

lemma ri (h : Red A₀ P σ r) {s : G} (hs : s ∈ Ine P) (x) :
    (r.comp (e : A.Pt Qb →+ A₀.Pt Qb)) (A.act s x) = (1 : Module.End ℤ _) ((r.comp (e : A.Pt Qb →+ A₀.Pt Qb)) x) := by
  show r (e _) = r (e x)
  rw [he, h.ine s hs]

end AbelianSurfaceGaloisSystem
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSurfaceGaloisSystem
variable {R : Subalgebra ℤ ℚ} {A : AV ℚ 2} {A₀ : AV R 2} (e : A.Pt Qb ≃+ A₀.Pt Qb)
  (he : ∀ s x, e (A.act s x) = A₀.act s (e x)) {P : Ideal Zb} [hP : P.IsMaximal] {f : ℤ[X]}
include he

omit he in
lemma frobeniusPolynomial_monic_natDegree_pure (h : W A₀ P f) : f.Monic ∧ f.natDegree = 4 ∧ Pure (EllipticTateModule.normOfPlaceUnder ⊥ P) f ∧ f.coeff 0 = (EllipticTateModule.normOfPlaceUnder ⊥ P : ℤ) ^ 2 := by
  obtain ⟨p, _, _, σ, r, hp, hpP, -, -, -, m, d, -, -, u, c, -⟩ := h
  have hq : EllipticTateModule.normOfPlaceUnder ⊥ P = p := card_bot hp hP hpP
  rw [hq]
  exact ⟨m, d, u, c⟩

lemma tateMatrix_unramified_charpoly_frobenius (h : W A₀ P f) {l : ℕ} [Fact l.Prime] (hl : (l : Zb) ∉ P)
    (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb))) :
    (∀ s ∈ Ine P, mat b (A.act s) = 1) ∧ ∀ φ, IsFrob ⊥ P φ → (mat b (A.act φ)).charpoly = f.map (Int.castRingHom _) := by
  obtain ⟨p, _, _, σ, r, hp, hpP, -, hr, -, -, -, -, -, -, -, ch⟩ := h
  have hb := bij e hr hl
  refine ⟨fun s hs => ?_, fun φ hφ => ?_⟩
  · rw [← mat_map hb b (ri e he hr hs)]
    exact map_one (mh _)
  · rw [← mat_map hb b (rf e he hr hφ)]
    exact ch l _ fun c => hl (c ▸ hpP)

lemma exists_unramified_quotient_tateModule (hB : T.AbelianBaseChangeBasics) (hK : T.PRankGeUnitRoots) (h : W A₀ P f) {l : ℕ} [hl' : Fact l.Prime] (hl : (l : Zb) ∈ P)
    (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb)))
    (hT : ∀ (n : ℕ) (m : A.Pt Qb), ((l ^ n : ℕ) : ℤ) • m = 0 → ∃ x : TateModule l (A.Pt Qb), (x : ℕ → A.Pt Qb) n = m) :
    ∃ (r : ℕ) (π : Matrix (Fin r) (Fin 4) ℤ_[l]) (Φ : SquareMatrix₄ r ℤ_[l]), Function.Surjective π.mulVec ∧
      4 ≤ r + (f.map (Int.castRingHom (ZMod l))).rootMultiplicity 0 ∧ aeval Φ f = 0 ∧ IsUnit Φ ∧
      (∀ s ∈ Ine P, π * mat b (A.act s) = π) ∧ ∀ φ, IsFrob ⊥ P φ → π * mat b (A.act φ) = Φ * π := by
  obtain ⟨p, _, _, σ, r, hp, hpP, hfr, hr, -, m, d, c, a, u, -, -⟩ := h
  obtain rfl : p = l := (Nat.prime_dvd_prime_iff_eq hp hl'.out).1 (by exact_mod_cast (int_mem hp hP hpP l).1 (by exact_mod_cast hl))
  obtain ⟨hd, hfin⟩ := (hB R 2 A₀ (UnitarySimilitudeShimura.primeResidueField P)).2.2.2.1 p hp.ne_zero
  obtain ⟨n, hc, hn⟩ := hK _ p p (A₀.mp σ) f hp.one_lt hd hfin m u (cnt_zmod hfr.2.1 c)
  obtain ⟨⟨b'⟩, -⟩ := TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow p _ n hc
  have hs := nakayama_tm_surjective_of_torsion_surjective (l := p) (r := r.comp (e : A.Pt Qb →+ A₀.Pt Qb)) hT (Module.Finite.of_basis b') fun y hy => by
    obtain ⟨x, hx, rx⟩ := hr.sur p hp.ne_zero y hy
    exact ⟨e.symm x, e.injective (by rw [map_nsmul, AddEquiv.apply_symm_apply, hx, map_zero]), by simpa using rx⟩
  refine ⟨n, LinearMap.toMatrix b b' (tm _), mat b' (A₀.mp σ), tateModule_matrix_surjective b b' hs, d ▸ hn, ?_, ?_, fun s hs' => ?_,
    fun φ hφ => pi_mul b b' (rf e he hr hφ)⟩
  · rw [aeval_mat_eq_mat_aeval, a]; exact map_zero (mh b')
  · exact (mp_unit A₀ hfr).map (mh b')
  · have := pi_mul b b' (ri e he hr hs')
    rwa [show mat b' 1 = 1 from map_one (mh b'), Matrix.one_mul] at this

lemma exists_trace_mul_frobenius_pow_eq (hB : T.AbelianBaseChangeBasics) (hF : T.AbelianFiniteFieldFacts) (hFr : T.FrobeniusEndomorphismPullback) (hE : T.EndomorphismsReduce) (h : W A₀ P f) {x : Module.End ℤ (A.Pt Qb)}
    (hx : A₀.IsAlg Qb (cj e x)) (k : ℕ) : ∃ t : ℤ, ∀ (l : ℕ) [Fact l.Prime]
    (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb))), (l : Zb) ∉ P → ∀ φ, IsFrob ⊥ P φ →
      (mat b x * mat b (A.act φ) ^ (k + 1)).trace = t := by
  obtain ⟨p, _, _, σ, r, hp, hpP, hfr, hr, hir, -, -, -, -, -, -, -⟩ := h
  obtain ⟨ψ, hψ, hrψ⟩ := (hE 2 R A₀ _ hx).2 P r hir
  obtain ⟨E, hEm⟩ := (hB R 2 A₀ (UnitarySimilitudeShimura.primeResidueField P)).2.2.2.2.2.1
  obtain ⟨β, h1, h2, -⟩ := hFr R 2 A₀ (UnitarySimilitudeShimura.primeResidueField P) p p σ hfr
  have hψ' : A₀.IsAlg (UnitarySimilitudeShimura.primeResidueField P) (ψ * A₀.mp σ ^ k) :=
    (hEm _).1 (E.mul_mem ((hEm _).2 hψ) (E.pow_mem ((hEm _).2 ⟨β, h1, h2⟩) k))
  obtain ⟨F, -, -, -, -, -, ch⟩ := hF R 2 A₀ (UnitarySimilitudeShimura.primeResidueField P) p p σ hfr _ hψ'
  refine ⟨-F.coeff 3, fun l _ b hl φ hφ => ?_⟩
  have hb := bij e hr hl
  have e1 := mat_map hb b (φ := x) (φ' := ψ) fun y => by
    show r (e (x y)) = ψ (r (e y))
    rw [conjEnd_apply, hrψ]
  have e2 := mat_map hb b (rf e he hr hφ)
  rw [← e1, ← e2, ← tateMatrixHom_apply, ← tateMatrixHom_apply, ← map_pow, ← map_mul, pow_succ, ← mul_assoc, tateMatrixHom_apply,
    Matrix.trace_eq_neg_charpoly_coeff, ch l _ fun c => hl (c ▸ hpP)]
  simp

end AbelianSurfaceGaloisSystem
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity
open AbelianSurfaceGaloisSystem in
theorem sys (hB : T.AbelianBaseChangeBasics) (hF : T.AbelianFiniteFieldFacts) (hK : T.PRankGeUnitRoots) (hS : T.AbelianSpreadingOut) (hR : T.AbelianPointReduction) (hO : T.DefinedOverNumberFields) (hE : T.EndomorphismsReduce) (hFr : T.FrobeniusEndomorphismPullback) :
    T.SystemFromGeometry := by
  intro A
  obtain ⟨R, A₀, e, hfg, he, hS'⟩ := hS 2 A
  obtain ⟨B, hRB⟩ := hR 2 R A₀ hfg
  obtain ⟨-, -, -, -, hcrd, ⟨E, hEm⟩, hfaith, -, hconj, -⟩ := hB ℚ 2 A Qb
  have hCrd : ∀ (l : ℕ) [Fact l.Prime], HasTorsionCardRank l 4 (A.Pt Qb) := fun l h =>
    hcrd l h.out (Nat.cast_ne_zero.2 h.out.ne_zero)
  have hbas := fun (l : ℕ) [Fact l.Prime] =>
    TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l (A.Pt Qb) 4 (hCrd l)
  let b : ∀ (l : ℕ) [Fact l.Prime], Module.Basis (Fin 4) ℤ_[l] (TateModule l (A.Pt Qb)) := fun l _ => (hbas l).1.some
  have hW : ∀ P : Ideal Zb, ∃ f, ∀ hP : P.IsMaximal, Off B P → W A₀ P f := fun P => by
    by_cases h : P.IsMaximal ∧ Off B P
    · have := h.1
      obtain ⟨f, hf⟩ := exW hF hB A₀ hRB P h.2
      exact ⟨f, fun _ _ => hf⟩
    · exact ⟨0, fun a c => absurd ⟨a, c⟩ h⟩
  choose Q hQ using hW
  have hc : ∀ (g : G) (x : Module.End ℤ (A.Pt Qb)), x ∈ E → A.act g * x * A.act g⁻¹ ∈ E := fun g x hx =>
    (hEm _).2 (by
      have := hconj g x ((hEm x).1 hx)
      have e1 : A.mp (g : Qb ≃ₐ[ℚ] Qb).toAlgHom = A.act g := congrArg A.mp (AlgHom.ext fun _ => rfl)
      have e2 : A.mp (g : Qb ≃ₐ[ℚ] Qb).symm.toAlgHom = A.act g⁻¹ := congrArg A.mp (AlgHom.ext fun _ => rfl)
      rwa [e1, e2] at this)
  have hal : ∀ x : E, A₀.IsAlg Qb (cj e (x : Module.End ℤ (A.Pt Qb))) := fun x =>
    (hS' _ _ (conjEnd_apply e _)).1 ((hEm _).1 x.2)
  refine ⟨mkS A E hc b B Q, b, E.subtype, ?_, Subtype.val_injective, fun φ => ?_, fun g x => ?_, fun l _ =>
    ⟨fun g => rfl, fun x => rfl⟩⟩
  · refine { hom := ?_, cont := ?_, pol := ?_, frob := ?_, ord := ?_, inj := ?_, eqv := ?_, opn := ?_, rat := ?_ }
    · intro l _ g _ h _
      exact Units.ext (by show mat _ _ = mat _ _ * mat _ _; rw [act_mul, ← tateMatrixHom_apply, map_mul]; rfl)
    · intro l _ n
      exact exists_field_pow_dvd_tateMatrix_sub_one e he (hO 2 R A₀).1 (b l) n
    · intro P hP hOff
      exact frobeniusPolynomial_monic_natDegree_pure (hQ P hP hOff)
    · intro l _ P hP hOff hl
      have := hP
      obtain ⟨h1, h2⟩ := tateMatrix_unramified_charpoly_frobenius e he (hQ P hP hOff) hl (b l)
      exact ⟨fun g hg => Units.ext (h1 g hg.1), h2⟩
    · intro l _ P hP hOff hl
      exact exists_unramified_quotient_tateModule e he hB hK (hQ P hP hOff) hl (b l) (hbas l).2
    · intro l _
      refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
      exact hfaith l _ Fact.out (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) ((hEm _).1 x.2)
        fun n y hy => kill (b l) (hbas l).2 hx n y hy
    · intro l _ g x
      have h : A.act g * E.subtype x * A.act g⁻¹ * A.act g = A.act g * E.subtype x := by
        rw [mul_assoc, act_inv', mul_one]
      exact (map_mul (mh (b l)) _ _).symm.trans ((congrArg (mh (b l)) h).trans (map_mul (mh (b l)) _ _))
    · intro x
      obtain ⟨N, hN, h⟩ := open_stabilizer_of_conj e he _ (hE 2 R A₀ _ (hal x)).1
      exact ⟨N, hN, fun g hg => Subtype.ext (h g hg)⟩
    · intro x P φ k hP hOff hφ
      have := hP
      obtain ⟨t, ht⟩ := exists_trace_mul_frobenius_pow_eq e he hB hF hFr hE (hQ P hP hOff) (hal x) k
      exact ⟨t, fun l _ hl => ht l (b l) hl φ hφ⟩
  · exact ⟨fun h => ⟨⟨φ, (hEm φ).2 h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ (hEm _).1 x.2⟩
  · show A.act g * x * A.act g⁻¹ * A.act g = A.act g * x
    rw [mul_assoc, act_inv', mul_one]

end AbelianSurfaceModularity
end
end
