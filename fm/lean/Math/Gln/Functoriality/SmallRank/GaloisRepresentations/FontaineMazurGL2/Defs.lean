import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMFieldStatement
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.CrystallineCompatibleSystems
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly Big IsUnitaryConjSelfDual)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
noncomputable section
namespace TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime]
def ek (l : ℕ) [Fact l.Prime] (g : G) : kl l := ((eb l g).val : kl l)
def em (k₀ : Subfield (kl l)) (Y : GL (Fin 2) (kl l)) (s : GL (Fin 2) k₀) : GL (Fin 2) (kl l) :=
  Y * Matrix.GeneralLinearGroup.map k₀.subtype s * Y⁻¹
structure HasLargeImage₂ (H : Subgroup G) (ρb : Rep 2 (kl l)) (k₀ : Subfield (kl l)) (Y : GL (Fin 2) (kl l)) : Prop where
  fin : Finite k₀
  sl : ∀ s : GL (Fin 2) k₀, s.val.det = 1 → ∃ g ∈ H, ρb g = em k₀ Y s
  pr : ∀ g ∈ H, ∃ (c : kl l) (s : GL (Fin 2) k₀), (ρb g).val = c • (em k₀ Y s).val
abbrev ResidualMatrixCondition : Type := ∀ (l : ℕ) [Fact l.Prime], GL (Fin 2) (kl l) → Prop
def entriesInPrimeField : ResidualMatrixCondition := fun l _ s => ∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))
def cT : ResidualMatrixCondition := fun _ _ _ => True
structure LargeResidualData (Q : ResidualMatrixCondition) (F : Fld) (ρb : Rep 2 (kl l)) (k₀ : Subfield (kl l)) (Y : GL (Fin 2) (kl l)) : Prop where
  fz : IsOpenKernelHom (Gal F) ρb
  lg : HasLargeImage₂ (Gal F) ρb k₀ Y
  cnd : ∀ g ∈ Gal F, Q l (Y⁻¹ * ρb g * Y)
def IsResiduallyAutomorphicOverCM (ι : Ql l ≃+* ℂ) (L : Fld) [NumberField L] (ρb : Rep 2 (kl l)) : Prop := ∃ (π : Cusp L (Fin 2)) (r : Rep 2 (Ol l)),
  IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r ∧ Iso (Gal L) ρb (red r)
def ResidualPotentialAutomorphy (C : ℕ) (Q : ResidualMatrixCondition) : Prop := ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) k₀ Y,
  C < l → TR F → FiniteDimensional ℚ X → GalOver F X → LargeResidualData Q F ρb k₀ Y → (∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) →
  ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L), L = K ⊔ E₀ ∧ GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧
    HasLargeImage₂ (Gal L) ρb k₀ Y ∧ IsResiduallyAutomorphicOverCM ι L ρb ∧ ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
def LgK : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (ρb : Rep 2 (kl l)) k₀ Y, 7 ≤ l → FiniteDimensional ℚ F →
  IsOpenKernelHom (Gal F) ρb → HasLargeImage₂ (Gal F) ρb k₀ Y → (Irr (Gal F) ρb ∧ ((∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) → Big F ρb)) ∧
  (∀ L, SolStep F L → HasLargeImage₂ (Gal L) ρb k₀ Y) ∧
  (∀ L, GalOver F L → (∃ g ∈ Gal L, ∀ c : kl l, (ρb g).val ≠ c • 1) → HasLargeImage₂ (Gal L) ρb k₀ Y) ∧
  ∀ L L', GalOver F L → GalOver F L' → HasLargeImage₂ (Gal L) ρb k₀ Y → HasLargeImage₂ (Gal L') ρb k₀ Y → HasLargeImage₂ (Gal (L ⊔ L')) ρb k₀ Y
def IsUnitaryParallelWeight {K : Fld} [NumberField K] (u : ℕ) (π : Cusp K (Fin 2)) : Prop := π.Unitary ∧ PolarisedDeformation.HasArithmeticProgressionWeights π u ∧
  ∃ ω : Hecke K, π.IsCC ω ∧ ∀ x, ω.χ (x, 1) = 1
def IsAttachedToParallelWeightForm {F : Fld} [NumberField F] (u : ℕ) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop := ∃ π : Cusp F (Fin 2), IsUnitaryParallelWeight u π ∧
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
structure PotCrystallineOddWeightRep (u : ℕ) (a : ℤ) (F : Fld) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  ae : AutomorphyLifting.UnrAe F R
  fin : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F R
  det : ∃ N : Fld, TR N ∧ SolStep F N ∧ ∀ g ∈ Gal N, eps l g * (gen R g).val.det = 1
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧
    PadicHodge.D.dR 2 l F P R fun _ => (Multiset.range 2).map fun j : ℕ => a + u * j
def FontaineMazurOddWeight (C : ℕ) (Q : ResidualMatrixCondition) : Prop := ∀ (l u : ℕ) (a : ℤ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) k₀ Y, C < l → TR F → Odd u → ¬ l ∣ u → 2 * a = 1 - u → PotCrystallineOddWeightRep u a F R → LargeResidualData Q F (red R) k₀ Y →
  IsAttachedToParallelWeightForm (F := F) u ι R
end TotallyRealModularity.G
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
noncomputable section
namespace TotallyRealModularity.G
def EigenvalueRatioOrderGtFive {k : Type} [Field k] (h : GL (Fin 2) k) : Prop := ∀ m : ℕ, 0 < m → m ≤ 5 → (h ^ m).val.trace ^ 2 ≠ 4 * (h ^ m).val.det
def EigenvalueRatioOrderGt {k : Type} [Field k] (m₀ : ℕ) (h : GL (Fin 2) k) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ m₀ → (h ^ m).val.trace ^ 2 ≠ 4 * (h ^ m).val.det
def DicksonTrichotomy : Prop := ∀ (l : ℕ) [Fact l.Prime] (i : ZMod l →+* kl l) (H : Subgroup (GL (Fin 2) (ZMod l))), 7 ≤ l →
  (∃ h ∈ H, EigenvalueRatioOrderGtFive h) → (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ H) ∨
    (∃ X : GL (Fin 2) (kl l), ∀ h ∈ H, (X * Matrix.GeneralLinearGroup.map i h * X⁻¹).val 1 0 = 0) ∨
    (¬ l ∣ Nat.card H ∧ ∃ H₀ ≤ H, H₀.relIndex H = 2 ∧ (∀ h ∈ H, h ∉ H₀ → h.val.trace = 0) ∧
      ∀ h ∈ H, h.val.trace ≠ 0 → h ∈ H₀)
def repOverIntegralClosure {l : ℕ} [Fact l.Prime] (ρ : Rep 2 ℤ_[l]) : Rep 2 (Ol l) := fun g => Matrix.GeneralLinearGroup.map (zO l) (ρ g)
def CrystallineInertiaParallelWeight : Prop := ∀ u m₀ : ℕ, 0 < u → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep 2 ℤ_[l]), C < l →
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k → IsRep (loc k P) (repOverIntegralClosure ρ) → PadicHodge.D.cris 2 l k P (repOverIntegralClosure ρ) →
  PadicHodge.D.dR 2 l k P (repOverIntegralClosure ρ) (fun _ => {0, (u : ℤ)}) →
  (∃ g ∈ Ine P, EigenvalueRatioOrderGt m₀ (md ρ g) ∧ (¬ l ∣ Nat.card (md ρ '' (Ine P : Set G)) → ∀ x ∈ Ine P, ∃ m : ℕ, md ρ x = md ρ g ^ m)) ∧
  ∀ X : GL (Fin 2) (kl l), (∀ g ∈ loc k P, (X * red (repOverIntegralClosure ρ) g * X⁻¹).val 1 0 = 0) → ∀ g ∈ Ine P,
    (md ρ g).val.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (((um l (ez l g))⁻¹ ^ u : (ZMod l)ˣ) : ZMod l))
structure CrystallineSystemMemberOddWeight {l : ℕ} [Fact l.Prime] (u : ℕ) (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l])
    (ρ : Rep 2 ℤ_[l]) : Prop where
  rep : IsRep (Gal k) (repOverIntegralClosure ρ)
  det : ∀ g ∈ Gal k, (ρ g).val.det * (ez l g : ℤ_[l]) ^ u = 1
  frob : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → Unram k P ρ ∧
    ∀ φ, IsFrob k P φ → (((ρ φ⁻¹).val.trace : ℤ_[l]) : ℚ_[l]) = lam (a P)
  cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 2 l k P (repOverIntegralClosure ρ) ∧ PadicHodge.D.dR 2 l k P (repOverIntegralClosure ρ) fun _ => {0, (u : ℤ)}
def BigImageParallelWeight : Prop := ∀ (u : ℕ) (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), 0 < u → TR k → FiniteDimensional ℚ M →
  FiniteDimensional ℚ N → (∀ P, IsIntegral ℤ (a P)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + (normOfPlaceUnder k P : ℂ) ^ u = 0 →
    ‖α‖ = √(normOfPlaceUnder k P) ^ u) →
  (¬ ∃ K, IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ ρ, CrystallineSystemMemberOddWeight u k M a B lam ρ) →
  ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]), b < l ∧ SplC l N ∧ ∀ ρ, CrystallineSystemMemberOddWeight u k M a B lam ρ →
    ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k, md ρ g = s
def BigUOf : Prop := DicksonTrichotomy → CrystallineInertiaParallelWeight → BigImageParallelWeight
def SysOf : Prop := FontaineMazurStatements.FontaineMazurParallelWeight → BigImageParallelWeight → FontaineMazurStatements.CompatibleSystemModularityParallel
end TotallyRealModularity.G
end
end
