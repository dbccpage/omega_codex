import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Local
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section
variable {x : Pt} {n : ℕ}
def HasCongruenceFixedVector (ρ : Rp (GLv (Fin n) x.v)) (l : ℕ) : Prop := ∃ y, y ≠ 0 ∧
  ∀ g : GLv (Fin n) x.v, (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → ρ.π g y = y
def ClassHasCongruenceFixedVector (a : Cl x) (l : ℕ) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), ρ.Good ∧ cl ρ = a ∧ HasCongruenceFixedVector ρ l
def AllHaveCongruenceFixedVector (S : Multiset (Cl x)) (l : ℕ) : Prop := ∀ a ∈ S, ClassHasCongruenceFixedVector a l
def cψ (ψ : AddChar x.K Circle) : ℕ := (nPsi x ψ).natAbs
variable (x)
def rat (A : Multiset ℂ) (s : ℂ) : ℂ :=
  (A.map fun z => (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (z - s)) / (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (z - s + 1))).prod
def HasGammaFactorShape (g : ℂ → ℂ) (f : ℤ) (A : Multiset ℂ) : Prop := ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq g fun s => C * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * s)) * rat x A s
def HasGammaExponent (g : ℂ → ℂ) (f : ℤ) : Prop := ∃ A, HasGammaFactorShape x g f A
end
def GamF : Prop := ∀ (x : Pt) ψ (S T : Multiset (Cl x)), GoodPsi x ψ → AllCuspidal S → AllCuspidal T → ∃ f A, HasGammaFactorShape x (multisetGammaFactor S T ψ) f A ∧
  A.card ≤ rk S * rk T ∧ ∀ z ∈ A, FF S T z ≠ 0 ∧ ∃ a ∈ S, ∃ b ∈ T, |z.re| ≤ |nx a| + |nx b|
def GammaExponentBasicProperties : Prop := ∀ (x : Pt) (g g' : ℂ → ℂ) (f f' : ℤ), (HasGammaExponent x g f → HasGammaExponent x g f' → f = f') ∧
  (HasGammaExponent x g f → HasGammaExponent x g' f' → HasGammaExponent x (fun s => g s * g' s) (f + f')) ∧ (MeromorphicEq g g' → HasGammaExponent x g f → HasGammaExponent x g' f) ∧
  (∀ c : ℂ, c ≠ 0 → HasGammaExponent x g f → HasGammaExponent x (fun s => c * g s) f) ∧ (∀ z, HasGammaExponent x g f → HasGammaExponent x (fun s => g (s + z)) f) ∧
  (Mono x g f → HasGammaExponent x g f) ∧ HasGammaExponent x (fun _ => 1) 0
def WhittakerVectorOfBoundedLevel : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (x : Pt) ψ (ρ : Rp (GLv (Fin n) x.v)) (l : ℕ), GoodPsi x ψ → ρ.Good → Generic ρ ψ →
  HasCongruenceFixedVector ρ l → Lvl ρ ψ (C * (l + cψ ψ + 1))
def GammaExponentBoundedByLevel : Prop := ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ (x : Pt) ψ (ρ : Rp (GLv (Fin (m + 1)) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) (k : ℕ) (f : ℤ),
  GoodPsi x ψ → ρ.Good → ρ'.Good → Lvl ρ ψ k → Lvl ρ' ψ⁻¹ k → HasGammaExponent x (rankinSelbergGammaFactor ρ ρ' ψ) f → f ≤ (C * (k + cψ ψ + 1) : ℕ)
def LevelBoundedByGammaExponent : Prop := ∀ (x : Pt) ψ (m : ℕ) (ρ : Rp (GLv (Fin m) x.v)) (f : ℤ), GoodPsi x ψ → 0 < m → ρ.Good → Generic ρ ψ →
  Mono x (rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ) f → -((m * cψ ψ : ℕ) : ℤ) ≤ f ∧ HasCongruenceFixedVector ρ (f + (m * cψ ψ : ℕ)).toNat
def CuspidalClassCharacterExponents : Prop := ∀ (x : Pt) ψ, GoodPsi x ψ →
  (∀ (a : Cl x) (χ : Chr x) (f : ℤ), Cu a → Continuous χ → HasGammaExponent x (multisetGammaFactor {tw χ a} {ch 1} ψ) f →
    -((dm a * cψ ψ : ℕ) : ℤ) ≤ f ∧ ∀ l, cond x χ ≤ l → ClassHasCongruenceFixedVector a ((f + (dm a * cψ ψ : ℕ)).toNat + l)) ∧
  (∃ χ : Chr x, Continuous χ ∧ cond x χ = 2 ∧ ∀ f, HasGammaExponent x (multisetGammaFactor {ch χ} {ch 1} ψ) f → Mono x (multisetGammaFactor {ch χ} {ch 1} ψ) f ∧ f ≤ 2 + cψ ψ) ∧
  (∀ (a : Cl x) l l', ClassHasCongruenceFixedVector a l → l ≤ l' → ClassHasCongruenceFixedVector a l') ∧ (∀ (a : Cl x) l, Cu a → ClassHasCongruenceFixedVector a l → ClassHasCongruenceFixedVector (mirrorClass a) l) ∧
  (∀ (a : Cl x) (χ : Chr x) l, Cu a → Continuous χ → cond x χ ≤ l + 1 → ClassHasCongruenceFixedVector a l → ClassHasCongruenceFixedVector (tw χ a) l) ∧
  ∀ χ : Chr x, Continuous χ → ClassHasCongruenceFixedVector (ch χ) (cond x χ)
def CuspidalPairExponentBound : Prop := ∀ N : ℕ, ∃ C : ℕ, ∀ (x : Pt) ψ (S T : Multiset (Cl x)) (l : ℕ) (f : ℤ), GoodPsi x ψ → AllCuspidal S → AllCuspidal T → rk S ≤ N →
  rk T ≤ N → AllHaveCongruenceFixedVector S l → AllHaveCongruenceFixedVector T l → HasGammaExponent x (multisetGammaFactor S T ψ) f → f ≤ (C * (l + cψ ψ + 1) : ℕ)
def GenericFixedVectorLevelBound : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℕ, ∀ (x : Pt) ψ (ρ : Rp (GLv (Fin n) x.v)) (l : ℕ), GoodPsi x ψ → ρ.Good → Generic ρ ψ →
  HasCongruenceFixedVector ρ l → AllHaveCongruenceFixedVector (supp (cl ρ)) (C * (l + cψ ψ + 1))
def CuspidalTripleLevelBound : Prop := ∀ N : ℕ, ∃ C : ℕ, ∀ (x : Pt) ψ (S T U : Multiset (Cl x)) (l : ℕ) (c : ℂ), GoodPsi x ψ → AllCuspidal S → AllCuspidal T → AllCuspidal U →
  rk S ≤ N → rk T ≤ N → rk U ≤ N → AllHaveCongruenceFixedVector S l → AllHaveCongruenceFixedVector T l → c ≠ 0 →
  (∀ χ : Chr x, Continuous χ → MeromorphicEq (multisetGammaFactor (U.map (tw χ)) {ch 1} ψ) fun s => c * multisetGammaFactor (S.map (tw χ)) T ψ s) →
  AllHaveCongruenceFixedVector U (C * (l + cψ ψ + 1))
end CyclicBaseChange.L
