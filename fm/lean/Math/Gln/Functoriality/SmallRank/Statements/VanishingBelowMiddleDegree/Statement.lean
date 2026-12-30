import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
open NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
def HasImagQuadraticSplitAtTwo (F : Type) [Field F] : Prop := ∃ (d : ℕ) (δ : F), d % 8 = 7 ∧ δ ^ 2 = -(d : F)
variable {F : Type} [Field F] [NumberField F]
variable (F) in
def SplitsCompletelyIn (ℓ : ℕ) : Prop := ∀ w : Pl F, (ℓ : 𝓞 F) ∈ w.asIdeal →
  Nat.card (𝓞 F ⧸ w.asIdeal) = ℓ ∧ Valued.v (ℓ : Fv F w) = WithZero.exp (-1 : ℤ)
def Reps [IsCMField F] (ℓ : ℕ) {ι : Type} (w : ι → Pl F) : Prop :=
  (∀ v, (ℓ : 𝓞 F) ∈ (w v).asIdeal ∧ UnitaryLift.cP (w v) ≠ w v) ∧
  ∀ u : Pl F, (ℓ : 𝓞 F) ∈ u.asIdeal → ∃! v, u = w v ∨ u = UnitaryLift.cP (w v)
def Van : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  ∀ (p : ℕ) (Λ : Type) [Field Λ] [Finite Λ] [CharP Λ p] (J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w))), IsLev J →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (ι : Type) [Fintype ι] (w : ι → Pl F) (j : ∀ v, GL (Fin 4) (Fv F (w v)) →* UUa F), Reps ℓ w →
  (∀ v, IsUnitaryLocalEmbedding (w v) (j v)) → ∀ (T : Type) [CommRing T] [Algebra Λ T] (a : (Level.triv Λ (unitaryProductLevel₃ J)).Act T)
  (t : ι → ℕ → T), (∀ v, t v 0 = 1) →
  (∀ v i, 1 ≤ i → i ≤ 4 → ∃ δ, IsMinusculeDiagonal₂ (w v) i δ ∧
    a.op (t v i) - dbl Λ (j v) (SymplecticTransfer.IntegralGLSubgroup (w v) (Fin 4)) δ ∈ (Level.triv Λ (unitaryProductLevel₃ J)).ideal) →
  ∃ N : ℕ, KillsBelow a Λ (unitaryRationalToAdelic F) ((∏ v, genericHeckeElement₃ ℓ (t v)) ^ N) (2 * Module.finrank ℚ F)
end MiddleDegreeVanishing
