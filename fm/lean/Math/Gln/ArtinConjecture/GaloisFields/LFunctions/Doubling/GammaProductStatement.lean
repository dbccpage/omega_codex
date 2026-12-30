import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SplitValueStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.ConvergenceBoundStatement
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

def GamProd2 : Prop := ∀ (L : LL) (D : Ms x) (ρ ρ₁ ρ' : Irr x n) (V V' : WD x n) (Φ : x.W) (ν ω : x.Kˣ →* ℂˣ),
  0 < n → DualAbs ρ ρ₁ ρ' ν → ρ.IsCentralCharacter ω → (L.r x n ρ).IsDual V → (L.r x n ρ').IsDual V' → LF.deg Φ = -1 →
  (L.r x n ρ).WeilDeligneLFactorInv Φ 0 ≠ 0 → V.WeilDeligneLFactorInv Φ 1 ≠ 0 →
  gam L D.ψ ρ V Φ 0 * gam L D.ψ ρ' V' Φ 0 = ω (-1)

def UnitaryGenericLFactorStatement : Prop := ∀ (L : LL) (σ ρ : Irr x n) (V : WD x n) (Φ : x.W) (χ χ' : x.Kˣ →* ℂˣ),
  0 < n → Unitary σ → σ.Generic → Continuous χ → (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) →
  (∀ t, (χ' t : ℂ) = χ t * (‖(t : x.K)‖ : ℂ) ^ (-((n : ℂ) - 1) / 2)) → σ.IsDetCharacterTwist χ' ρ → (L.r x n ρ).IsDual V →
  LF.deg Φ = -1 → (L.r x n ρ).WeilDeligneLFactorInv Φ 0 ≠ 0 ∧ V.WeilDeligneLFactorInv Φ 1 ≠ 0

def GamProd2All : Prop := ∀ (x : LF) (n : ℕ), @GamProd2 x n
def UGenLAll : Prop := ∀ (x : LF) (n : ℕ), @UnitaryGenericLFactorStatement x n
def LocalDoublingFactorizationContOfGeneric : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingUnfolding x n → @CoefBd2 x n → @ConvBd3 x n → GodementJacquetLocal → @UnitaryGenericLFactorStatement x n →
  @LocalDoublingFactorizationCont x n
def DoublingValueAtLevelOfUnitaryGeneric : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingFactorizationCont x n → @LocalZetaValueAtLevel x n → @GamProd2 x n → @UnitaryGenericLFactorStatement x n → @DoublingValueAtLevel x n
def UnramifiedDoublingValueOfUnitaryGeneric : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingFactorizationCont x n → @UnramifiedSplitZetaIntegral x n → GodementJacquetLocal → @UnitaryGenericLFactorStatement x n → @UnramifiedDoublingValue x n

end ArtinGalois.TDbl
