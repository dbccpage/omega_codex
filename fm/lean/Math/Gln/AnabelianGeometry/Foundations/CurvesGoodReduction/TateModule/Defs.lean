import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.PrimitiveModuleWeilPairing

namespace PadicSections
namespace V

open B Matrix

def TateModuleCurveData : Prop := ∀ (k F K F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsAlgebraicOverPrimeField k → IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' → ∀ g : ℕ, IsGenus k F g →
  ∀ (p : ℕ) [Fact p.Prime], (p : k) ≠ 0 → ∀ (Γ : Type) [Group Γ] (act : Γ → ConstantPreservingAut₃ K F')
    (δ : ConstantPreservingAut₃ K F'),
    (∀ (γ γ' : Γ) (f : F'), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) →
    (∀ f : F', (act 1).σ f = f) → (∀ z : K, δ.σ (algebraMap K F' z) = algebraMap K F' z) →
    (∀ (γ : Γ) (f : F'), (act γ).σ (δ.σ f) = δ.σ ((act γ).σ f)) →
    ∃ (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : Γ →* ℤ_[p]ˣ)
      (Bm : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)),
      IsTateRep p Γ act ρ δ Dt χ ∧ (∀ v, v ≠ 0 → ∃ y, v ⬝ᵥ (Bm *ᵥ y) ≠ 0) ∧
      (∀ γ v y, (PadicAlgClMatrix (ρ γ) *ᵥ v) ⬝ᵥ (Bm *ᵥ (PadicAlgClMatrix (ρ γ) *ᵥ y)) =
        L9_toΩ (χ γ : ℤ_[p]) * (v ⬝ᵥ (Bm *ᵥ y))) ∧
      ∀ v y, (PadicAlgClMatrix Dt *ᵥ v) ⬝ᵥ (Bm *ᵥ (PadicAlgClMatrix Dt *ᵥ y)) = v ⬝ᵥ (Bm *ᵥ y)

def TateModuleCurveDataOfTorsion : Prop :=
  PicTorsionStructureConstExt.{0} → Pic0DivisiblePrimeToChar.{0} → WeilPairingExists₂.{0} → WeilPairingLevelCompat.{0} → WeilPairingPerfectConstExt.{0} → TateModuleCurveData

end V
end PadicSections
