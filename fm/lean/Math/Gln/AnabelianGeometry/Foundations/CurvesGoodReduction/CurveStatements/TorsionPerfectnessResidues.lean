import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PrimeLevelPerfectness
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.WeilPairingDefs

namespace PadicSections
namespace V

open B Matrix

def IsCharZeroOrAlgOverFinite (k : Type) [Field k] : Prop := CharZero k ∨ IsAlgebraicOverFiniteField k

def Pic0DivisibleCharZeroOrAlgOverFinite : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    ∀ x : PicardZero k F, ∃ y : PicardZero k F, N • y = x

def PicTorsionFiniteCharZeroOrAlgOverFinite : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → Finite (Pic0Tors k F N)

def PairingPerfectCharZeroOrAlgOverFinite : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → ∀ e : PicardZero k F → PicardZero k F → k,
    IsWeilPairingOfLevel N e → ∀ x : PicardZero k F, N • x = 0 → x ≠ 0 → ∃ y : PicardZero k F, N • y = 0 ∧ e x y ≠ 1

def ResidueTheoremSum : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
    ∀ ω : KaehlerDifferential k F, {V | r V ω ≠ 0}.Finite ∧ ∑ᶠ V : HPlace k F, r V ω = 0

def CurvePairingDataExists : Prop := ∀ (k F K F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'], IsCharZeroOrAlgOverFinite K →
  IsAlgebraicOverPrimeField k → IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' → ∀ g : ℕ, IsGenus k F g →
  ∀ (p : ℕ) [Fact p.Prime], (p : k) ≠ 0 → ∀ (Γ : Type) [Group Γ] (act : Γ → ConstantPreservingAut₃ K F')
    (δ : ConstantPreservingAut₃ K F'),
    (∀ (γ γ' : Γ) (f : F'), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) →
    (∀ f : F', (act 1).σ f = f) → (∀ z : K, δ.σ (algebraMap K F' z) = algebraMap K F' z) →
    (∀ (γ : Γ) (f : F'), (act γ).σ (δ.σ f) = δ.σ ((act γ).σ f)) →
    ∃ (φ : TateMod K F' p ≃+ (Fin g × Bool → ℤ_[p]))
      (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : Γ →* ℤ_[p]ˣ)
      (Bz : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : ℕ → K)
      (e : ℕ → PicardZero K F' → PicardZero K F' → K),
      IsTateBasis p φ ∧ (∀ γ, ActsBy p φ (act γ) (ρ γ)) ∧ ActsBy p φ δ Dt ∧
      (∀ (γ : Γ) (n : ℕ) (z : K), z ^ (p ^ n) = 1 → ∃ c : ℕ,
        ((c : ℤ_[p]) - (χ γ : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
        (act γ).σ (algebraMap K F' z) = algebraMap K F' (z ^ c)) ∧
      (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ (∀ n, ζ (n + 1) ^ p = ζ n) ∧
      (∀ n, IsWeilPairingOfLevel (p ^ n) (e n) ∧ WeilPairingProperties₂ (p ^ n) (e n)) ∧
      (∀ (x y : TateMod K F' p) (n : ℕ), ∃ c : ℕ,
        ((c : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
        e n (x.1 n) (y.1 n) = ζ n ^ c) ∧
      IsUnit Bz.det ∧ (∀ v, v ⬝ᵥ (Bz *ᵥ v) = 0) ∧
      (∀ γ v w, (ρ γ *ᵥ v) ⬝ᵥ (Bz *ᵥ (ρ γ *ᵥ w)) = (χ γ : ℤ_[p]) * (v ⬝ᵥ (Bz *ᵥ w))) ∧
      ∀ v w, (Dt *ᵥ v) ⬝ᵥ (Bz *ᵥ (Dt *ᵥ w)) = v ⬝ᵥ (Bz *ᵥ w)

def PairingPerfectCharZeroOrAlgFiniteOfPrime : Prop :=
  CurveBasicProperties.{0} → WeilPairingPerfectPrimeLevel → Pic0DivisibleCharZeroOrAlgOverFinite → DivisorMovingLemma₂.{0} → WeilPairingExists₂.{0} → WeilPairingLevelCompat.{0} → PairingPerfectCharZeroOrAlgOverFinite

def CurvePairingDataOfTorsionStructure : Prop :=
  CurveBasicProperties.{0} → PicTorsionStructureConstExt.{0} → Pic0DivisibleCharZeroOrAlgOverFinite → WeilPairingExists₂.{0} → WeilPairingLevelCompat.{0} → PairingPerfectCharZeroOrAlgOverFinite → CurvePairingDataExists

end V
end PadicSections
