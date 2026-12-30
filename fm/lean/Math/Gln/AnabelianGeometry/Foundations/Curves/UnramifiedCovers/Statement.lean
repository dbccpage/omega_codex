import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCoverNorm

open B V K UnramifiedGaloisCover

def KummerPairing : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsAlgebraicOverFiniteField k → IsFunField k F →
    ∀ (Om : Type) [Field Om] [Algebra F Om] [IsAlgClosure F Om] (l c : ℕ), l.Prime → 1 ≤ c →
      (l : k) ≠ 0 → ∀ ζ : k, IsPrimitiveRoot ζ (l ^ c) →
      ∃ kp : (Om ≃ₐ[F] Om) → (Pic0Tors k F (l ^ c) →+ ZMod (l ^ c)),
        (∀ σ (x : Pic0Tors k F (l ^ c)), IsKummerValue (l ^ c) ζ σ (x : PicardZero k F) (kp σ x)) ∧
        (∀ σ τ, kp (σ * τ) = kp σ + kp τ) ∧ Function.Surjective kp ∧
        ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra F F')
          (_ : IsScalarTower k F F') (j : F' →ₐ[F] Om),
          IsFunField k F' ∧ Nonempty (UnramifiedGaloisCover₂ k F F') ∧
          Module.finrank F F' = Nat.card (Pic0Tors k F (l ^ c)) ∧
          ∀ σ, kp σ = 0 ↔ ∀ x : F', σ (j x) = j x

def NormOrNormalizerStatement : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsAlgebraicOverFiniteField k → IsFunField k F → IsFunField k F' →
    UnramifiedGaloisCover₂ k F F' →
    ∀ l e : ℕ, l.Prime → (l : k) ≠ 0 → Module.finrank F F' = l ^ e →
    (∃ τ₀ : F' ≃ₐ[F] F', ∀ σ, σ ∈ Subgroup.zpowers τ₀) →
    ∀ f : F, f ≠ 0 → ∃ (a : k) (h : F'), a ≠ 0 ∧ h ≠ 0 ∧
      algebraMap F F' f = algebraMap k F' a * ConjugateProduct F h

def CyclicCoverNormDivisor : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsAlgebraicOverFiniteField k → IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (l e : ℕ), l.Prime → (l : k) ≠ 0 → Module.finrank F F' = l ^ e →
    ∀ τ : F' ≃ₐ[F] F', (∀ σ, σ ∈ Subgroup.zpowers τ) →
    ∀ (D' : HDiv k F) (f' : F), f' ≠ 0 → IsDivOf k F f' ((l ^ e) • D') →
      ∃ (M : HDiv k F') (h : F') (a : k), h ≠ 0 ∧ a ≠ 0 ∧
        IsDivOf k F' h (HDiv.push (ConstantPreservingAut₄ τ) M - M - c.pull D') ∧
        algebraMap F F' f' * ConjugateProduct F h = algebraMap k F' a

instance tower {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (E : IntermediateField F F') : IsScalarTower k E F' :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k F E, ← IsScalarTower.algebraMap_apply F E F',
      ← IsScalarTower.algebraMap_apply]

def IntermediateCoverUnramified : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (E : IntermediateField F F'), IsGalois F E →
      IsFunField k E ∧ ∃ (cE : UnramifiedGaloisCover₂ k F E) (c' : UnramifiedGaloisCover₂ k E F'),
        (∀ P' : HPlace k F', c.res P' = cE.res (c'.res P')) ∧
        (∀ (τ : F' ≃ₐ[F] F') (D : HDiv k F), HDiv.push (ConstantPreservingAut₄ τ) (c.pull D) = c.pull D) ∧
        ∀ (τ : F' ≃ₐ[F] F') (τE : E ≃ₐ[F] E), (∀ x : E, (τ (x : F') : F') = (τE x : F')) →
          ∀ D : HDiv k E, HDiv.push (ConstantPreservingAut₄ τ) (c'.pull D) = c'.pull (HDiv.push (ConstantPreservingAut₄ τE) D)

def DivisorMapEqPullback : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (f : F) (D : HDiv k F), f ≠ 0 → IsDivOf k F f D →
      IsDivOf k F' (algebraMap F F' f) (c.pull D)

def PicZeroTorsionFree : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsAlgebraicOverFiniteField k → IsFunField k F →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
      ∃ b : ℕ, Nonempty (Pic0Tors k F (l ^ c) ≃+ (Fin b → ZMod (l ^ c)))

end UnramifiedCoverNorm
end G
end PadicSections
