import Mathlib
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.Statement
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGalois.FA
def IsDer {B R : Type} [CommRing B] [CommRing R] (π : B →+* R) (d : B →+ R) : Prop :=
  ∀ x y, d (x * y) = π x * d y + π y * d x
def Ttr {B R : Type} [CommRing B] [CommRing R] {j n : ℕ} (d : Fin j → B →+ R) (u : Matrix (Fin n) (Fin n) R)
    (a : Fin j → Matrix (Fin n) (Fin n) B) : R :=
  ∑ s : Equiv.Perm (Fin j), ((Equiv.Perm.sign s : ℤ) : R) *
    (u * (List.ofFn fun l => (a (s l)).map (d l)).prod).trace
def TwistedTraceBasisIndependent : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] (π : B →+* R) (j : ℕ) (d : Fin j → B →+ R),
  (∀ l, IsDer π (d l)) →
  (∀ (n : ℕ) (u : Matrix (Fin n) (Fin n) R) (a : Fin j → Matrix (Fin n) (Fin n) B) (g g' : Matrix (Fin n) (Fin n) B),
    (∀ k l, Commute (a k) (a l)) → (∀ k, Commute u ((a k).map π)) → g * g' = 1 →
    Ttr d (g'.map π * u * g.map π) (fun k => g' * a k * g) = Ttr d u a) ∧
  ∀ (n m : ℕ) (u₁ : Matrix (Fin n) (Fin n) R) (u₂ : Matrix (Fin n) (Fin m) R) (u₃ : Matrix (Fin m) (Fin m) R)
    (a₁ : Fin j → Matrix (Fin n) (Fin n) B) (a₂ : Fin j → Matrix (Fin n) (Fin m) B) (a₃ : Fin j → Matrix (Fin m) (Fin m) B),
    Ttr d (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks u₁ u₂ 0 u₃))
      (fun k => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (a₁ k) (a₂ k) 0 (a₃ k))) =
      Ttr d u₁ a₁ + Ttr d u₃ a₃
def RegularLocalSyzygyFree : Prop := ∀ (B : Type) [CommRing B] [IsRegularLocalRing B], ∃ e : ℕ,
  ∀ (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)] [∀ i, Module.Finite B (M i)]
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module B (F i)] [∀ i, Module.Finite B (F i)] [∀ i, Module.Free B (F i)]
    (p : ∀ i, F i →ₗ[B] M i) (q : ∀ i, M (i + 1) →ₗ[B] F i), (∀ i, Function.Surjective (p i)) →
    (∀ i, Function.Injective (q i)) → (∀ i, Function.Exact (q i) (p i)) → Module.Free B (M e)
def AbstractTwistedTraceLemma : Prop := ∀ (B : Type) [CommRing B] [IsRegularLocalRing B] (I : Ideal B) [I.IsPrime] (f : ℕ) (γB : B ≃+* B),
  0 < f → γB ^ f = 1 → (∀ x, γB x - x ∈ I) →
  ∀ (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] [CharZero 𝕂] [Algebra (B ⧸ I) 𝕂] [FaithfulSMul (B ⧸ I) 𝕂]
    (j : ℕ) (d : Fin j → B →+ B ⧸ I) (D : Fin j → Derivation ℤ 𝕂 𝕂), (∀ l, IsDer (Ideal.Quotient.mk I) (d l)) →
    (∀ l x, D l (algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I x)) =
      algebraMap (B ⧸ I) 𝕂 (∑ g ∈ Finset.range f, d l ((γB ^ g) x))) →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra B 𝒜] [Module.Finite B 𝒜] (γ : 𝒜 ≃+* 𝒜),
    (∀ x, γ (algebraMap B 𝒜 x) = algebraMap B 𝒜 (γB x)) →
    (∀ (Q : Ideal 𝒜) [Q.IsPrime], Q.comap (algebraMap B 𝒜) = I → Algebra.IsEtaleAt B Q) →
  ∀ (a : Fin j → 𝒜), (∀ k, γ (a k) = a k) → ∀ c : 𝒜,
    let Φ : Set (𝒜 →+* 𝕂) := {y | (∀ x, y (algebraMap B 𝒜 x) = algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I x)) ∧
      ∀ x, y (γ x) = y x}
    Φ.Finite ∧ ∃ z : B ⧸ I, ∑ᶠ y ∈ Φ, y c * Matrix.det (Matrix.of fun k l => D l (y (a k))) =
      (f : 𝕂) ^ j * algebraMap (B ⧸ I) 𝕂 z
open scoped TensorProduct in
def NormalDomainTensorNormal : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T]
    [FaithfulSMul (MvPowerSeries (Fin d) O) T],
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsReduced (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) ∧
    IsIntegrallyClosed (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)
def UnramifiedNormalityOfTensorNormal : Prop := NormalDomainTensorNormal → UnramifiedExtensionNormality
def AbstractTwistedTraceOfSyzygyFree : Prop := TwistedTraceBasisIndependent → RegularLocalSyzygyFree → AbstractTwistedTraceLemma
def TwistedTraceLemmaOfAbstract : Prop := TwistedTraceHypotheses → AbstractTwistedTraceLemma → TwistedTraceLemma
end ArtinGalois.FA
