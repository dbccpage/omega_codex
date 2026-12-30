import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable (p m : ℕ) {K L : Type} [Field K] [Field L] [Algebra K L] (σ τ : L ≃ₐ[K] L)
def UnitNormsArePrimePowers (s k : ℕ) : Prop := ∀ ε : (𝓞 L)ˣ, σ • (ε : 𝓞 L) = ε → (m : 𝓞 L) ^ s ∣ (ε : 𝓞 L) - 1 → ∃ (t : ℕ) (κ : (𝓞 L)ˣ), ¬ p ∣ t ∧ σ • (κ : 𝓞 L) = κ ∧ τ • (κ : 𝓞 L) = κ ∧
  (m : 𝓞 L) ^ k ∣ (κ : 𝓞 L) - 1 ∧ (∏ i ∈ Finset.range p, τ ^ i • (ε : 𝓞 L)) ^ t = κ ^ p
def IsRayEquivalent₂ (s : ℕ) (I J : Ideal (𝓞 L)) : Prop := ∃ a a' : 𝓞 L, (m : 𝓞 L) ^ s ∣ a - 1 ∧ (m : 𝓞 L) ^ s ∣ a' - 1 ∧ a ≠ 0 ∧ I * Ideal.span {a} = J * Ideal.span {a'}
end
def ForallAutomorphismPairs (T : ∀ (_ _ _ _ : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L], (L ≃ₐ[K] L) → (L ≃ₐ[K] L) → Prop) : Prop :=
  ∀ (p m s k : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ τ : L ≃ₐ[K] L), p.Prime → p ≠ 2 → p ∣ m → m ≠ 0 → 0 < k → k < s → Commute σ τ → σ ^ p = 1 → τ ^ p = 1 →
    (Function.Bijective fun i : Fin p × Fin p => σ ^ i.1.1 * τ ^ i.2.1) → T p m s k K L σ τ
def N1 : Prop := ForallAutomorphismPairs fun p m s k K L _ _ _ _ _ σ τ => UnitNormsArePrimePowers p m 1 τ s k → ∀ (I : Ideal (𝓞 L)) (A : Ideal (𝓞 K)), σ • I = I → A ^ p = Ideal.relNorm (𝓞 K) I → IsRayEquivalent₂ m s I ⊤ →
  ∃ t, ¬ p ∣ t ∧ IsRayEquivalent₂ m k (A ^ t) ⊤
def N2 : Prop := ForallAutomorphismPairs fun p m s k K L _ _ _ _ _ σ τ => UnitNormsArePrimePowers p m σ τ s (k + 1) → (∀ q : Ideal (𝓞 L), q.IsMaximal → (m : 𝓞 L) ∉ q → q.inertia (L ≃ₐ[K] L) = ⊥) → ∀ I : Ideal (𝓞 L), IsNonzeroCoprimeIdeal m I → IsRayEquivalent₂ m s I (σ • I) →
  ∃ t C, ¬ p ∣ t ∧ IsNonzeroCoprimeIdeal m C ∧ IsRayEquivalent₂ m k (Ideal.relNorm (𝓞 K) I ^ t) (C ^ p)
def OfN : Prop := N1 → N2 → ClosedFieldProperties → ReciprocityAllExponents → UnitsNearOneFromLowerLayer → IdealsRepresentElements → TransferIsIdealExtension → CyclotomicKernelTransfer
end ProPGrothendieck.RestrictedRamification
