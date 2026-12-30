module
public import Mathlib

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

def IsIntegralOverIdeal {A : Type*} [CommRing A] (J : Ideal A) (x : A) : Prop :=
  ∃ p : Polynomial A, p.Monic ∧ (∀ i, p.coeff i ∈ J ^ (p.natDegree - i)) ∧ p.eval x = 0

def RadicalOfIntegralOverIdeal : Prop :=
  ∀ (A : Type) [CommRing A] (J : Ideal A) (x : A), IsIntegralOverIdeal J x → x ∈ J.radical

def UnitIdealOfRadicalMembership : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, χ s * θ a ^ e ∈ (Ideal.span (Set.range W)).radical) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

def FramesGenerateUnitIdeal : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, IsIntegralOverIdeal (Ideal.span (Set.range W)) (χ s * θ a ^ e)) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

end AbcNumberFields.ThetaHeights.Ring
