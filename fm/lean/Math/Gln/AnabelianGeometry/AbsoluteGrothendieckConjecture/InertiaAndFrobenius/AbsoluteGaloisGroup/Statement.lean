import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.HermiteTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Defs

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi)

def inertiaElementsOver (k : Type) [Field k] (T : Set ℕ) : Set (AbsGaloisGroup₂ k) :=
  {σ | ∃ (p : ℕ) (_ : Fact p.Prime) (j : Kb k →+* PadicAlgCl p), p ∈ T ∧ actsAsResiduePow 1 j σ}

def ConjugationStatement : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] (j : Kb k →+* PadicAlgCl p) (σ γ : AbsGaloisGroup₂ k)
  (q : ℕ), actsAsResiduePow q j σ → ∃ j' : Kb k →+* PadicAlgCl p, actsAsResiduePow q j' (γ * σ * γ⁻¹ : AbsGaloisGroup₂ k)
def RootStatement : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] (j : Kb k →+* PadicAlgCl p) (σ : AbsGaloisGroup₂ k)
  (q m : ℕ), actsAsResiduePow q j σ → ¬ p ∣ m → Chi σ m q
def RamificationLocusFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] (W : Subgroup (AbsGaloisGroup₂ k)), IsOpen (W : Set (AbsGaloisGroup₂ k)) →
  ∃ R : Finset ℕ, inertiaElementsOver k {p | p ∉ R} ⊆ W
def HermiteBoundedIndexSubgroup : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset ℕ) (B : ℕ), ∃ W0 : Subgroup (AbsGaloisGroup₂ k),
  W0.Normal ∧ IsOpen (W0 : Set (AbsGaloisGroup₂ k)) ∧ inertiaElementsOver k {p | p ∉ S} ⊆ W0 ∧
  ∀ W : Subgroup (AbsGaloisGroup₂ k), IsOpen (W : Set (AbsGaloisGroup₂ k)) → W.index ≤ B → inertiaElementsOver k {p | p ∉ S} ⊆ W → W0 ≤ W
def CyclotomicIndependence : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ R : Finset ℕ, ∀ M1 M2 a : ℕ, M1 ≠ 0 → M2 ≠ 0 →
  M1.Coprime M2 → (∀ p ∈ R, p.Prime → ¬ p ∣ M2) → a.Coprime M2 → a ≡ 1 [MOD M1] →
  ∃ σ ∈ Subgroup.closure (inertiaElementsOver k {p | p ∣ M2}), Chi σ (M1 * M2) a
def ConjugateToFrobeniusPower : Prop := ∀ (k : Type) [Field k] [NumberField k] (W U : Subgroup (AbsGaloisGroup₂ k)), U.Normal →
  IsOpen (U : Set (AbsGaloisGroup₂ k)) → U ≤ W → ∀ g ∈ W, ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (j : Kb k →+* PadicAlgCl p),
  ∃ σ ∈ W, N < p ∧ actsAsResiduePow p j σ ∧ ∃ τ ∈ W, ∃ n : ℤ, g⁻¹ * (τ * σ ^ n * τ⁻¹) ∈ U
def GoodnessStatement : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ R : Finset ℕ, ∀ (S : Finset ℕ) (W : Subgroup (AbsGaloisGroup₂ k)),
  R ⊆ S → IsOpen (W : Set (AbsGaloisGroup₂ k)) → inertiaElementsOver k {p | p ∉ S} ⊆ W → ∃ d0 : ℕ, d0 ≠ 0 ∧
  ∀ (T : Finset ℕ) (N : ℕ), ∃ (p : ℕ) (_ : Fact p.Prime) (j : Kb k →+* PadicAlgCl p), ∃ σ ∈ W, ∃ d m : ℕ,
    N < p ∧ actsAsResiduePow p j σ ∧ d ∣ d0 ∧ p = d * m + 1 ∧ ∀ s ∈ S ∪ T, s.Prime → ¬ s ∣ m

end AbsoluteGrothendieck.FrobeniusInertiaGalois
