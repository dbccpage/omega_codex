import Gln.AnabelianGeometry.Foundations.FieldTheory.TransportOfStructure.Conjugation

namespace PadicSections
namespace G

section GaloisPropertyTransport
variable {E A A' : Type} [Field E] [Field A] [Field A'] [Algebra E A] [Algebra E A']
variable (φ : A ≃ₐ[E] A')

theorem isFrobeniusPeriodicConstant_map_iff (p : ℕ) (a : A) : IsFrobeniusPeriodicConstant p A' (φ a) ↔ IsFrobeniusPeriodicConstant p A a := by
  unfold IsFrobeniusPeriodicConstant
  simp only [← map_pow, φ.injective.eq_iff]

theorem conjByFieldIso_mem_geometricGroup_iff (p : ℕ) (g : GaloisClosureAutGroup E A) :
    ConjByFieldIso φ g ∈ GeometricAutSubgroup p E A' ↔ g ∈ GeometricAutSubgroup p E A := by
  show (∀ a' : A', IsFrobeniusPeriodicConstant p A' a' → ConjByFieldIso φ g a' = a') ↔ ∀ a : A, IsFrobeniusPeriodicConstant p A a → g a = a
  constructor
  · intro h a ha
    have := h (φ a) ((isFrobeniusPeriodicConstant_map_iff φ p a).mpr ha)
    rw [conjByFieldIso_app] at this
    exact φ.injective this
  · intro h a' ha'
    obtain ⟨a, rfl⟩ := φ.surjective a'
    rw [conjByFieldIso_app, h a ((isFrobeniusPeriodicConstant_map_iff φ p a).mp ha')]

theorem valuationSubringImage_conjByFieldIso (g : GaloisClosureAutGroup E A) (W : ValuationSubring A) :
    ValuationSubringImage (ConjByFieldIso φ g) (ValuationSubringImageUnderIso φ W) = ValuationSubringImageUnderIso φ (ValuationSubringImage g W) := by
  ext a'
  obtain ⟨a, rfl⟩ := φ.surjective a'
  rw [valuationSubringImageUnderIso_mem]
  simp only [ValuationSubringImage, ValuationSubring.mem_comap]
  show (ConjByFieldIso φ g).symm (φ a) ∈ ValuationSubringImageUnderIso φ W ↔ g.symm a ∈ W
  rw [conjByFieldIso_symm_app, valuationSubringImageUnderIso_mem]

theorem fixesValuationSubring_conjByFieldIso_iff (g : GaloisClosureAutGroup E A) (W : ValuationSubring A) :
    FixesValuationSubring (ConjByFieldIso φ g) (ValuationSubringImageUnderIso φ W) ↔ FixesValuationSubring g W := by
  unfold FixesValuationSubring
  rw [valuationSubringImage_conjByFieldIso, valuationSubringImageUnderIso_inj]

theorem isInertiaElement_conjByFieldIso_iff (g : GaloisClosureAutGroup E A) (W : ValuationSubring A) :
    IsInertiaElement (ConjByFieldIso φ g) (ValuationSubringImageUnderIso φ W) ↔ IsInertiaElement g W := by
  unfold IsInertiaElement
  rw [fixesValuationSubring_conjByFieldIso_iff]
  apply and_congr Iff.rfl
  constructor
  · intro h a ha
    have := h (φ a) ((valuationSubringImageUnderIso_mem φ W a).mpr ha)
    rwa [conjByFieldIso_app, ← map_sub, valuationSubringImageUnderIso_lt_one] at this
  · intro h a' ha'
    obtain ⟨a, rfl⟩ := φ.surjective a'
    rw [conjByFieldIso_app, ← map_sub, valuationSubringImageUnderIso_lt_one]
    exact h a ((valuationSubringImageUnderIso_mem φ W a).mp ha')

theorem proPrime_conjByFieldIso_iff (r : ℕ) (g : GaloisClosureAutGroup E A) : IsProPrimeElement r (ConjByFieldIso φ g) ↔ IsProPrimeElement r g := by
  unfold IsProPrimeElement
  constructor
  · intro h a
    obtain ⟨n, hn⟩ := h (φ a)
    exact ⟨n, φ.injective (by rw [← conjByFieldIso_pow_app]; exact hn)⟩
  · intro h a'
    obtain ⟨a, rfl⟩ := φ.surjective a'
    obtain ⟨n, hn⟩ := h a
    exact ⟨n, by rw [conjByFieldIso_pow_app, hn]⟩

theorem powerRelation_conjByFieldIso_iff (r : ℕ) [Fact r.Prime] (x y : GaloisClosureAutGroup E A) (c : ℤ_[r]) :
    IsConjugateAdicPower r (ConjByFieldIso φ x) (ConjByFieldIso φ y) c ↔ IsConjugateAdicPower r x y c := by
  unfold IsConjugateAdicPower
  have hs : ∀ b : A, (ConjByFieldIso φ y).symm (φ b) = φ (y.symm b) := conjByFieldIso_symm_app φ y
  have hc : ∀ b : A, (ConjByFieldIso φ y * ConjByFieldIso φ x * (ConjByFieldIso φ y)⁻¹) (φ b) =
      φ ((y * x * y⁻¹) b) := by
    intro b
    rw [← map_inv, ← map_mul, ← map_mul, conjByFieldIso_app]
  constructor
  · intro h N b h1 h2
    have := h N (φ b) (by rw [conjByFieldIso_pow_app, h1]) (by rw [hs, conjByFieldIso_pow_app, h2])
    rw [hc, conjByFieldIso_pow_app] at this
    exact φ.injective this
  · intro h N b' h1 h2
    obtain ⟨b, rfl⟩ := φ.surjective b'
    rw [conjByFieldIso_pow_app] at h1
    rw [hs, conjByFieldIso_pow_app] at h2
    rw [hc, conjByFieldIso_pow_app, h N b (φ.injective h1) (φ.injective h2)]

theorem isPadicPow_conjByFieldIso_iff (r : ℕ) [Fact r.Prime] (τ x : GaloisClosureAutGroup E A) (b : ℤ_[r]) :
    IsPadicPow E A' r (ConjByFieldIso φ τ) (ConjByFieldIso φ x) b ↔ IsPadicPow E A r τ x b := by
  unfold IsPadicPow
  constructor
  · intro h N a ha
    have := h N (φ a) (by rw [conjByFieldIso_pow_app, ha])
    rw [conjByFieldIso_app, conjByFieldIso_pow_app] at this
    exact φ.injective this
  · intro h N a' ha
    obtain ⟨a, rfl⟩ := φ.surjective a'
    rw [conjByFieldIso_pow_app] at ha
    rw [conjByFieldIso_app, conjByFieldIso_pow_app, h N a (φ.injective ha)]

end GaloisPropertyTransport

end G
end PadicSections
