import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part01

noncomputable section
open scoped Classical NumberField
open Matrix
namespace HilbertEigenformVarieties
def PlaneDeterminedByOnePlaceThree : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : Qb →+* ℂ_[p]) (F : IntermediateField ℚ Qb) [NumberField F]
  (g g' : ℕ) (A : To F g) (A' : To F g') K K' ι ι' (j : IntegersInComplex K →+* ℂ_[p]) (j' : IntegersInComplex K' →+* ℂ_[p]) r r',
  p ≠ 2 → A.IsAlgebraicAction → A'.IsAlgebraicAction → A.HasRealMultiplication K ι → A'.HasRealMultiplication K' ι' → A.IsPlaneActionOfEmbedding ι j r → A'.IsPlaneActionOfEmbedding ι' j' r' → (∀ σ, IsInDecompositionGroup e σ → r σ = r' σ) →
  (∀ σ, (r σ).det = algebraMap ℚ_[p] _ (cyclotomicCharacter ℂ p σ.toRingEquiv : ℤ_[p]) ∧ (r' σ).det = (r σ).det) →
  (∀ S, NoLineStableUnder r (Fix S ·.toRingEquiv) ∧ NoLineStableUnder r' (Fix S ·.toRingEquiv)) → InertiaFixesTwoPowerTorsion e A → InertiaFixesTwoPowerTorsion e A' →
  (∀ (j₂ : IntegersInComplex K →+* ℂ_[2]) r₂, A.IsPlaneActionOfEmbedding ι j₂ r₂ → NoLineStableUnder r₂ (IsInDecompositionGroup e)) →
  ∃ S, ∀ σ : ComplexAutomorphismsOver F, Fix S σ.toRingEquiv → r' σ = r σ
end HilbertEigenformVarieties
