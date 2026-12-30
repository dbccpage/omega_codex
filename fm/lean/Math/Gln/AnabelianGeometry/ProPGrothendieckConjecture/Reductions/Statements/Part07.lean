import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part01

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open scoped PadicComplex
def Tq {p : ℕ} [Fact p.Prime] {K : Subfield (PadicAlgCl p)} (r : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) → Matrix (Fin 2) (Fin 2) ℂ_[p]) (h : Prop) : Prop :=
  ∀ (κ : ℂ ≃+* PadicAlgCl p) (F : IntermediateField ℚ HilbertEigenformVarieties.Qb) [NumberField F] (s : HilbertEigenformVarieties.ComplexAutomorphismsOver F → PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (e : HilbertEigenformVarieties.Qb →+* ℂ_[p]),
    (∀ σ x, s σ (κ x) = κ (σ x)) → (∀ x, e x = algebraMap _ _ (κ x)) → (∀ x, x ∈ F ↔ κ x ∈ K) → ∃ (E : _) (g : ℕ) (A : HilbertEigenformVarieties.To F g) (ι : _) (j : _),
      A.IsAlgebraicAction ∧ A.HasRealMultiplication E ι ∧ A.IsPlaneActionOfEmbedding ι j (r ∘ s) ∧ HilbertEigenformVarieties.InertiaFixesTwoPowerTorsion e A ∧ (h → ∀ (j₂ : HilbertEigenformVarieties.IntegersInComplex E →+* ℂ_[2]) r₂, A.IsPlaneActionOfEmbedding ι j₂ r₂ → HilbertEigenformVarieties.NoLineStableUnder r₂ (HilbertEigenformVarieties.AutomorphismCondition₂ e))
def LC : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Subfield (PadicAlgCl p)) [NumberField K] r r', p ≠ 2 → Tq (K := K) r True → Tq (K := K) r' False →
  (∀ σ, (r σ).det = algebraMap ℚ_[p] _ (cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) ∧ (r' σ).det = (r σ).det) →
  (∀ c : Finset (PadicAlgCl p), HilbertEigenformVarieties.NoLineStableUnder r (fun σ => ∀ y ∈ c, σ y = y) ∧ HilbertEigenformVarieties.NoLineStableUnder r' fun σ => ∀ y ∈ c, σ y = y) → (∀ σ, (∀ y, ‖σ y‖ = ‖y‖) → r' σ = r σ) →
  ∃ (c : Finset (PadicAlgCl p)) (X : _), IsUnit X ∧ ∀ σ, (∀ y ∈ c, σ y = y) → r' σ * X = X * r σ
end ProPGrothendieck.GrothendieckReductions
