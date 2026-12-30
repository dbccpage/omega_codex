import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Group02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part03

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open scoped PadicComplex
def VarietyOfPlaneOverNumberField : Prop := ∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (K : Subfield (PadicAlgCl p)) [NumberField K] [NumberField.IsTotallyReal K] r (κ : ℂ ≃+* PadicAlgCl p)
  (F : IntermediateField ℚ HilbertEigenformVarieties.Qb) [NumberField F] (s : HilbertEigenformVarieties.ComplexAutomorphismsOver F → PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (e : HilbertEigenformVarieties.Qb →+* ℂ_[p]), p ≠ 2 → Odd (Module.finrank ℚ K) → 1 < Module.finrank ℚ K →
  (∀ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ y ∈ K, ‖g y‖ = ‖y‖) → Rq (K := K) r → Pc r → Ht r → (∀ σ x, s σ (κ x) = κ (σ x)) → (∀ x, e x = algebraMap _ _ (κ x)) →
  (∀ g : Gp p, (∀ y ∈ K, g y = y) → ∀ x ∈ F, g (κ x) = κ x) → ∃ (E : _) (g : ℕ) (A : HilbertEigenformVarieties.To F g) (ι : _) (j : _), A.IsAlgebraicAction ∧ A.HasRealMultiplication E ι ∧ A.IsPlaneActionOfEmbedding ι j (fun σ => (r (s σ)).map (algebraMap _ ℂ_[p])) ∧
    HilbertEigenformVarieties.InertiaFixesTwoPowerTorsion e A ∧ ∀ (j₂ : HilbertEigenformVarieties.IntegersInComplex E →+* ℂ_[2]) r₂, A.IsPlaneActionOfEmbedding ι j₂ r₂ → HilbertEigenformVarieties.NoLineStableUnder r₂ (HilbertEigenformVarieties.AutomorphismCondition₂ e)
def OfM : Prop := HilbertEigenformVarieties.PlaneDeterminedByOnePlace → VarietyOfPlaneOverNumberField → LG0
end ProPGrothendieck.GrothendieckReductions
