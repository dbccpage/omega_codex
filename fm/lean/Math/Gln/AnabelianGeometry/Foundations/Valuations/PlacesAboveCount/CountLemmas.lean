import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Reduction

noncomputable section

namespace PadicSections
namespace G

def GeometricDecompositionIsInertia : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ ⊤ →
    ∀ g : HE.GK (RatFunc (ZMod p)), (∀ x ∈ HE.kz (F := ZMod p) p, g x = x) →
      HE.act g W = W → HE.InertAt g W

theorem exists_closure_aut_extending_embedding {K : Type} [Field K] (E : IntermediateField K (HE.Cl K))
    (L' : IntermediateField E (HE.Cl K)) (σ : L' →ₐ[E] HE.Cl K) :
    ∃ g : HE.GK K, (∀ x ∈ E, g x = x) ∧ ∀ y : L', g (y : HE.Cl K) = σ y := by
  have hAlgE : Algebra.IsAlgebraic E (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) E
  have hAlgebraicOfArchimedeanComponents : Algebra.IsAlgebraic L' (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := E) L'
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := E) (L := L') (M := HE.Cl K) (E := HE.Cl K) σ
  have hb : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
  refine ⟨(AlgEquiv.ofBijective φ hb).restrictScalars K, fun x hx => ?_, fun y => ?_⟩
  · show φ x = x
    have := φ.commutes ⟨x, hx⟩
    simpa using this
  · show φ y = σ y
    rw [← hφ]
    rfl

end G
end PadicSections
