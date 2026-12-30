import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def SplitSectionChangeOfVariables : Prop := ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → r < j → j + r ≤ n →
  ∀ (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (x : (Fin r → Q.x.K) × (Fin r → Q.x.K)),
  ∃ T : (((Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))) × ((Fin r → Q.x.K) × (Fin r → Q.x.K))) ≃ᵐ ((Fin ((j - 1) - r) × Fin r → Q.x.K) × ((QL.TYd n r (j - 1) → Q.x.K) × (((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) × ((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))))),
    MeasurePreserving T ((Q.FactoredOrbitalMeasure n r j).prod ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)))
      (Q.FactoredOrbitalMeasure n r (j - 1)) ∧
    ∀ q ζ, Φ ((lowerUnipotentRow n r j x.1)⁻¹ * ((Q.factoredUnipotentSection n r (j - 1) (T (q, ζ)).1 (T (q, ζ)).2.1 (T (q, ζ)).2.2.1.1 (T (q, ζ)).2.2.1.2)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          Q.factoredUnipotentSection n r (j - 1) 0 0 (T (q, ζ)).2.2.2.1 (T (q, ζ)).2.2.2.2) * lowerUnipotentRow n r j x.2) *
        conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) (T (q, ζ)).1 (T (q, ζ)).2.1 (T (q, ζ)).2.2.1.1 (T (q, ζ)).2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 (T (q, ζ)).2.2.2.1 (T (q, ζ)).2.2.2.2) =
      (Q.D.ψ (-(∑ i, x.1 i * ζ.1 i) + ∑ i, x.2 i * ζ.2 i) : ℂ) *
        (Φ ((upperUnipotentColumn n r j ζ.1)⁻¹ * ((Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) * Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2) * upperUnipotentColumn n r j ζ.2) *
          conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2))

def SplitChangeOfVariablesAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitSectionChangeOfVariables (F := F) (k := k)
def SplitStepZeroOfChangeOfVariables : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitSectionChangeOfVariables (F := F) (k := k) → SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) →
  SplitFactoredStepZero (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
