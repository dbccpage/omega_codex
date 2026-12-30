import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ProperOrbitMap
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def SplitOrbitRightCoordinatesBounded : Prop := ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 1 ≤ r → r ≤ j → j < n →
  ∀ a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K, IsUnit a₁.det → IsUnit a₂.det → ∀ R : ℝ, ∃ R' : ℝ,
  ∀ (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))),
    (∀ i c, ‖((Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * a₁))⁻¹ *
      Q.sX n r (Q.shiftedIndicatorMatrix n r j) * (Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n a₂)) i c‖ ≤ R) →
    ∀ t, ‖p.2.2.2.1 t‖ ≤ R'
def XOrbBddY2 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitRightCoordinatesBounded (F := F) (k := k)
def XOrbBdd2 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitRightCoordinatesBounded (F := F) (k := k) → OrbBddSt (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
