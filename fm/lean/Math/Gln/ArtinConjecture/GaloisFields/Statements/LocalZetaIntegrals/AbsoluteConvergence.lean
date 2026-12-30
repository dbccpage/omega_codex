import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.TorusShells
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z
open scoped Classical ENNReal
noncomputable section
namespace ArtinGalois.LocalZetaUnfolding
def EquivariantShellIdentity : Prop := HaarMeasureIwasawaFormula → Swap → ∀ (x : LF) (n : ℕ) (D : Ms x) (W : x.G n → ℂ) f m (Φ : Fn x n), 2 ≤ n → IsElementaryFunction D f m Φ →
  (∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g) → (∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) →
  ∀ (s : ℂ) (a : Fin n → ℤ), TorusShellTerm D W Φ s a = cst D n m * ((D.dk 1 Set.univ).toReal / vU D : ℝ) *
    ∫ z, (if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then itg D W f s z else 0) ∂D.dx.prod (Measure.pi fun _ => D.dx)
def DualZetaAbsoluteConvergence : Prop := ForAllElementaryFunctions fun x n _ D W _ _ Φ => ∃ c : ℝ, ∀ t : ℝ, c < t → iwasawaLintegral D (fun M : Matrix (Fin n) (Fin n) x.K =>
  ‖ev W M‖ₑ * ENNReal.ofReal (‖M.det‖ ^ ((n : ℝ) - t)) * ‖∫ c, psiL D c * Φ (cm c * M) ∂Measure.pi fun _ => D.dx‖ₑ) ≠ ∞
def ConvergenceOfShellIdentity : Prop := GrW → LocalCorrespondence.Checks → HaarMeasureIwasawaFormula → Swap → EquivariantShellIdentity → ElementaryIntegrable → DualZetaAbsoluteConvergence
def ElementaryIdentityOfEquivariant : Prop := EquivariantShellIdentity → ElementaryIntegrable → ElementaryDualZetaIdentity
def CoreOfDualAbsoluteConvergence : Prop := DualZetaAbsoluteConvergence → CoreOfElementaryZetaIdentities
end ArtinGalois.LocalZetaUnfolding
