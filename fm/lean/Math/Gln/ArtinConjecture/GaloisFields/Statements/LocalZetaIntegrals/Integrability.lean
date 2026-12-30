import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.AbsoluteConvergence
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z
noncomputable section
namespace ArtinGalois.LocalZetaUnfolding
def CompanionIntegrable : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) f m (Φ : Fn x n) (M : x.G n), 2 ≤ n → IsElementaryFunction D f m Φ →
  Integrable (fun c => Φ (cm c * M.val)) (Measure.pi fun _ => D.dx)
def CoreOfCompanionIntegrable : Prop := CompanionIntegrable → ElementaryZetaIdentity → CoreOfDualAbsoluteConvergence
end ArtinGalois.LocalZetaUnfolding
