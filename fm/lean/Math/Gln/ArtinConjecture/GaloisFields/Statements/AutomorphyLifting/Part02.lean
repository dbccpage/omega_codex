import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part01
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
namespace ArtinGalois.AutomorphyLiftingGlobalData
def UnrRepEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (m f : ℕ) (H : Subgroup (Γ p)) (γ : Γ p) (A : GL (Fin m) (PadicAlgClosure p)),
  IsOpen (H : Set (Γ p)) → PeriodModule.RDx H f → γ ∈ H → PadicHodge.Deg γ 0 f → (∀ α, A.val.charpoly.IsRoot α → ‖α‖ = 1) →
  ∃ ρ : LocalGaloisMatrixFunction p m, PadicHodge.IsRepL H ρ ∧ (∀ g ∈ H, PadicHodge.Deg g 0 0 → ρ g = 1) ∧ ρ γ = A
def FrobeniusPeriodicElements₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (f : ℕ) (x : PadicHodge.Z.TT p), 0 < f →
  (PadicHodge.algClosureTensorMap PadicHodge.Z.φT)^[f] x = x → (∀ i, (PadicHodge.algClosureTensorMap PadicHodge.Z.φT)^[i] x ∈ PadicHodge.Z.F0 p) →
  ∀ g : Γ p, PadicHodge.Deg g 0 0 → PadicHodge.algClosureTensorMap (PadicHodge.W.σT ℤ_[p] g) x = x
def J_cnt : Prop := UnrRepEx → FrobeniusPeriodicElements₂ → SlCount
end ArtinGalois.AutomorphyLiftingGlobalData
