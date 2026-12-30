import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ExactLocalFactors
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
set_option autoImplicit false
open NumberField Filter ArtinSoluble ArtinSoluble.Z
noncomputable section
namespace ArtinGalois.ZZ
def DualLoc : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (F : Type) [Field F] [NumberField F] n (ρ ρ' : AutomorphicRepresentation.Rep F n) (φ φ' : AutomorphicRepresentation.Fam F n),
  ρ.Cuspidal → ρ'.Cuspidal → ρ.Unitary → ρ'.Unitary → ρ.Rec r φ → ρ'.Rec r φ' →
  (∀ᶠ v in cofinite, ∃ b, ρ.HasSatakeParameters v b ∧ ρ'.HasSatakeParameters v (b.map (·⁻¹))) → ∀ v, (φ.fin v).IsDual (φ'.fin v)
def DualLocN : Prop := Lent → DualLoc
def EpsDual : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) n (σ : LocalCorrespondence.Irr x n) (V' : LocalCorrespondence.WD x n) ω Φ, 0 < n →
  σ.Generic → (r x n σ).IsDual V' → σ.IsCentralCharacter ω → LocalCorrespondence.LF.deg Φ = -1 →
  ∀ s, (r x n σ).eps ε Φ D.ψ s * V'.eps ε Φ D.ψ (1 - s) = ω (-1)
def EpsDualN : Prop := Lent → ArtinGalois.Z.GodementJacquetGeneric → EpsDual
def GenLoc : Prop := ∀ (F : Type) [Field F] [NumberField F] n (ρ : AutomorphicRepresentation.Rep F n) v (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n), ρ.Cuspidal →
  ρ.Loc v σ.π → σ.Generic
def GenLocN : Prop := Lent → GenLoc
def Extra : Prop := Lent ∧ FinitePartCuspidalRealisation ∧ Link ∧ ArtinGalois.DeligneLocalConstants.Loc ∧ EpsDual ∧ DualLoc ∧ GenLoc
def FunctionalEquationOfExtra : Prop := Extra → FunctionalEquationOfLink
def LocWellM : Prop := Extra → LocWellN
def AvatarLocalOfExtra : Prop := Extra → AvatarLocalOfLink
def TwistExistsOfExtra : Prop := Extra → TwistExistsOfLink
def LamExM : Prop := Extra → LamExN
def CoprimalityOfExtra : Prop := Extra → CoprimalityOfLink
def ExactM : Prop := Extra → ExactN
def ZfM : Prop := Extra → ZfN
def ZgM : Prop := Extra → ZgN
end ArtinGalois.ZZ
