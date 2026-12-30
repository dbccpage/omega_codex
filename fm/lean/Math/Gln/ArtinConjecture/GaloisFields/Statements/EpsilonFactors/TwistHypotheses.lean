import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Unramified
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs
open DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered

def LocSMO : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∀ (F : Type) [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) (t : ℝ), Sph f.φ → Sph g.φ → ArtinGalois.AutomorphicAnalyticInputs.Tw f g t →
  ∀ (w : RamanujanSelberg.Pl F) (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) f.n) (V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) g.n), HasFiniteLocalParameter rr w f.φ V → HasFiniteLocalParameter rr w g.φ V' →
    LocalCorrespondence.WD.IsSum (fun _ : Fin 1 => V) (fun _ => (t : ℂ) * I) V'

def IsobaricComponentGeneric : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∀ (F : Type) [Field F] [NumberField F] (w : RamanujanSelberg.Pl F),
    (∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n, Loc w f.φ σ ∧ σ.Generic) ∧
    ∀ (S : RamanujanSelberg.RealIsobaricSum F), IsSum S → ∀ (m : ℕ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m), IsobaricHasFiniteParameter rr w S (rr _ m σ) → σ.Generic

def EpsilonConjTransport : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)),
  ∃ D' : LocalCorrespondence.Ms (LocalCorrespondence.lf (conjOf w)), ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∀ (r : ℕ) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsConjugateTransport₂ σb σ₂ →
    (σb.Generic → σ₂.Generic) ∧ ∀ (Φ : (LocalCorrespondence.lf w).W) (Φ' : (LocalCorrespondence.lf (conjOf w)).W), LocalCorrespondence.LF.deg Φ = -1 →
      LocalCorrespondence.LF.deg Φ' = -1 → ∀ s : ℂ, (rr _ r σ₂).eps ε Φ D.ψ s = (rr _ r σb).eps ε Φ' D'.ψ s

def EpsTw2 : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆ → LocSMO → IsobaricComponentGeneric → EpsilonConjTransport → EpsTw
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs
