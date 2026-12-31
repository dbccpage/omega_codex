import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Cen2

def SatCen : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (φ : RamanujanSelberg.G k n → ℂ) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ) (w : RamanujanSelberg.Pl k)
  (a : Multiset ℂ), (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = ω z * φ g) → φ ≠ 0 → RamanujanSelberg.Sat w φ a →
    (∀ ϖ, RamanujanSelberg.Unif w ϖ → ω (finitePlaceIdele w ϖ) = a.prod) ∧ ∀ x : (w.adicCompletion k)ˣ, ‖(x : w.adicCompletion k)‖ = 1 → ω (finitePlaceIdele w x) = 1

def InertConjugationIsLocal : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (Q : QL g.G), ArtinGalois.PW.conjOf Q.w = Q.w →
  ∀ x : RamanujanSelberg.Ad k, (g.c x).2 Q.w = Q.σ (x.2 Q.w)

def GrpDet : Prop := ∀ (n : ℕ) (sp : Prop) (x : grp n sp), x.val.val.det = 1

def SmoothS : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  Tw.Member e t f → ∀ w ∈ Tw.S, ∃ φ', ArtinGalois.FieldTowers.InSpan f.φ φ' ∧ φ' ≠ 0 ∧ IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h}
end ArtinGalois.AutomorphicHeckeAnalysis
