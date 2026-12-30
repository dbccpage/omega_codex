import Gln.ArtinConjecture.GaloisFields.LFunctions.KatzComparison.LocalAnalyticSteps
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Form
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.KatzComparisonSteps
open ArtinSoluble ArtinSoluble.Z ArtinGalois.AutZ Filter

variable {p : ℕ} [Fact p.Prime]

def emb (π : ArtinSoluble.Z.Form) (g : GQ) : π.K →+* ℂ := Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π.K Qb))

def EulMatch (ι : ℂ →+* ℂ_[p]) (L : LL) (π' : ArtinSoluble.Z.Form) (Pi : ArtinGalois.AutZ.Form π'.K) (ξ : HeckeCharacter₂ π'.K) : Prop :=
  ∀ᶠ v in almostAll, π'.H ι v = (ArtinGalois.AutZ.euler L Pi ξ (π'.pl v)).map ι

def WtMatch (π' : ArtinSoluble.Z.Form) (Pi : ArtinGalois.AutZ.Form π'.K) (wt : (π'.K →+* ℂ) → ℤ) : Prop :=
  ∀ e : π'.K →+* ℂ, π'.weights e = Finset.univ.image fun i => Pi.k e i + wt e

def TwistedValueComparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (L : LL) (π' : ArtinSoluble.Z.Form) (Pi : ArtinGalois.AutZ.Form π'.K) (ξ : HeckeCharacter₂ π'.K)
    (wt : (π'.K →+* ℂ) → ℤ) (Φ : Set GQ) (Ω : GQ → ℂ_[p]) (S T : Set QPlace) (Φ' : Set (π'.K →+* ℂ))
    (Ω' : (π'.K →+* ℂ) → ℂ_[p]) (S' T' : Finset (RamanujanSelberg.Pl π'.K)),
    EulMatch ι L π' Pi ξ → WtMatch π' Pi wt →
    (∀ g : GQ, (emb π' g ∈ Φ' ↔ g ∈ Φ) ∧ Ω' (emb π' g) = Ω g) →
    (∀ w, w ∈ S' ↔ ∃ v ∈ S, π'.pl v = w) → (∀ w, w ∈ T' ↔ ∃ v ∈ T, π'.pl v = w) → T ⊆ S →
    π'.IsBracket S T (π'.bracket S T) →
    π'.Val ι Φ Ω S T = ArtinGalois.AutZ.val ι L Φ' Ω' S' T' Pi ξ wt

end ArtinGalois.KatzComparisonSteps
