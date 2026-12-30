import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain
open Z.K (Af idem)
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]

variable (F) in
def ov (S : Set (Pl k)) : Set (Pl F) := HeightOneSpectrum.under (𝓞 k) ⁻¹' S

variable (k) in
abbrev res (τ : F →+* ℂ) : k →+* ℂ := τ.comp (algebraMap k F)

def scaledAdelicCoordinates (β : Module.Basis n k F) (b : (Af k)ˣ) : F →+ n → Af k :=
  .mk' (fun x i => b.val * algebraMap k _ (β.repr x i)) fun _ _ => by funext i; simp [mul_add]

def cd (β : Module.Basis n k F) (b : (Af k)ˣ) (P : Set (Pl k)) (z : F × F) (i : n) : Af k :=
  idem Pᶜ * scaledAdelicCoordinates β b⁻¹ z.1 i + idem P * scaledAdelicCoordinates β.traceDual b z.2 i

def nrm (V : Set (Pl F)) (γ : F) : ℂ := ∏ᶠ v ∈ V, (v.asIdeal.absNorm : ℂ) ^ ord v γ

end ArtinSoluble.C.Zeta.Flip.ThetaClass
