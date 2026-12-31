import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
noncomputable section
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {𝒢 ι : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] {R : Subring ℂ_[p]}

variable (p 𝒢) in
abbrev Char : Type := 𝒢 →ₜ* (PadicAlgCl p)ˣ

def Char.toC (χ : Char p 𝒢) : 𝒢 →* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).toMonoidHom.comp ((Units.coeHom _).comp χ.toMonoidHom)

open Classical in
def Char.on {K : Type} [NormedField K] (χ : Char p 𝒢) (art : Kˣ →ₜ* 𝒢) : K →*₀ ℂ_[p] :=
  (WithZero.lift' (χ.toC.comp art.toMonoidHom)).comp (WithZero.withZeroUnitsEquiv (G := K)).symm.toMonoidWithZeroHom

def Char.val (χ : Char p 𝒢) : Iwasawa R 𝒢 →+* ℂ_[p] :=
  @Classical.epsilon _ ⟨R.subtype.comp (Iwasawa.aug R 𝒢).toRingHom⟩ fun F =>
    (∀ r : R, F (algebraMap R _ r) = r) ∧ (∀ g, F (Iwasawa.of R g) = χ.toC g) ∧ ∀ θ, ‖F θ‖ ≤ 1

variable (𝒢 R) in
def iwasawaFunctionRing₂ : Subring (Char p 𝒢 → ℂ_[p]) := (Pi.ringHom fun χ : Char p 𝒢 => χ.val (R := R)).range

variable (R) in
def IsFam (α : Char p 𝒢 → M p ι) : Prop := ∀ a, (fun χ => α χ a) ∈ iwasawaFunctionRing₂ 𝒢 R

end ArtinSoluble.C.Rec
