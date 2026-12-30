import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KernelDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.AdelicCoordinates
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.Localization
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx Kron K
variable {p N n : ℕ} {E K R G J : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [CommRing R] [Group G]
  [MulSemiringAction G K] [SMulCommClass G E K] [Fintype J] [DecidableEq J] {P : Set (Pl E)} {χ : Eˣ →* R}

section
variable {c : List (LVx E J) → Set (J → Af E) → R} (h : (lin J P χ).IsCocycle n c) {U : Set (J → Af E)}
include h

theorem absKer_eqv (t : IsTest (punct P) U) (γ : GL J E) (s) : χ γ.det * absKer c (List.map (γ * ·) s) (mv P γ U) = absKer c s U := by
  have a (b) : Function.Semiconj (fun δ : GL J E => (δ, ends E J b)) (γ * ·) (actVx γ) := fun _ => Prod.ext rfl (ends_map ..)
  refine (congrArg _ (prism_semiconj (a false) (a true) _ s)).trans ?_
  rw [prism_mul]; exact prism_eq fun r _ => h.sym _ ⟨γ, rfl⟩ r U trivial t

end

end ArtinAllFields.SphereSpectrum.BrauerQuotient
