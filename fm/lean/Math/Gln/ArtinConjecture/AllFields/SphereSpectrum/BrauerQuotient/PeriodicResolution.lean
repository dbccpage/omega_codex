import Mathlib
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient

def alt {M : Type} [AddCommGroup M] (p n : ℕ) (x : ℕ → M) : M := if Even n then x 1 - x 0 else ∑ j ∈ Finset.range p, x j

end ArtinAllFields.SphereSpectrum.BrauerQuotient
