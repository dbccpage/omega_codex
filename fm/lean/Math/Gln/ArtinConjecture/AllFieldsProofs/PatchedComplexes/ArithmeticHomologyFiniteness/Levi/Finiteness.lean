import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Levi.AdaptedBasis
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Levi.AdaptedQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finHom_levi {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} (lev : IsLev p S)
    {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) (g : GA K N)
    {Q : Type} [Group Q] (f : lvl X S J (flagStabilizer σ) g →* Q) (su : Function.Surjective f)
    (ker : f.ker = (flagUnipotentRadical σ).comap ((flagStabilizer σ).subtype.comp (lvl X S J (flagStabilizer σ) g).subtype)) : FinHom R Q := by
  obtain ⟨g0, b, A1, A2, A3⟩ := ParabolicLevi.exists_adapted ch
  exact ParabolicLevi.finHom_levi_of_adapted X h g f su ker g0 b A1 A2 A3

end ArtinAllFieldsProofs.NeatLevelResolution
