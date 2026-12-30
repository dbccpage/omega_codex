import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Shapiro.OrbitDecomposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem group_of_cosets {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} (lev : IsLev p S) {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J)
    (W : Rep.{0} R J) [Module.Finite R W] (H : Subgroup (GeneralLinearOver K N)) (T : Finset (GA K N))
    (cov : ∀ a : GA K N, ∃ g ∈ T, ∃ γ ∈ H, ∃ j ∈ J, ∃ u ∈ cong p K N, a = X.emb γ * g * j * part Sᶜ u)
    (fin : ∀ g ∈ T, FinHom R (lvl X S J H g)) (n : ℕ) :
    Module.Finite R (groupHomology (coefRep X S (typedJ S J W) H) n) :=
  ParabolicShapiro.main X W H h T cov fin n

end ArtinAllFieldsProofs.NeatLevelResolution
