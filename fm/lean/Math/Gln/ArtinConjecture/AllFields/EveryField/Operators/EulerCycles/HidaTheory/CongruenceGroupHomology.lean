import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.Main
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [Field K] [NumberField K] [CommRing R] [IsNoetherianRing R] (X : Side p K)

theorem finite_arith {J : Subgroup (GA K N)} (op : IsOpen (J : Set (GA K N))) (le : J ≤ cong p K N) {𝒮 : Submodule R (GA K N → R)}
    (left : ∀ f ∈ 𝒮, ∀ g, (fun a => f (g * a)) ∈ 𝒮) (cut : ∀ f ∈ 𝒮, (J : Set (GA K N)).indicator f ∈ 𝒮) (cpt : ∀ f ∈ 𝒮, HasCompactSupport f)
    (fg : (𝒮.map (LinearMap.funLeft R R (Subtype.val : J → _))).FG) (n : ℤ) :
    ∃ L : Submodule R (X.sys 𝒮 ∅).Ch, L.FG ∧ ∀ z ∈ DifferentialGrading.X n, d z = 0 → ∃ y, z - d y ∈ L :=
  open Lc BorelIwasawa in Sh.HomologyFiniteGeneration.finite_arith X op (isCompact_cong.of_isClosed_subset (J.isClosed_of_isOpen op) le) left cut fg cpt n

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
