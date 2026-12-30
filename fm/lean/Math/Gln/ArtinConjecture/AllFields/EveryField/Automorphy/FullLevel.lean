import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PowerSeriesLift.Existence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.Main
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n j : ℕ} {y : Arc p n} {A : D.Cls}

theorem exists_coeff_congruent_of_fullLevel (hN : ¬ p ∣ n + 1) (S : A.Level) (full : Full n D S.1.set) (hj : 2 ≤ j)
    (hy : IsFirstOrderSurjectiveSolution D (pPlaces p) (j + 1) (.span {PowerSeries.X ^ (j + 1)}) y) :
    ∃ y' : Arc p n, IsFirstOrderSurjectiveSolution D S.1.set j ⊥ y' ∧ ∀ g ∈ D.k, ∀ m < j, (y' g).map (PowerSeries.coeff m) = (y g).map (PowerSeries.coeff m) :=
  ArtinAllFieldsProofs.TruncatedPointLifting.exists_irreducibleBaseSolution_coeff_eq hN S.1.isLevel.pPlaces_subset full hj hy

theorem near_of_par (hN : ¬ p ∣ n + 1) {S₀ S : A.Level} (le : S₀ ≤ S) (full : Full n D S.1.set) (hj : 0 < j)
    {y : Fin ((n + 1) ^ 2 + 1) → Arc p n} (hy : ∀ i, IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ (y i)) (hi : Indep D y)
    {z : Sol D.K n (PadicAlgCl p)} (hz : IsParPt D S.1 z) : ∃ i, Near S.1 (y i) z :=
  ArtinAllFieldsProofs.CoefficientLiftEvaluation.near_main hN le full hj hy hi hz

end ArtinAllFields.EF.EveryFieldAutomorphy
