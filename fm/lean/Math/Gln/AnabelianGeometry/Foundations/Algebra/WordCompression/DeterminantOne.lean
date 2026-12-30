import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.UpperUnipotent
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.LowerUnipotent

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) =
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)

include hX hA hN1 hN hE in
theorem mem_gapWordCompressions_of_det_eq_one (hloc : IsLocalRing (BaseWittLevelRing X om (j + 1))) :
    ∀ a : Module.End (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j (List.replicate N (LetterBeta X h3))), LinearMap.det a = 1 → a ∈ GapWordCompressions X om hA j (List.replicate N (LetterBeta X h3)) hE (replicate_beta_mem_gapLetters X h3 N) := by
  haveI : Finite (BaseWittLevelRing X om (j + 1)) := finite_baseWittLevelRing X om hX.2.2.2.1 (j + 1)
  haveI := hloc
  obtain ⟨B, hB0, hB1, hBc, hB1', lineC, line1⟩ := exists_basis_wordImageLattice_on_lines X hX om h3 hA j N hN1 hN hE
  exact mem_of_det_eq_one_of_unipotent_mem B _ (upper_unipotent_mem_gapWordCompressions X hX om h3 hA j N hN1 hN hE B hB0 hB1 hBc hB1' lineC line1)
    (lower_unipotent_mem_gapWordCompressions X hX om h3 hA j N hN1 hN hE B hB0 hB1 hBc hB1' lineC line1)

end Hzk
end G
end PadicSections
