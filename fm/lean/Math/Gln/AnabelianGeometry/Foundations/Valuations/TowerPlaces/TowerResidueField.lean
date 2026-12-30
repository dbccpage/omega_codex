import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.AlgebraicResidues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem tower_place_residueField_eq_const {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hL : IsFunField k L) {l : ℕ} {S : Set (HPlace k L)} (V : towerPlace k L A l S)
    {v : twT k L A l S} (hv : v ∈ V.1) :
    ∃ c : k, V.1.valuation (v - algebraMap L _ (algebraMap k L c)) < 1 := by
  have hG : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  have hne : V.1.comap (algebraMap L (twT k L A l S)) ≠ ⊤ :=
    PadicSections.H.LNormA_comap_ne_top V.1 V.2.1
  let V0 : HPlace k L := ⟨V.1.comap (algebraMap L (twT k L A l S)), fun c => V.2.2 c, hne⟩
  refine towersResA_main V.1 (fun c => V.2.2 c) (fun x hx => ?_) v
    (Algebra.IsAlgebraic.isAlgebraic v) hv
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hL V0 (a := x) ((V.1.valuation_le_one_iff _).1 hx)
  refine ⟨c, ?_⟩
  rw [← map_sub, valuation_map_lt_one_iff_of_comap_eq₃ (algebraMap L (twT k L A l S)) rfl]
  exact hc

end G
end PadicSections
