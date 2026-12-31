import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.TableExistence
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.AlgebraicOverRational
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.RegularFunctionsConstant
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOnePlace.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOnePlace.SinglePole

noncomputable section

namespace PadicSections.G.RationalPlaceTable

open PadicSections.B PadicSections.V

theorem nonempty_table_of_place_deg_one {L FL : Type} [Field L] [CharZero L] [Field FL] [Algebra L FL]
    (hF : IsFunField L FL) (P : HPlace L FL) (hP1 : P.deg = 1) : Nonempty (IntegralClosureTable L FL) := by
  obtain ⟨t, ht, hdisc⟩ := exists_uniformizer_of_deg_one hF P hP1
  obtain ⟨x, hxA, hxP⟩ := exists_single_pole_of_deg_one hF P hP1
  have ht0 : P.1.valuation t ≠ 0 := B.Voc_unif_ne_zero P ht
  have hx0 : x ≠ 0 := fun h => hxP (h ▸ P.1.zero_mem)
  obtain ⟨k, hk⟩ := hdisc x hx0
  have hk0 : k < 0 := by
    by_contra hc
    apply hxP
    rw [← P.1.valuation_le_one_iff, hk, ← zpow_zero (P.1.valuation t)]
    exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ ht0 ht.1).2 (not_lt.1 hc)
  have hxT : Transcendental L x := by
    intro halg
    obtain ⟨c, rfl⟩ := hF.2.2 _ halg
    exact hxP (P.2.1 c)
  let C : SinglePoleData L FL :=
    { P := P
      t := t
      x := x
      m := (-k).toNat - 1
      t0 := ht0
      t1 := ht.1
      disc := hdisc
      res := fun z hz => PadicSections.K.exists_const_congr_of_mem_place P hP1 hz
      const := regularEverywhereConstant_holds.{0} L FL hF
      xA := hxA
      vx := by rw [hk]; congr 1; omega
      frac := exists_mul_mem_regularAwayFromPlace P hxA (algebraicOverTranscendental_holds.{0} L FL hF x hxT) }
  exact ⟨C.tab⟩

end PadicSections.G.RationalPlaceTable
