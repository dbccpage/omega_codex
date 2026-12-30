import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseAndTower
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def ConstantGenericPlacesUnique : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    (∀ (V : HPlace k L) (P Q : HPlace A F), P.1.comap (algebraMap L F) = V.1 →
      Q.1.comap (algebraMap L F) = V.1 → P = Q) ∧
    ∀ P Q : HPlace A F,
      (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) →
      (∀ a : L, Q.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) → P = Q

theorem base_reduction_datum (hC : ConstantCurveGaussReduction) (hSO : RankOneOverPlace) (hRP : Api_RedPlace5G.{0})
    (hRPr : ReductionKeepsPrincipal.{0}) (hPt : ConstantGenericPlacesUnique) : BaseReductionDatum := by
  intro k L A F _ _ _ _ _ _ _ _ _ _ hb S z hS hz O _ hO hc G hG
  obtain ⟨hkc0, hLf, hAc, hLA, hkc, hli, hgen⟩ := hb
  have : IsAlgClosed k := hkc0
  have : IsAlgClosed A := hAc
  obtain ⟨hset, hkO, hres⟩ := hSO k L A hkc0 hLf hAc hLA O z hO
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨G0, hG0, hnd0, -, hxi, hQ⟩ := hC k A O hAc hset.2.1 hkO hres L hc hLf F hkc hli hgen
  obtain ⟨hA, hr⟩ := goodRed_unique hkc hgen hres hc G0 G hG0 hG
  have hnd : G.NoDefect := noDefect_of_red_eq G0 G hA hr hnd0
  have hRG := isClosedEquicharValuedField_iff_closedRankOne.mp hset
  have hRP' : G.DegreeOnePlaceReductionUnique := hRP A O F L hRG inferInstance G hnd
  have hall : AllDegOne A F := (CBaseT_base A F G.fun_F).2.2.2.2.2.1
  have hd := reduction_degreeZero_holds.{0} A O F L G hRP' hall
  have hp := hRPr A O F L hRG inferInstance G hnd hRP' hall
  obtain ⟨hP1, hP2⟩ := hPt k L A F ⟨hkc0, hLf, hAc, hLA, hkc, hli, hgen⟩
  let toR : HPlace k L → HPlace (IsLocalRing.ResidueField O) L := fun V =>
    ⟨V.1, fun b => by
      obtain ⟨c, hc0, rfl⟩ := hres b
      rw [hc]; exact V.2.1 c, V.2.2⟩
  have hred : ∀ P ∈ ConstantAndGenericPlaces k L A F S, ∃ V : HPlace k L, V ∈ insert z S ∧ G.RedAt P (toR V) ∧
      ((P.1.comap (algebraMap L F) = V.1 ∧ V ∈ S) ∨
        (V = z ∧ ∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1)) := by
    intro P hP
    rcases hP with ⟨V, hV, hPV⟩ | hPe
    · exact ⟨V, Set.mem_insert_of_mem _ hV,
        (redAt_iff_of_red_eq G0 G hA hr P (toR V)).1 (hQ P (toR V) hPV), Or.inl ⟨hPV, hV⟩⟩
    · refine ⟨z, Set.mem_insert _ _, (redAt_iff_of_red_eq G0 G hA hr P (toR z)).1
        (hxi (IsScalarTower.toAlgHom k L A) P hPe (toR z) hO.symm), Or.inr ⟨rfl, hPe⟩⟩
  refine ⟨⟨G, hnd, hRP', hd, hp, ?_, ?_⟩, rfl⟩
  · have hsub : ConstantAndGenericPlaces k L A F S ⊆ (⋃ V ∈ S, {P : HPlace A F | P.1.comap (algebraMap L F) = V.1}) ∪
        {P | ∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1} := by
      intro P hP
      rcases hP with ⟨V, hV, hPV⟩ | hPe
      · exact Or.inl (Set.mem_biUnion hV hPV)
      · exact Or.inr hPe
    refine Set.Finite.subset (Set.Finite.union (hS.biUnion fun V _ => ?_) ?_) hsub
    · exact Set.Subsingleton.finite fun P hP Q hQ => hP1 V P Q hP hQ
    · exact Set.Subsingleton.finite fun P hP Q hQ => hP2 P Q hP hQ
  · intro P hP Q hQ W hPW hQW
    obtain ⟨V, -, hPV, hV⟩ := hred P hP
    obtain ⟨V', -, hQV, hV'⟩ := hred Q hQ
    have e1 : toR V = W := (hRP' P (hall P)).2 _ _ hPV hPW
    have e2 : toR V' = W := (hRP' Q (hall Q)).2 _ _ hQV hQW
    have e0 : (toR V).1 = (toR V').1 := congrArg Subtype.val (e1.trans e2.symm)
    have e : V = V' := Subtype.ext e0
    subst e
    rcases hV with ⟨hPc, hVS⟩ | ⟨rfl, hPe⟩ <;> rcases hV' with ⟨hQc, hVS'⟩ | ⟨hVz, hQe⟩
    · exact hP1 V P Q hPc hQc
    · exact absurd (hVz ▸ hVS) hz
    · exact absurd hVS' hz
    · exact hP2 P Q hPe hQe

end G
end PadicSections
