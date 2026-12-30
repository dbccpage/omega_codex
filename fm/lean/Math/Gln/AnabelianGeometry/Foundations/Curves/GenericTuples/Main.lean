import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.TupleOfGenericClass
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Existence
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.PointFieldTower
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem genericClasses_of_genericTuples (hXt : PlaceDivisorEleventhStatement) (hJ8 : J8) (hJR : CurveWithFormFifthStatement) (hJ8L : J8L) (hAv : PlaceDivisorSixthStatement) (hGn : PlaceDivisorTowerClause)
    (hGv : GenericValuesStatement) (hJ5 : J5) (hPc : GaloisActionFirstClause) (hPv : PlaceDivisorSecondStatement) (hAc : PlaceDivisorThirdStatement) : GenericClassesOfGenericTuples := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L hL X hX
  exact ⟨exists_generic_tuple_of_generic_class hGn hGv hJ5 (Jp_of_Cf laurentExpansion_Cf_holds) hPv hp hU C hC L hL X hX,
    fun ⟨P, hP, hXP⟩ => generic_class_of_generic_tuple hXt hJ8 hJR hJ8L hAv hGn hGv hJ5 hPc hPv hAc hp hU C hC L hL
      X P hP hXP⟩

theorem genericTuples_of (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) (hAc : PlaceDivisorThirdStatement) (hGv : GenericValuesStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) (hJ8 : J8)
    (hJ8L : J8L) (hXt : PlaceDivisorEleventhStatement) (hJ5 : J5) (hJR : CurveWithFormFifthStatement) : J6 :=
  genericTuples_of_clauses (exists_genericTuple hGn hGv)
    (genericClasses_of_genericTuples hXt hJ8 hJR hJ8L hAv hGn hGv hJ5 hPc hPv hAc)
    (genericTuple_specializes hXt hJ8 hJR) (genericTuples_conjugate hXt hGn hGv)

end PadicSections.G.ThetaVarieties
