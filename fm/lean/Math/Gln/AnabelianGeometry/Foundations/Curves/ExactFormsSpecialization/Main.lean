import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.JacobianReduction
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Shift
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.BaseDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Representative
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DistinctOrdersModP
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientRegular
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.SpanningFamilyExists
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part03
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.RootSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.GeneratorsAgree
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.Part03
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.Part04
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main

noncomputable section

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem ry_of_jacobianSpecialization_of_tensorTaylorMap (hAv : PlaceDivisorSixthStatement) (hRa : PlaceDivisorFifthStatement) (hJ6 : J6) (hJ5 : J5) (hPv : PlaceDivisorSecondStatement) (hRs : ResidueStatement) (hJR : CurveWithFormFifthStatement)
    (hCr : PlaceDivisorNinthStatement) (hGv : GenericValuesStatement) (hJ8 : J8) (hSp0 : RingHomExtendsToSpecialization) (hB3 : JacobianSpecializationKillsParameters) (hC1 : TensorTaylorMap) : NoExactFormProperty :=
  raynaudTheta_glue (cartierOperatorStatement_of_derivation derivationStatementTwo_holds)
    (noExactFormGenericClass_of_genericPoints (exists_nonspecialPointFamily hAv hRa) noExactFormClassInvariant_holds (genericClassRepresentative_holds hJ6 hJ5 hRa hPv)
      (jacobianNoExactFormGenericPoints_of_vanishing (exactFormPrimitiveBound_of_residue hRs)
        (jacobianExactFormVanishing_of_fullRank existsLocalParameterFamily_holds (frobeniusCoeff_vanish_generic hJ6 hJR hCr hGv)
          (jacobianCoeffFullRank_of_matrixInvertible (existsRiemannRochSpanningFamily_of_ra hRa) (frobeniusCoeffRegularGeneric_holds hJ6 hJR hCr hGv)
            (jacobianCoeffMatrixInvertible_of_parts (frobeniusCoeffRegularGeneric_holds hJ6 hJR hCr hGv) frobeniusCoeffRegularAtBase_holds polarPartsNonzeroMinor_holds
              (existsValueSpecialization_of_parts hJ6 hJR hJ8)
              (jacobianParameterMemRadical_of_parts hSp0 (existsValueSpecialization_of_parts hJ6 hJR hJ8) localRadicalMembership_holds prime_eq_ker_of_finite_trdeg hB3
                (valueRing_finite_trdeg hGv))
              (truncatedTaylorExpansion_of_tensorTaylorMap (existsValueSpecialization_of_parts hJ6 hJR hJ8) hC1))))))

end PadicSections.G
