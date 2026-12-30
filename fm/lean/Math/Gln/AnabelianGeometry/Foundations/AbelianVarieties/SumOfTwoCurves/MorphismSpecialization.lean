import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem morphism_specialization_eq_cl_red {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hM : Mor k C T π) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω))
    (P V : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) (hCt : PlaceSpecializesTo C (k0 K k Ω) s P V) (y : T.M)
    (hy : π P = ZarhinThetaJacobians.cl T y) : π V = ZarhinThetaJacobians.cl T (T.red s y) := by
  obtain ⟨u, rd, rp, hRj⟩ := jR_holds p K k Ω hp hU C hC s hs
  have hJ := (placeSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hC s u rd rp hs hRj).1 P V
  have hG := ((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 P).1.1 hP
  have hrp : rp P = V := hJ.2 (fun f hf hfV => ⟨hG f hf, hCt f hf hfV⟩)
  have := (hM P y hy).2.2 s u rd rp hs hRj
  rw [hrp] at this
  exact this

end PadicSections.G.Mv
