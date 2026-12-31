import Gln.AutomorphicForms.UnramifiedPlaces.GaloisRepresentations.RationalCase
import Gln.AutomorphicForms.UnramifiedPlaces.GaloisRepresentations.TensorPowerTrick
import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.LocalMapsConclusions
import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.AlgebraicCuspForms
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.ExistenceFromRamanujan
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.Geometry

open Filter RamanujanSelberg
namespace UnramifiedPlaces
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem coreQ_given (ram : ∀ n, RamanujanBound.Statement.Ramanujan n) (aut : NoTransfers.AutomorphyOverRat) (h : AdelicTransferComparison.AllThreeTransfers) : UnderRamanujan.RationalParameterCorrespondence :=
  have : UnderRamanujan.RamH := ⟨ram⟩
  have ⟨p, w⟩ := UnderRamanujan.weak h
  have hw : WPr ℚ := fun c d hc hd => ((h ℚ).1 c d).imp fun _ hY => (hc.and hd).mono fun v ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb, hY v a b ha hb⟩
  coreQ ram UnramifiedPlaces.pre aut (p GaussianRationalField) (w ℚ GaussianRationalField).1 (w ℚ GaussianRationalField).2
    (Main.Top.s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction ℚ GaussianRationalField (w ℚ GaussianRationalField).1 (UnderRamanujan.halfIntegral_exponents_rat
      (fun K _ _ => ⟨fun L _ _ _ _ _ => ⟨(w K L).2, fun M _ _ _ _ _ => ⟨(w L M).2, fun N _ _ _ _ _ => (w M N).2⟩⟩, fun _ S _ => p K S⟩) hw w h))
    (UnderRamanujan.geometry ram)

theorem existence_of_automorphy (t : AdelicTransferComparison.Transfers) (aut : NoTransfers.AutomorphyOverRat) (F : Type) [Field F] [NumberField F] :
    ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  have h := AdelicTransferComparison.ofTransfers AdelicTransferComparison.cusps t
  existenceAt (ramanujan' t) (coreQ_given (ramanujan' t) aut h) F ((UnderRamanujan.weak h).2 ℚ F).1 ((UnderRamanujan.weak h).2 ℚ F).2

theorem automorphy (t : AdelicTransferComparison.Transfers) (pot : Descent.Potential) : NoTransfers.AutomorphyOverRat :=
  have : UnderRamanujan.RamH := ⟨ramanujan' t⟩
  have h := AdelicTransferComparison.ofTransfers AdelicTransferComparison.cusps t
  automorphy_rat_of_potential UnramifiedPlaces.pre (fun K _ _ => ((UnderRamanujan.weak h).2 ℚ K).1) (fun K _ _ => ((h ℚ).2 K).2) pot

theorem parameters (t : AdelicTransferComparison.Transfers) (pot : Descent.Potential) : UnderRamanujan.RationalParameterCorrespondence :=
  coreQ_given (ramanujan' t) (automorphy t pot) (AdelicTransferComparison.ofTransfers AdelicTransferComparison.cusps t)

theorem existence_of_potential (t : AdelicTransferComparison.Transfers) (pot : Descent.Potential) (F : Type) [Field F] [NumberField F] :
    ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  existence_of_automorphy t (automorphy t pot) F

end UnramifiedPlaces
