import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealPlacePoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.GodementJacquet (shiftedSatakeUnion lsm MembersHaveParameters ArchimedeanParameterAssignment)

def AdditiveCharacterUnramifiedOffFinite : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ B : Finset (Pl K), IsUnramifiedCharacterOff (1 : K) (B : Set (Pl K))

end GeneralLinearForms.ArchimedeanConverse
