import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.Neighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdeleNormBasics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : NumberFieldPlaces.St_q1 → St_bas := fun _ k _ _ =>
  { cont := ⟨continuous_infinitePart₃, continuous_einf, fun v => ⟨continuous_adeleLocalComponent v, cont_ev v⟩⟩
    ext := ext'
    infiniteEmbeddingComponents := einf'
    ev := ev'
    alg := alg'
    nrm := fun v x => ⟨nrm_int v x, nrm_exp v x, fun y => ⟨nrm_le v x y, nrm_add v x y⟩⟩
    ae := ae'
    ex := ex'
    den := den'
    opn := opn'
    nhd := nhd' }

end GeneralLinearForms.Proofs₂.AdeleNormBasics
