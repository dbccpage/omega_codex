import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedCutoff
import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.SpanClosure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEmbeddingSupport
open GeneralLinearForms GeneralLinearForms.LocalIntertwining GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (w : Pl k)

theorem on_j (C : AdelicGLComponentProperties k n) (x : GL (Fin n) (w.adicCompletion k)) : IsTrivialOffPlaces {w} (finitePlaceEmbedding w x) :=
  ⟨(C.jF w x).1, fun u hu => (C.jF w x).2.2 u fun h => hu (by simp [h])⟩

end GeneralLinearForms.Proofs₂.LocalEmbeddingSupport
