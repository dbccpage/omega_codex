import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.HilbertNinetyNearOne
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets

open NumberField RamanujanSelberg

namespace GeneralLinearForms.TwistedTrace
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem s_bad (X : CyclicTwistData k K) : St_bad X := by
  intro m v
  have := (X.fib v).1
  let _ := Fintype.ofFinite (Ov K v)
  have : ∀ w : Ov K v, ProperSpace (w.1.adicCompletion K) := fun w => (GeneralLinearForms.Main.Top.s_GodementJacquet_St_lcF K w.1).1
  obtain ⟨h0, h1, -⟩ := (X.cyc m).2.2.1 v
  refine TwistedNormGroupTheory.ring (lv X.toExt v) (X.sv v) _ (X.emb.2 v).isEmbedding (X.cs.2 v) h1 ?_ (X.fix.2.2 v)
  have : IsUnit (Module.finrank k K : K) := (Nat.cast_ne_zero.2 h0.ne').isUnit
  simpa using this.map ((ProjectionToCompletionsAbove v).comp (algebraMap K (Ad K)))

end GeneralLinearForms.TwistedTrace
