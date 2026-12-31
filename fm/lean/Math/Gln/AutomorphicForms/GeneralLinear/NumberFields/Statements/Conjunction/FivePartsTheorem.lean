import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Lifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsConditional

namespace GeneralLinearForms.Link

open LanglandsGroupStatements GeneralLinearForms.Main.Top in
theorem joinZeros_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinZeros := fun hI Q F hK hC hB => by
  obtain ⟨X⟩ : Nonempty Frame := (R.frame3_of H hI hK hC hB).map fun Y => Y.toFrame
  obtain ⟨-, t1, t2, t3⟩ := join_of H hI Q F hK hC hB
  obtain ⟨l0, l1, l2, l3⟩ := joinLifts_of H hI Q F hK hC hB
  refine ⟨G.grandOver X (rationalFieldConclusion_holds X).2.1 (s_ExactTransfers_St_c16 ℚ ℚ (Proofs₂.ExactTransfers_ends.wi satake_uniqueness (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ)))).1 l0,
    G.grandOver X t1.1 t1.2.2.1 l1, fun K _ _ _ i b => G.grandOver X (t2 K i b).1 (t2 K i b).2.2.1 (l2 K i b), fun p K _ _ => ⟨fun t => G.standard X (t3 p K t).1.1 (t3 p K t).1.2.2.1, fun s => ?_⟩⟩
  have t := (t3 p K fun _ h0 h => h ℚ K s h0).1
  exact G.grandOver X t.1 t.2.2.1 (l3 p K s)

theorem all_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : All :=
  ⟨join_of H, joinLifts_of H, joinArtin_of H, joinZeros_of H, joinAll_of H⟩

end GeneralLinearForms.Link
