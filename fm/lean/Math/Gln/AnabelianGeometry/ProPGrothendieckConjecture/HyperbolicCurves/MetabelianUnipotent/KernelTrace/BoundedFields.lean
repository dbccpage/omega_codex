import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
theorem smallRepresentationBound_holds : SmallRepresentationBound := by
  intro p _ X hp
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨((p : ℝ) ^ 12)⁻¹, by positivity, fun t B J n j V hV => ?_⟩
  by_cases r0 : IsUnramifiedContinuousRep X t B J (n := 0) 1
  · obtain ⟨M, h⟩ := field_bounded_of_small_rep hp mo_holds₂ (circle_charts_with_derivation_of_base padicSimpson_w0) padicSimpson_areEdgeRepresentatives hu_holds sg_holds₂ r0 j hV
    exact ⟨M, h n⟩
  · refine ⟨0, fun ρ ⟨a, b, c, _, _, e, f⟩ => (r0 ⟨a, b, c, rfl, fun _ _ _ _ => (mul_one _).symm, fun ε h => ?_, fun W w s m k => ⟨(f W w s m k).1, rfl⟩⟩).elim⟩
    obtain ⟨S, u, v⟩ := e ε h
    exact ⟨S, u, fun s m => ⟨(v s m).1, fun i => i.elim0⟩⟩
end ProPGrothendieck.HyperbolicCurves
