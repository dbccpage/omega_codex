import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem proTwoSectionsEllipticCurve_of_senTheoryCharts (lvl : closedLevelWithoutFiniteOrbit) (ch : AbsoluteGenusZero.PuncturedLineGeneratorStatement) (sq : SubquotientClaim) (vq : LocalDataTransfer) (wq : G.FifthTripodClaim) (ms : MotivesPassToFilledLevels) : ThirdMarkedMotiveStatement := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X a b mw nx ι w z z1 z2
  obtain ⟨Y, T, O, r, y, e1, e2, o, c, s, ex, cp, ke, y1, nf⟩ := lvl p g n K Ω P E X a b (ch p K Ω (.inl inferInstance)).2 nx ι z z1 z2
  have : Pf Y.Q := {}
  obtain ⟨k, E', _, _, _, X', fd, rfl, q⟩ := sq p g n K Ω P E X a b _ _ _ T O r o c s ex
  refine ⟨Y, this, k, E', _, _, ‹_›, X', fd, e1, e2, ms p g n K Ω P E X a b _ _ _ E' k O X' r fd q cp mw, fun x hx => ?_, wq p g n K Ω P E X a b _ _ _ E' k O X' r fd q ι w, _, y1,
    (vq p g n K Ω P E X a b _ _ _ E' k O X' r fd q ι).1 y ke⟩
  obtain ⟨-, -, -, R, m, cm, -, m1, m2, -⟩ := q
  refine Set.mem_sUnion.2 ⟨{1}, Set.mem_insert _ _, nf x ?_⟩
  have h1 : ∀ᶠ e : R in 𝓝 1, ∃ t, m e * X'.j x * (m e)⁻¹ ∈ (Cyc (t * x * t⁻¹)).map X'.j.toMonoidHom := (cm.tendsto' 1 1 (map_one m)).eventually hx
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  have h2 : ∀ᶠ d in 𝓝 (1 : E), ∀ e : R, e.1 = d → ∃ t, m e * X'.j x * (m e)⁻¹ ∈ (Cyc (t * x * t⁻¹)).map X'.j.toMonoidHom := h1
  filter_upwards [h2, R.isOpen.mem_nhds R.one_mem] with d hd dR u v uv ux
  obtain ⟨t, f, ft, fe⟩ := hd ⟨d, dR⟩ rfl
  refine ⟨t, ?_⟩
  have ju : X.j u ∈ R := (m1 _).2 u.2
  have jv : X.j v ∈ R := (m1 _).2 v.2
  have e3 : (⟨X.j v, jv⟩ : R) = ⟨d, dR⟩ * ⟨X.j u, ju⟩ * ⟨d, dR⟩⁻¹ := Subtype.ext uv
  have e4 : X'.j (r v) = X'.j f := by
    rw [← m2 v ⟨X.j v, jv⟩ rfl, e3, map_mul, map_mul, map_inv, m2 u ⟨X.j u, ju⟩ rfl, ux]
    exact fe.symm
  rw [X'.inj e4]
  exact ft
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
