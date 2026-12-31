import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem completeCurveLocalGroup_of_characteristic_subgroups (gy : CurveTowers.LayerAuxiliaryLemma) (cr : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), ∀ U : OpenSubgroup Y.Q, ∃ O ≤ U, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O.toSubgroup ∧ 5 ≤ O.toSubgroup.index) : CompleteCurveLocalGroup := by
  rintro p _ X p2 A ⟨Y, -, E, c⟩
  obtain ⟨a, -, b⟩ := galoisActionAndLayers_holds p X p2 _ E c.1
  refine ⟨Y, E, c.2.2, a, fun s => CurvesOverTowers.V.pi_eq_one_of_mem_kp c, fun V v s m f => by_contra fun n => c.2.1 V ⟨(A.st V v).1, s, c.2.2.ge m, f, n⟩,
    fun N => (go_op c N.toOpenSubgroup).imp fun _ a => ⟨a.1, fun s => (a.2 s).trans (and_congr_left' (iff_of_eq (congrArg (s ∈ ·) c.2.2)))⟩, fun S f U => ?_⟩
  obtain ⟨⟨M, C, k, G, J, i⟩, nc, -⟩ := c
  obtain ⟨T, t, w⟩ := (b.1 ⊤).1
  obtain ⟨O, o, d, e⟩ := cr p Y U
  obtain ⟨ψ, u, v, z⟩ := (gy p X.Ω Y M k ⟨⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩, G.2.1, G.2.2.1, G.2.2.2.trans (by_contra fun e => (exists_cusp_of_nu_ne G J i e).elim nc)⟩ O e (f.union t).toFinset).1
  refine ⟨O, o, d.2, ψ, u, v, fun W x y h => z W x y ?_⟩
  rintro l ⟨⟨g, ⟨γ, q, r, s, m⟩, n⟩, j⟩
  let σ : X.Au := .ofRingEquiv (f := γ) fun c => by rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]; exact s c
  obtain ⟨κ, ga, -⟩ := w σ (mem_Fx_iff_forall_apply_eq.2 fun x a => r x (by simp [a]))
  refine h l ⟨⟨g, ⟨σ, mem_Fx_iff_forall_apply_eq.2 fun x a => r x (by simp [a]), κ, q, ga, funext fun y => ?_⟩, n⟩, j⟩
  obtain ⟨s, a, rfl⟩ := a y
  obtain ⟨u, u1, u2⟩ := i s a
  obtain ⟨v, v1, v2⟩ := m u
  obtain ⟨v', w1, w2⟩ := i _ (ga.2 s a).1
  obtain rfl : v = v' := Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => (v1 z).trans (.trans (congrArg γ ((u1 z).symm.trans (congrArg s (γ.symm_apply_apply z).symm))) (w1 _))))
  rw [← u2, v2, w2, (ga.2 s a).2.2, u2]; rfl
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
