import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.DivisionFromDensity

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem division_cocycle_and_small {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} {M : CompletedChartRing c} {J : Subgroup X.Au} {k : c.G → M.A} (h : IsContinuousMatrixCocycle₂ J c M fun s => !![1, k s; 0, 1]) :
    (∀ s t : c.G, s.1 ∈ J → t.1 ∈ J → k (s * t) = k s + s • k t) ∧ ∀ δ > 0, ∃ S ⊆ c.UnramifiedElements, S.Finite ∧ ∀ s : c.G, s.1 ∈ J ⊓ X.PointwiseFixingSubgroup S → ‖k s‖ ≤ δ :=
  ⟨fun s t a b => by simpa [Matrix.mul_apply, add_comm] using congrFun (congrFun (h.1 s t a b) 0) 1,
    fun δ d => (h.2 δ d).imp fun S x => ⟨x.1, x.2.1, fun s m => by simpa using x.2.2 s m 0 1⟩⟩
theorem divisionStatement_of_hypotheses : W0 → H1 → DivisionStatement := by
  intro w h1 p _ X hp c M J o f hf f0 fx
  refine ⟨fun k b cc q => ?_, dvd_of_vanishing_of_fixed_dense exists_fixed_approx_of_fixed w p X hp c M J o f hf f0 fx⟩
  obtain ⟨co, cn⟩ := division_cocycle_and_small cc
  obtain ⟨S, s, fS, bd⟩ := cn 1 one_pos
  obtain ⟨l, T, t, fT, -, lv, e⟩ := exists_level_fixer_iff_mem_inf M w hp o s fS
  obtain ⟨a, β, -, -, u⟩ := lv.add h1 hp k 1 (fun a a' h h' => co a a' ((e _).1 h).1 ((e _).1 h').1)
    (fun ε h => (cn ε h).imp fun U x => ⟨x.1, x.2.1, fun a h h' => x.2.2 a ⟨((e _).1 h).1, h'⟩⟩) fun a h => bd a ⟨((e _).1 h).1, Fx_le_Fx_of_subset t ((e _).1 h).2⟩
  have z : M.j f * β = 0 := lv.uniq h1 hp (a := b - M.j f * a) fun g hg => by
    have m := ((e _).1 hg).1
    rw [smul_sub, smul_mul', smul_mul', smul_j_eq_j_apply M g hf, fx _ m, (u g hg).1, sub_sub_sub_comm, ← q g m, (u g hg).2, ← mul_smul_comm]
    exact ⟨rfl, by ring⟩
  obtain ⟨C, -, lo⟩ := exists_norm_le_mul_norm_chartElement_mul w p X hp c M f hf f0
  obtain rfl : β = 0 := by simpa [z] using lo β
  have le : J ≤ c.G := o.1.trans inf_le_left
  have := finiteIndex_Fx_subgroupOf w.ev hp c.tr le fT
  have := Fintype.ofFinite (J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J)
  set n : ℚ_[p] := ((Fintype.card (J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J) : ℕ) : ℚ_[p]) with hn
  have n0 : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let i := Subgroup.inclusion le
  let F : J → M.A := fun s => k (i s) - (i s • a - a)
  have cF : ∀ s t, F (s * t) = F s + i s • F t := fun s t => by
    simp only [F, map_mul, co _ _ (show (i s).1 ∈ J from s.2) (show (i t).1 ∈ J from t.2), smul_sub, mul_smul]; abel
  refine ⟨a - n⁻¹ • ∑ q : J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J, F q.out, fun s hs => ?_⟩
  have := sum_quotient_out_mul_left₅ ((X.PointwiseFixingSubgroup T).subgroupOf J) F (fun s m hm => by
    rw [cF, show F m = 0 from sub_eq_zero.2 (by simpa using (u (i m) ((e _).2 ⟨m.2, hm⟩)).2), smul_zero, add_zero]) ⟨s, hs⟩
  simp only [cF, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← hn] at this
  rw [smul_sub, G_smul_padic_smul_comm, sub_sub_sub_comm, ← smul_sub, show s • _ = _ from eq_sub_of_add_eq' this, sub_sub_cancel_left, smul_neg, inv_smul_smul₀ n0]
  show k s = s • a - a - -(k s - (s • a - a))
  abel
end ProPGrothendieck.PadicSimpsonCocycles
