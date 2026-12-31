import Gln.GaussianModel.AllRanks.Weight.RectangleSide
import Gln.GaussianModel.AllRanks.Weight.Letters

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Weight MeasureTheory Filter Topology

variable {E : Type} [VField E] [HasPure E] {G : Maass.HaarGroup} {F : FunField (lin E) G}

theorem Weight.Model.capturedWeight_le_of_model {M N σ σ' f f' t t'} (a : Model (F := F) M σ f t) (b : Model N σ' f' t') {d : ℝ} (p : 0 ≤ d) {ν : Measure F.Space}
    [IsProbabilityMeasure ν] (h : ∀ g r r', Avoids M N g r r' → d * ∫ x, g x ∂ν + (r + r') / 2 ≤ d) (Z) : t Z + t' Z ≤ 2 * d * ν.real Z := by
  refine le_of_forall_lt_imp_le_of_dense fun r l => ?_
  obtain ⟨s, x, y⟩ := exists_between (sub_lt_iff_lt_add.2 l)
  obtain ⟨φ, z, u, w⟩ : ∃ φ : C(F.Space, ℝ), (∀ x ∉ Z, 0 < φ x) ∧ HasElementaryDivisorBound M (f + φ) s ∧ HasElementaryDivisorBound N (f' + φ) (r - s) := by
    obtain ⟨φ, p, u⟩ := a.existsElementaryDivisorBound y
    obtain ⟨φ', q, w⟩ := b.existsElementaryDivisorBound (sub_lt_comm.1 x)
    exact ⟨φ ⊓ φ', fun x m => lt_min (p x m) (q x m), u.mono (by simp) le_rfl, w.mono (by simp) le_rfl⟩
  let g (n : ℕ) : C(F.Space, ℝ) := ⟨fun x => max 0 (min 1 (n * φ x - 1)), by fun_prop⟩
  have bound n x : |g n x| ≤ 1 := by simp [g, abs_of_nonneg]
  have m : MeasurableSet {x | 0 < φ x} := measurableSet_lt (by fun_prop) φ.continuous.measurable
  have t : Tendsto (fun n => ∫ x, g n x ∂ν) atTop (𝓝 (ν.real {x | 0 < φ x})) := by
    rw [← integral_indicator_one m]
    refine tendsto_integral_of_dominated_convergence 1 (fun n => (g n).continuous.aestronglyMeasurable) (integrable_const _) (fun n => .of_forall (bound n))
      (.of_forall fun x => tendsto_nhds_of_eventually_eq ?_)
    by_cases q : 0 < φ x
    · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const q).eventually_ge_atTop (1 + 1)] with n l using by simp [g, q, le_sub_iff_add_le.2 l]
    · exact .of_forall fun n => by simp [g, q]; right; nlinarith [n.cast_nonneg (α := ℝ)]
  have k := le_of_tendsto ((t.const_mul d).add_const _) <| (eventually_gt_atTop 0).mono fun n o =>
    h _ _ _ (avoids a.tracks b.tracks u w (δ := 1 / n) (by positivity) (bound n) fun x l => by simp [g, ((lt_div_iff₀' (by positivity)).1 l).le])
  have c : ν.real {x | 0 < φ x}ᶜ ≤ ν.real Z := measureReal_mono (Set.compl_subset_comm.1 z)
  rw [probReal_compl_eq_one_sub m] at c
  nlinarith

variable (F) in
instance FunField.closedPaths : F.cappedLattices.ClosedPaths := by
  have (u : F.Weight) : ∃ c M, Model M u.sys (u.fn + .const _ c) u.trap ∧ ∀ j, (M j).sys = power j u.sys :=
    (exists_model u.has).imp fun _ ⟨_, h⟩ => h.pad le_rfl
  choose c M m sys using this
  obtain ⟨U, l⟩ := Ultrafilter.exists_le (stages F)
  have key (u w : F.Weight) (e : u.sys = w.sys) := exists_edge (d := u.deg) l (m u).tracks (m w).tracks (by simp [sys, e])
    (by simpa only [← sys, Word.deg_sys, CappedLatticeSystems.Weight.deg] using tendsto_deg_power u.sys)
  have (u : F.Weight) : ∃ x, Tendsto (height (M u) - height (M (F.cappedLattices.plain u.sys 0))) U (𝓝 x) := let ⟨_, _, t, _⟩ := key u (F.cappedLattices.plain u.sys 0) rfl; ⟨_, t⟩
  choose x t using this
  refine ⟨fun u => 2 * u.deg * (x u - c u), fun u w e => ?_⟩
  obtain ⟨μ, s, a, b⟩ := key u w e
  obtain ⟨ν, _, _, i⟩ := s.exists_measure
  have d : w.deg = u.deg := congrArg F.cappedLattices.degree e.symm
  have k : x u - x w = _ := tendsto_nhds_unique (((t u).sub (t w)).congr (by simp [e])) a
  refine ⟨(2 * u.deg).toNNReal • ν, ⟨inferInstance, inferInstance, by simp [d]; ring, fun Z => by
    simpa using (m u).capturedWeight_le_of_model (m w) u.deg_nonneg (ν := ν) (by simpa only [i] using b) Z⟩, ?_⟩
  rw [add_sub_add_comm, s.add, ← i, ← i] at k
  simp [NNReal.smul_def, d] at k ⊢
  linear_combination 2 * u.deg * k

end Grand
