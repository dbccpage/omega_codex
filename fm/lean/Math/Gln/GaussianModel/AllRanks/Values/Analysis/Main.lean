import Gln.GaussianModel.AllRanks.Values.Analysis.RandomDistribution
import Gln.GaussianModel.AllRanks.Values.Analysis.ClusterValue
import Gln.GaussianModel.AllRanks.Values.Analysis.Tempered
import Gln.GaussianModel.AllRanks.Values.Analysis.InvariantDistribution
import Gln.GaussianModel.AllRanks.Chain.Blocks.Main
import Gln.GaussianModel.AllRanks.Ball.Main

namespace Grand.Value.Analysis
open MeasureTheory Filter Topology Set 𝔸
open Chain (Loose Radii Side)

variable {n : ℕ} {E G : Test (Fin n) ℝ →ₗ[ℝ] ℝ} {B : Test (Fin n) ℝ}

theorem exists_integral (μ : Measure (Fin n → 𝔸)) : ∃ E : Test (Fin n) ℝ →ₗ[ℝ] ℝ, ∀ f : Test (Fin n) ℝ, Integrable f μ → E f = ∫ x, f x ∂μ :=
  let p : Submodule ℝ (Test (Fin n) ℝ) := ⟨⟨⟨{f | Integrable f μ}, Integrable.add⟩, integrable_zero ..⟩, fun c _ h => Integrable.smul c h⟩
  (LinearMap.exists_extend (K := ℝ) (p := p) ⟨⟨fun f => ∫ x, f.1 x ∂μ, fun f g => integral_add f.2 g.2⟩, fun c f => integral_smul c f.1⟩).imp
    fun _ e f i => by exact LinearMap.congr_fun e ⟨f, i⟩

variable [NeZero n]

theorem AdmissibleBump.exists_const {S : Radii n} (t : AdmissibleBump S.green G B) (g : IsOrder G) (r : Reg E)
    (l : ∀ f ∈ off, Test.mass f = 0 → Tendsto (fun p : ℝ × ℝ => ∫ x, f x ∂S.green p.1 p.2) (atBot ×ˢ atTop) (𝓝 (G f - E f))) :
    ∃ κ, ∀ f ∈ off, E f = κ * Test.mass f := by
  refine t.const r (fun f o z h => abs_nonpos_iff.1 (le_of_forall_gt fun ε e => ?_)) fun f o z => ?_
  · obtain ⟨s, a, b⟩ := ((h _ (half_pos e)).and (Metric.tendsto_nhds.1 (l f o z) _ (half_pos e)).curry).exists
    obtain ⟨t, a, b⟩ := (a.and_eventually b).exists
    rw [Real.dist_eq] at b; grind
  · have := tendsto_nhds_unique (l _ (shrink_mem_off o) ((mass_shrink two_ne_zero f).trans z))
      (((l f o z).comp ((S.scale 2).tendsto_atBot.prodMap (S.scale 2).tendsto_atTop)).congr fun _ => (green_shrink ..).symm)
    linarith [g.shrink ⟨f, o.2.self_of_nhds, z⟩]

theorem AdmissibleBump.grows_first {c : Loose n} (t : AdmissibleBump c.fwd.green G B) (g : IsOrder G) : c.fwd.Grows := fun y => by
  let S : Side n := ⟨c.bwd, c.begins'.tempered (t.grows g.cont), c.begins'.kind⟩
  obtain ⟨T, k, v⟩ : ∃ T, Cont T ∧ ∀ f, T f = G f - S.below 0 (Test.mirror f) :=
    ⟨_, g.cont.sub (Cont.comp_mirror (T := S.below 0) fun _ z => (S.exists_abs_below_le z).imp fun _ ⟨C, _, h⟩ => ⟨C, h⟩), fun _ => rfl⟩
  obtain ⟨E, e⟩ := exists_integral (c.fwd.early 0)
  have i {f} (o : f ∈ off) := c.begins.integrable o.1 o.2.self_of_nhds
  have r : Reg (T - E) := fun K a z => by
    have := isFiniteMeasure_restrict.2 (c.begins.early_lt_top 0 a z).ne
    obtain ⟨F, d⟩ := exists_integral ((c.fwd.early 0).restrict K)
    replace d (f) := d f (.of_bound f.continuous.aestronglyMeasurable _ (.of_forall (f.norm_le_seminorm 0)))
    refine ⟨T - F, k.sub fun _ _ => ⟨0, ((c.fwd.early 0).restrict K).real univ, fun f _ => ?_⟩, fun f s => congrArg (T f - ·) ?_⟩
    · rw [d, mul_comm]; exact norm_integral_le_of_norm_le_const (.of_forall (f.norm_le_seminorm 0))
    · rw [d, e f (i (mem_off a z s) 0), setIntegral_eq_integral_of_forall_compl_eq_zero fun x => not_imp_comm.1 (s x)]
  obtain ⟨κ, h⟩ := t.exists_const g r fun f o z => by
    replace z := (Test.mirror_apply_zero f).trans z
    rw [LinearMap.sub_apply, v, sub_sub, sub_sub_cancel, e f (i o 0), S.below_of_zero z, add_comm]
    refine (((Radii.tendsto_integral_green (i o) 0).comp tendsto_fst).add
      ((Radii.tendsto_integral_green (S.integrable_early z) 0).comp (tendsto_neg_atTop_atBot.comp tendsto_snd))).congr' ?_
    filter_upwards [(eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)] with p l
    rw [green_split _ _ l.1 l.2, green_dual c f 0, neg_zero]; rfl
  obtain ⟨K, m, χ, b⟩ := Chain.exists_bump_nhds (Chain.box_mem_nhds (ι := Fin n) one_pos one_ne_zero)
  obtain ⟨N, z, d, w⟩ := (divisible_ne_zero.and ((divisible_dvd χ.level_ne_zero).and (eventually_mem_lattice y))).exists
  obtain ⟨k, C, p, l⟩ := k.le z
  refine ⟨0, K, m, k, C * χ.seminorm k + |κ * Test.mass χ|, 2, fun a u => ?_⟩
  have o := translate_mem_off (x := vec a y) (fun _ => not_imp_comm.1 b.eq_zero) (one_lt_two.trans_le u)
  refine ((i o 0).measure_le_integral (.of_forall fun _ => b.nonneg _) fun _ m => by exact (b.eq_one m).ge).trans (ENNReal.ofReal_le_ofReal ?_)
  specialize h _ o
  rw [mass_translate, LinearMap.sub_apply, e _ (i o 0)] at h
  have q : _ ≤ (1 + ‖a‖) ^ k * _ := Test.seminorm_translate_le (vec a y) χ k
  linear_combination -h + (abs_le.1 (l _ (Test.level_translate_dvd (a := vec a y) d w))).2 + C * q + neg_le_abs (κ * Test.mass χ) +
    |κ * Test.mass χ| * one_le_pow₀ (a := 1 + ‖a‖) (n := k) (by simp)

theorem AdmissibleBump.exists_chain {c : Loose n} (t : AdmissibleBump c.fwd.green G B) (g : IsOrder G) : ∃ c : Chain n, ∀ φ, c.val φ = G φ.val := by
  let d := c.toChain (c.begins.tempered (t.grows_first g)) (c.begins'.tempered (t.grows g.cont))
  have k := g.cont.sub (T := d.G) fun _ => d.exists_abs_G_le
  obtain ⟨κ, h⟩ := t.exists_const (E := G - d.G) g (fun _ _ _ => ⟨_, k, fun _ _ => rfl⟩) fun f o z => by
    rw [LinearMap.sub_apply, sub_sub_cancel]; exact d.tendsto_G ⟨f, o.2.self_of_nhds, z⟩
  obtain ⟨C, -, l⟩ := Test.norm_integral_le (Fin n) ℝ
  have m : Cont (ι := Fin n) (κ • Test.mass) := fun _ => Test.BoundedAt.of_gauge fun f => (norm_mul_le_of_le (a₁ := κ) le_rfl (l f)).trans_eq (mul_assoc ..).symm
  refine ⟨d, fun φ => .symm ?_⟩
  simpa [sub_eq_zero] using (k.sub m).origin (fun f o => sub_eq_zero.2 (h f o)) (fun φ => by
    have : d.G (Chain.shrink 2 φ.val) = _ := tendsto_nhds_unique (d.tendsto_G (halve φ))
      (((d.tendsto_G φ).comp ((d.fwd.scale 2).tendsto_atBot.prodMap (d.fwd.scale 2).tendsto_atTop)).congr fun _ => (green_shrink ..).symm)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, this, g.shrink, mass_shrink two_ne_zero]) φ

end Analysis

theorem exists_countable_forall_exists_chain_val_eq (n : ℕ) [NeZero n] : ∃ t : Set (Linked n), t.Countable ∧
    ∀ {A X : Type} [AddCommGroup A] [Module ℚ A] [TopologicalSpace X] [CompactSpace X] [T2Space X] (L : Ball.Laplacian n A X) {G},
      IsOrder G → (∀ d ∈ t, d.Holds L G) → ∃ c : Chain n, ∀ φ, c.val φ = G φ.val := by
  obtain ⟨t, B, k, h⟩ := Analysis.exists_list n
  refine ⟨t, k, @fun A X _ _ _ _ _ L G g p => ?_⟩
  let _ : Ball.Space X := { n, A, L }
  obtain ⟨R⟩ := Ball.exists_green X
  obtain ⟨c, e⟩ := Ball.Radii.exists_loose (n := n) R.toRadii (NeZero.ne n)
  exact (h c.fwd.green G fun d m => e ▸ Analysis.passes R g.cont (p d m)).exists_chain g

end Grand.Value
