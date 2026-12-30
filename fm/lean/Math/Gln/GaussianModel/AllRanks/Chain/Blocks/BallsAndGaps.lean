import Gln.GaussianModel.AllRanks.Chain.Blocks.Graph
import Gln.GaussianModel.AllRanks.Chain.Blocks.RationalSubspaces
import Gln.GaussianModel.AllRanks.Chain.Green

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Real
open Module (finrank)

variable {n : ℕ}

def IsBall (S : Radii n) (s : ℝ) : Prop :=
  (∀ a, ∀ᵐ x ∂S.green a s, x ∈ S.stab s) ∧ ∃ p : ℕ, p.Prime ∧ S.scale p s ≤ s ∧ ∀ d : ℕ, ¬p ∣ d → S.scale d s = s

structure Gap (S : Radii n) extends Graph (Fin n) where
  ρ : ℝ → ℝ
  mono : StrictMono ρ
  scale_eq {k} : k ≠ 0 → ∀ t, S.scale k (ρ t) = ρ (t + log k)
  green_eq {t t'} : t ≤ t' → S.green (ρ t) (ρ t') = toGraph.shell t t'
  ends {s} : s ∉ range ρ → ∃ b, IsBall S b ∧ (b ≤ s ∧ (∀ t, ρ t ≤ b) ∨ s ≤ b ∧ ∀ t, b ≤ ρ t)

structure Covered (S : Radii n) : Prop where
  cover (s) : IsBall S s ∨ ∃ g : Gap S, s ∈ range g.ρ
  transform (s t) : ∃ ν, IsTransform (S.green s t) ν
  free {u} : (∀ s, u ∈ S.stab s) → u = 0
  spans {ξ} : (∀ s t, ∀ᵐ x ∂S.green s t, psi (x ⬝ᵥ ξ) = 1) → ξ = 0

structure Dual (S S' : Radii n) : Prop where
  transform (s t) : IsTransform (S'.green s t) (S.green (-t) (-s))
  scale (k s) : S'.scale k (-s) = -(S.scale k).symm s

variable {S S' : Radii n} {s t t' : ℝ}

theorem isClosed_stab (h : ∀ s t, ∃ ν, IsTransform (S.green s t) ν) (s) : IsClosed (S.stab s : Set (Fin n → 𝔸)) := by
  choose ν h using h
  change IsClosed {u | ∀ a b, s ≤ a → (S.green a b).map (u + ·) = S.green a b}
  simp only [(h _ _).map_add_iff_support, ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_eq (by fun_prop) continuous_const

namespace Dual

theorem isBall (d : Dual S S') (h : IsBall S s) : IsBall S' (-s) := by
  obtain ⟨h, p, pp, l, e⟩ := h
  refine ⟨fun a => mem_of_superset Measure.support_mem_ae fun ξ m b c l => (d.transform b c).map_add_iff.2 ?_, p, pp, ?_, fun k a => ?_⟩
  · filter_upwards [ae_mono (S.green_mono le_rfl (neg_le.1 l)) (h (-c))] with x i
    exact dotProduct_comm ξ x ▸ (d.transform a (-s)).symm.map_add_iff_support.1 (i _ _ (neg_neg s).ge) ξ m
  · rwa [d.scale, neg_le_neg_iff, OrderIso.le_symm_apply]
  · rw [d.scale, neg_inj, OrderIso.symm_apply_eq, e k a]

theorem exists_gap (d : Dual S S') (g : Gap S) : ∃ g' : Gap S', ∀ t, g'.ρ t = -g.ρ (-t) := by
  obtain ⟨δ, e⟩ := g.exists_dual
  refine ⟨⟨δ, fun t => -g.ρ (-t), fun _ _ l => neg_lt_neg (g.mono (neg_lt_neg l)), fun z t => ?_, fun l => ?_, fun {s} m => ?_⟩, fun _ => rfl⟩
  · rw [d.scale, neg_inj, OrderIso.symm_apply_eq, g.scale_eq z]; simp
  · refine (S'.integrates _ _).ext (δ.integrates_shell _ _) fun φ => ?_
    rw [← (d.transform _ _).eq', neg_neg, neg_neg, g.green_eq (neg_le_neg l), g.integral_shell (Test.continuous _) (neg_le_neg l) (g.integrates_shell ..),
      δ.integral_shell φ.continuous l (δ.integrates_shell ..), ← intervalIntegral.integral_comp_neg]
    simp only [e, neg_neg]
  obtain ⟨b, h, o⟩ := g.ends (s := -s) fun ⟨t, e⟩ => m ⟨-t, by simp [e]⟩
  exact ⟨-b, d.isBall h, o.symm.imp (fun a => ⟨neg_le.1 a.1, fun _ => neg_le_neg (a.2 _)⟩) fun a => ⟨le_neg.1 a.1, fun _ => neg_le_neg (a.2 _)⟩⟩

theorem covered (d : Dual S S') (h : Covered S) : Covered S' where
  cover s := (h.cover (-s)).imp (fun b => neg_neg s ▸ d.isBall b) fun ⟨g, t, e⟩ => (d.exists_gap g).imp fun g' f => ⟨-t, by simp [f, e]⟩
  transform s t := ⟨_, d.transform s t⟩
  free a := h.spans fun s t => by simpa only [neg_neg] using (d.transform (-t) (-s)).map_add_iff.1 (a _ _ _ le_rfl)
  spans a := h.free fun _ s t _ => by simpa only [neg_neg] using (d.transform (-t) (-s)).symm.map_add_iff.2 (a _ _)

end Dual

namespace Gap

variable (g : Gap S) {u : Fin n → 𝔸}

theorem modulus (k : ℕ) (z : k ≠ 0) : g.μ = ENNReal.ofReal (k ^ g.m) • g.μ.map ((k : ℚ) • ·) := by
  have q : (k : ℚ) ≠ 0 := mod_cast z
  have k0 : (0 : ℝ) < k := by positivity
  obtain ⟨c, p, e⟩ := g.haar.exists_eq_smul (ν := g.μ.map ((k : ℚ) • ·)) <| g.haar.map (DistribSMul.toAddMonoidHom _ (k : ℚ)) (continuous_const_smul (k : ℚ))
    g.haar.isClosed (le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun _ => g.H.smul_mem (k : ℚ)) fun x m => ⟨_, g.H.smul_mem (k : ℚ)⁻¹ m, smul_inv_smul₀ q x⟩)
    fun K c => ⟨_, (Homeomorph.smulOfNeZero _ q).isCompact_preimage.2 c, fun _ _ => id⟩
  obtain ⟨K, cpt, o⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  have m := cpt.measurableSet
  have m' := (continuous_const_smul (k : ℚ)).measurable m
  have key (r) : g.ball (r + log k) K = .ofReal (c / k ^ g.m) * g.ball r (((k : ℚ) • ·) ⁻¹' K) := by
    have i : Measurable (K.indicator (1 : (Fin n → 𝔸) → ENNReal)) := measurable_one.indicator m
    rw [← lintegral_indicator_one m, ← lintegral_indicator_one m', g.lintegral_ball i, g.lintegral_ball (measurable_one.indicator m')]
    conv_lhs => rw [e, lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul]
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul' (weight_pos _ _ _).le]
    refine lintegral_congr fun x => congrArg (ENNReal.ofReal · * _) ?_
    have := weight_smul g.m r (log k) (arg x)
    rw [exp_log k0] at this
    rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, this, rpow_def_of_pos k0, exp_neg]; ring_nf
  have a := congrArg (· K) (S.map_smul q (g.ρ 0) (g.ρ 1))
  simp only [Measure.map_apply (continuous_const_smul (k : ℚ)).measurable m, g.scale_eq q, Rat.cast_natCast] at a
  have : ENNReal.ofReal (c / k ^ g.m) = 1 := by
    rw [← ENNReal.mul_eq_right (S.pos (g.mono (add_lt_add_left zero_lt_one (log k))) o) cpt.measure_ne_top]
    conv_lhs => rw [← a, g.green_eq zero_le_one, g.shell_apply m', ← lintegral_const_mul' _ _ (by simp)]
    rw [g.green_eq (by simp), g.shell_apply m, ← (measurePreserving_add_right volume (log k)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) (g.ball · K)]
    simp [key]
  rwa [← eq_of_div_eq_one (ENNReal.ofReal_eq_one.1 this)]

theorem above (m : s ∉ range g.ρ) (l : g.ρ t ≤ s) : ∃ b, IsBall S b ∧ b ≤ s ∧ ∀ t, g.ρ t ≤ b :=
  (g.ends m).imp fun _ h => ⟨h.1, h.2.resolve_right fun a => (g.mono (sub_one_lt t)).not_ge (l.trans (a.1.trans (a.2 _)))⟩

theorem mem_stab (m : pair (0, u) ∈ g.H) (t) : u ∈ S.stab (g.ρ t) := fun a b l => by
  obtain k | k := le_total b a
  · simp [S.eq_zero k]
  refine ((S.integrates a b).map_add u).ext (S.integrates a b) fun φ => ?_
  let F (a b) := ∫ x, (Test.translate (-u) φ - φ) x ∂S.green a b
  have iff {a b} : F a b = 0 ↔ ∫ x, φ x ∂(S.green a b).map (u + ·) = ∫ x, φ x ∂S.green a b := by
    rw [integral_map_add, ← sub_eq_zero (b := ∫ x, φ x ∂_), ← integral_sub (S.integrable ..) (S.integrable ..)]; rfl
  have add {a b c} (h : a ≤ b) (k : b ≤ c) : F a c = F a b + F b c := by rw [← integral_add_measure (S.integrable ..) (S.integrable ..), S.add h k]
  suffices ∀ s, g.ρ t ≤ s → F (g.ρ t) s = 0 from iff.1 (by linarith [add l k, this a l, this b (l.trans k)])
  have inner : range g.ρ ⊆ {s | F (g.ρ t) s = 0} := range_subset_iff.2 fun t' => iff.2 <| by
    obtain k | k := le_total t' t
    · simp [S.eq_zero (g.mono.monotone k)]
    rw [integral_map_add, g.green_eq k]
    simp only [g.integral_shell (Test.continuous _) k (g.integrates_shell _ _ _), g.integral_ball (Test.continuous _)]
    congr with r
    conv_rhs => rw [← g.haar.integral_add m]
    simp [add_comm]
  intro s l
  by_cases i : s ∈ range g.ρ
  · exact inner i
  obtain ⟨c, -, lc, top⟩ := g.above i l
  obtain ⟨f, lub⟩ := Real.exists_isLUB (range_nonempty g.ρ) ⟨c, forall_mem_range.2 top⟩
  obtain ⟨f', ball, x, y⟩ := g.above (fun ⟨r, e⟩ => (g.mono (lt_add_one r)).not_ge ((lub.1 ⟨_, rfl⟩).trans e.ge)) (lub.1 ⟨t, rfl⟩)
  obtain rfl := x.antisymm (lub.2 (forall_mem_range.2 y))
  have : u ∈ S.stab f' := by
    have h := ae_mono (S.green_mono le_rfl (y 1)) (ball.1 (g.ρ 0))
    have e : (S.green (g.ρ 0) (g.ρ 1)).map (u + ·) = S.green (g.ρ 0) (g.ρ 1) := Measure.ext_of_lintegral _ fun f c => by
      rw [g.green_eq zero_le_one, lintegral_map c (by fun_prop), g.lintegral_shell c, g.lintegral_shell (by fun_prop)]
      exact lintegral_congr fun r => .trans (by simp) (g.haar.lintegral_add m _)
    have : NeZero (S.green (g.ρ 0) (g.ρ 1)) := ⟨fun e => S.pos (g.mono one_pos) univ_mem (by simp [e])⟩
    obtain ⟨x, a, b⟩ := (Eventually.and h (ae_of_ae_map (f := (u + ·)) (by fun_prop) (by rw [e]; exact h))).exists
    exact (add_mem_cancel_right a).1 b
  rw [add (y t) ((lub.2 (forall_mem_range.2 top)).trans lc), (iff (a := f')).2 (by rw [this _ _ le_rfl]), add_zero]
  exact closure_minimal inner (isClosed_eq (S.continuous ..) continuous_const) (lub.mem_closure (range_nonempty _))

def Thin : Prop := g.m = finrank ℝ (realPart g.H) ∧ ∀ y, vec 0 y ∈ g.H → y = 0

theorem hasLineAt (h : ¬g.Thin) {p : ℕ} (pp : p.Prime) : HasLineAt p (⨅ t, S.stab (g.ρ t)) := by
  have := mt (g.haar.eq_zero_of_prime g.modulus pp) h
  push Not at this
  obtain ⟨y, l, m, no⟩ := this
  refine (hasLineAt_of_notMem (H := g.H.comap (pair ∘ₗ .inr ℚ _ _)) (y := y ∘ .inr) (g.haar.isClosed.preimage (continuous_pair.comp (.prodMk_right 0))) pp
    (mem_lattice.2 fun _ => mem_lattice.1 l _) (by rwa [← pair_arg (g.waste_eq m)] at m) fun a => no (mem_lattice.2 (Sum.rec (fun i => ?_) (mem_lattice.1 a)))).mono
    (le_iInf fun t _ m => g.mem_stab m t)
  rw [show y (.inl i) = 0 from congrFun (g.waste_eq m) i]; exact zero_mem _

theorem exists_length_le {K c} (k : IsCompact K) (z : c ≠ 0) (a b) :
    ∃ L ≥ 0, ∀ t, a ≤ g.ρ (t - L) → g.ρ t ≤ b → ¬∀ r ∈ Ioc (t - L) t, c ≤ g.ball r K := by
  obtain ⟨L, h⟩ := ENNReal.exists_nat_mul_gt z (k.measure_ne_top (μ := S.green a b))
  refine ⟨L, by simp, fun t x y l => h.not_ge (le_trans ?_ (S.green_mono x y K))⟩
  rw [g.green_eq (by simp), g.shell_apply k.measurableSet]
  exact le_trans (by simp [mul_comm]) (setLIntegral_mono' measurableSet_Ioc l)

theorem norm_arg_le {κ ι : Type} [Fintype κ] [Fintype ι] (z : κ ⊕ ι → 𝔸) : ‖arg z‖ ≤ ‖real z‖ := by
  simp only [EuclideanSpace.norm_eq, Fintype.sum_sum_type]; exact sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

variable {g}

theorem Thin.exists_lt (h : g.Thin) (s) : ∃ t, g.ρ t < s := by
  by_contra! no
  obtain ⟨c, z, -, vol⟩ := g.haar.exists_measure_box
  obtain ⟨t, vol⟩ := eventually_atBot.1 (tendsto_exp_atBot.eventually vol)
  have k := (isCompact_box (ι := Fin g.ℓ ⊕ Fin n) (exp t) 1).image continuous_pt
  obtain ⟨L, -, l⟩ := g.exists_length_le k (c := c * .ofReal (exp (-π))) (mul_ne_zero z (by positivity)) s (g.ρ t)
  refine l t (no _) le_rfl fun r m => ?_
  rw [Graph.ball, Measure.map_apply (by fun_prop) k.measurableSet, withDensity_apply']
  calc _ = ∫⁻ _ in box (exp r) 1, .ofReal (exp (-(g.m * r)) * exp (-(π * exp (-2 * r)) * exp r ^ 2)) ∂g.μ := ?_
    _ ≤ ∫⁻ z in box (exp r) 1, .ofReal (weight g.m r (arg z)) ∂g.μ := setLIntegral_mono (by fun_prop) fun z b => by
      simp only [weight, neg_mul]; gcongr; exact (norm_arg_le z).trans b.1
    _ ≤ ∫⁻ z in pt ⁻¹' (pt '' box (ι := Fin g.ℓ ⊕ Fin n) (exp t) 1), _ ∂g.μ := lintegral_mono_set fun z b => ⟨z, ⟨b.1.trans (exp_le_exp.2 m.2), b.2⟩, rfl⟩
  rw [setLIntegral_const, vol r m.2 (exp_pos r).le, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  simp only [← exp_nat_mul, neg_mul, mul_assoc π, ← exp_add, h.1]; simp

theorem Thin.above (h : g.Thin) (m : s ∉ range g.ρ) : ∃ b, IsBall S b ∧ b ≤ s ∧ ∀ t, g.ρ t ≤ b := (h.exists_lt s).elim fun _ l => g.above m l.le

theorem eq_zero (c : Covered S) (h : ∀ s, ∃ t, g.ρ t < s) (m : ∀ t, u ∈ S.stab (g.ρ t)) : u = 0 :=
  c.free fun s a b l => (h s).elim fun t k => m t a b (k.le.trans l)

theorem thin_of_first (c : Covered S) (h : ∀ s, ∃ t, g.ρ t < s) : g.Thin := not_not.1 fun no =>
  have ⟨y, z, _, m⟩ := g.hasLineAt no Nat.prime_two
  z (by simpa using congrArg finite (eq_zero c h (AddSubgroup.mem_iInf.1 (m 1))))

theorem Thin.injective (h : g.Thin) (c : Covered S) (z) (m : z ∈ g.H) (e : arg z = 0) : z = 0 := by
  have := pair_arg (g.waste_eq m)
  rw [← this, e] at m ⊢
  rw [eq_zero c h.exists_lt (g.mem_stab m)]; exact map_zero _

end Gap

end Grand.Chain.Blocks
