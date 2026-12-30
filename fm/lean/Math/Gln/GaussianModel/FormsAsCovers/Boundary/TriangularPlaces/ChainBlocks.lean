import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison
import Gln.GaussianModel.AllRanks.Chain.Blocks.Main

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology Matrix Real
variable {n : ℕ}

theorem exists_dual_graph {ι : Type} [Fintype ι] (γ : Graph ι) : ∃ δ : Graph ι, δ.m = γ.ℓ - γ.m ∧ ∀ r (φ : Test ι ℝ), ∫ x, Test.mirror φ x ∂γ.ball r = ∫ x, φ x ∂δ.ball (-r) := by
  classical
  obtain ⟨ν, t, h⟩ := γ.haar.poisson
  let O : AddSubgroup (Fin γ.ℓ ⊕ ι → 𝔸) := (lattice _ 1).comap waste.toAddMonoidHom
  have o : IsOpen (O : Set (Fin γ.ℓ ⊕ ι → 𝔸)) := (isOpen_lattice one_ne_zero).preimage continuous_waste
  let P : Submodule ℚ (Fin γ.ℓ ⊕ ι → 𝔸) := ⟨(perp γ.H.toAddSubgroup).toAddSubmonoid, fun k ξ a u m => by
    rw [smul_dotProduct, ← dotProduct_smul]; exact a _ (γ.H.smul_mem k m)⟩
  let f : (Fin γ.ℓ ⊕ ι → 𝔸) →+ Fin γ.ℓ ⊕ ι → 𝔸 := (pair ∘ₗ arg.prod pt).toAddMonoidHom
  have c : Continuous f := continuous_pair.comp (continuous_arg.prodMk continuous_pt)
  have h' : IsHaar (P ⊓ waste.ker).toAddSubgroup ((ν.restrict O).map f) := by
    refine (h.restrict (O.isClosed_of_isOpen o) (h.pos (zero_mem _) (o.mem_nhds O.zero_mem)).ne').map f c
      (isClosed_perp.inter (isClosed_eq continuous_waste continuous_const)) (le_antisymm ?_ fun z m => ⟨z, ⟨m.1, ?_⟩, pair_arg m.2⟩) fun K k => ?_
    · rintro _ ⟨z, a, rfl⟩
      refine ⟨fun u m => .trans (congrArg psi (Finset.sum_congr rfl ?_)) (a.1 u m), rfl⟩
      rintro (i | i) -
      exacts [Prod.ext rfl (by simp [show (u (.inl i)).2 = 0 from congrFun (γ.waste_eq m) i]), rfl]
    swap
    · change waste z ∈ lattice _ 1; rw [show waste z = 0 from m.2]; exact zero_mem _
    refine ⟨_, (split _).symm.isCompact_preimage.2 ((k.image continuous_real).prod (((isCompact_lattice (q := 1)).prod (k.image (continuous_finite.comp continuous_pt))).image
      Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous)), fun z m a => ⟨⟨_, a, ?_⟩, (waste z, finite (pt z)), ⟨m.2, _, a, rfl⟩, ?_⟩⟩
    all_goals ext (i | i) <;> rfl
  refine ⟨⟨γ.ℓ, Fintype.card (Fin γ.ℓ) - γ.m, P ⊓ waste.ker, _, h', (·.2)⟩, by simp, fun r φ => ?_⟩
  obtain ⟨Φ, e⟩ := exists_weight_tensor (κ := Fin γ.ℓ) γ.m r φ
  rw [Graph.integral_ball _ (Test.continuous _), Graph.integral_ball _ φ.continuous]
  refine (integral_congr_ae (γ.haar.ae_mem.mono fun z m => ((e z).2 (γ.waste_eq m)).symm)).trans ((t.eq Φ).trans ?_)
  dsimp only
  rw [integral_map c.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_indicator o.measurableSet]
  congr with z; rw [(e z).1, ite_mul, zero_mul]; rfl

theorem exists_dual_gap {S S' : Radii n} (d : Dual S S') (g : Gap S) : ∃ g' : Gap S', g'.m = g.ℓ - g.m ∧ ∀ t, g'.ρ t = -g.ρ (-t) := by
  obtain ⟨δ, hm, e⟩ := exists_dual_graph g.toGraph
  refine ⟨⟨δ, fun t => -g.ρ (-t), fun _ _ l => neg_lt_neg (g.mono (neg_lt_neg l)), fun z t => ?_, fun l => ?_, fun {s} m => ?_⟩, hm, fun _ => rfl⟩
  · rw [d.scale, neg_inj, OrderIso.symm_apply_eq, g.scale_eq z]; simp
  · refine (S'.integrates _ _).ext (δ.integrates_shell _ _) fun φ => ?_
    rw [← (d.transform _ _).eq', neg_neg, neg_neg, g.green_eq (neg_le_neg l), g.integral_shell (Test.continuous _) (neg_le_neg l) (g.integrates_shell ..),
      δ.integral_shell φ.continuous l (δ.integrates_shell ..), ← intervalIntegral.integral_comp_neg]
    simp only [e, neg_neg]
  obtain ⟨b, h, o⟩ := g.ends (s := -s) fun ⟨t, e⟩ => m ⟨-t, by simp [e]⟩
  exact ⟨-b, d.isBall h, o.symm.imp (fun a => ⟨neg_le.1 a.1, fun _ => neg_le_neg (a.2 _)⟩) fun a => ⟨le_neg.1 a.1, fun _ => neg_le_neg (a.2 _)⟩⟩

theorem exists_true_graph (γ : Ball.Graph n) : ∃ δ : Graph (Fin n), δ.m = δ.ℓ - 2 ∧ (∀ z ∈ δ.H, pt z = 0 → arg z = 0) ∧
    ∀ s t, Ball.between γ.μ (variance s) (variance t) = δ.shell s t := by
  have := γ.haar.finite
  have h : IsHaar (γ.H.comap (arg.prod pt) ⊓ waste.ker).toAddSubgroup (γ.m.map pair) :=
    IsHaar.map ⟨γ.haar.isClosed, γ.haar.finite, γ.haar.ne_zero, γ.haar.ae_mem, γ.haar.map_add⟩ pair.toAddMonoidHom continuous_pair
      ((γ.haar.isClosed.preimage (continuous_arg.prodMk continuous_pt)).inter (isClosed_eq continuous_waste continuous_const))
      (le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun _ m => ⟨m, rfl⟩) fun _ m => ⟨_, m.1, pair_arg m.2⟩)
      fun _ k => ⟨_, k.image (continuous_arg.prodMk continuous_pt), fun _ _ m => ⟨_, m, rfl⟩⟩
  refine ⟨⟨γ.ℓ, γ.ℓ - 2, _, _, h.smul (c := (2 * π)⁻¹) (by positivity), (·.2)⟩, rfl, fun z m e => γ.eq_zero (by rw [← e]; exact m.1),
    fun s t => Measure.ext_of_lintegral _ fun F m => ?_⟩
  have e {F} (m : Measurable F) (t) : ∫⁻ x, F x ∂γ.μ t = ∫⁻ z, .ofReal (Ball.gaussianDensity t z.1) * F z.2 ∂γ.m := by
    rw [Ball.Graph.μ, lintegral_map m measurable_snd, lintegral_withDensity_eq_lintegral_mul _ (by unfold Ball.gaussianDensity; fun_prop) (by fun_prop)]; rfl
  have M : Measurable γ.μ := Measure.measurable_of_measurable_coe _ fun A a => by
    have i := (measurable_one (α := ENNReal)).indicator a
    simp only [← lintegral_indicator_one a, e i, Ball.gaussianDensity]; exact .lintegral_prod_right (by fun_prop)
  have d (r) : HasDerivAt variance _ r := (((hasDerivAt_id' r).const_mul 2).exp.div_const (4 * π))
  rw [Ball.between, Measure.lintegral_bind M.aemeasurable m.aemeasurable, Graph.lintegral_shell _ m,
    ← Continuous.image_Ioc_of_strictMono (by unfold variance; fun_prop) variance_mono,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc (fun r _ => (d r).hasDerivWithinAt) variance_mono.injective.injOn]
  refine lintegral_congr fun r => ?_
  dsimp only
  rw [e m, lintegral_smul_measure, lintegral_map (by fun_prop) continuous_pair.measurable, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun z => ?_
  rw [← mul_assoc, ← mul_assoc _ _ (F _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity)]
  congr 2
  rw [Ball.gaussianDensity, variance, mul_div_cancel₀ _ (by positivity), ← exp_mul, weight, arg_pair, show -((γ.ℓ - 2) * r) = 2 * r + 2 * r * (-γ.ℓ / 2) by ring, exp_add, neg_mul 2, Real.exp_neg]
  field_simp; ring

theorem cover (R : Ball.Radii n) (r) : IsBall (fwd R) r ∨ ∃ g : Gap (fwd R), g.m = g.ℓ - 2 ∧ (∀ z ∈ g.H, pt z = 0 → arg z = 0) ∧ r ∈ range g.ρ := by
  refine (em (r ∈ R.balls)).imp (isBall_of_mem R) fun m => ?_
  obtain ⟨γ, τ, mono, image, act, green⟩ := R.gap m
  obtain ⟨δ, hm, inj, e⟩ := exists_true_graph γ
  have onto : range variance = Ioi 0 := (range_subset_iff.2 variance_pos).antisymm fun t (p : 0 < t) =>
    ⟨log (4 * π * t) / 2, by rw [variance, mul_div_cancel₀ _ two_ne_zero, exp_log (by positivity)]; field_simp⟩
  rw [← onto, ← range_comp] at image
  refine ⟨⟨δ, τ ∘ variance, fun _ _ l => mono (variance_pos _) (variance_pos _) (variance_mono l), fun {k} z t => ?_,
    fun _ => (green _ (variance_pos _) _ (variance_pos _)).trans (e ..), fun {s} a => ?_⟩, hm, inj, image.ge (by simpa)⟩
  · refine (scale_apply R z).trans ((act _ _ (variance_pos t)).trans (congrArg τ ?_))
    rw [variance, variance, mul_add, exp_add, show 2 * log k = log ((k : ℝ) ^ 2) by simp, exp_log (by positivity), Units.val_mk0]; ring
  obtain ⟨b, i, ball⟩ := not_disjoint_iff.1 (mt (image.ge ·) a)
  have out (t) := disjoint_right.1 (image.le ⟨t, rfl⟩) ball
  exact ⟨b, isBall_of_mem R ball, (mem_uIcc.1 i).imp (fun l => ⟨l.2, fun t => le_of_not_ge fun k => out t (mem_uIcc_of_le l.1 k)⟩)
    fun l => ⟨l.1, fun t => le_of_not_ge fun k => out t (mem_uIcc_of_ge k l.2)⟩⟩

theorem exponent_le {S : Radii n} (g : Gap S) (inj : ∀ z ∈ g.H, pt z = 0 → arg z = 0) : g.m ≤ n := by
  obtain ⟨c, c0, top, box⟩ := g.haar.exists_measure_box
  obtain ⟨R, ⟨a, b⟩, p⟩ := (((box.and (((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).eventually box)).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  replace p : 0 < R := p
  have le : Module.finrank ℝ (Blocks.realPart g.H) ≤ n := by
    refine (LinearMap.finrank_le_finrank_of_injective (f := (Test.part Sum.inr).toLinearMap ∘ₗ (Blocks.realPart g.H).subtype)
      ((injective_iff_map_eq_zero _).2 fun u e => ?_)).trans_eq (by simp)
    have z (i) : u.1 (.inr i) = 0 := congrArg (· i) e
    have k := inj _ ((mem_realPart g.haar.isClosed).1 u.2) (funext fun i => Prod.ext (z i) rfl)
    ext (i | i); exacts [congrArg (· i) k, z i]
  refine le_trans ((rpow_le_rpow_left_iff one_lt_two).1 ?_) (Nat.cast_le.2 le)
  rw [rpow_natCast, ← mul_le_mul_iff_left₀ (pow_pos p (Module.finrank ℝ (Blocks.realPart g.H))), ← mul_pow, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← ENNReal.mul_le_mul_iff_right c0 top, ← b (by positivity), ENNReal.ofReal_mul (by positivity), mul_left_comm, ← a p.le]
  conv_rhs => rw [g.modulus 2 two_ne_zero, Measure.smul_apply, Measure.map_apply (continuous_const_smul _).measurable (isCompact_box ..).measurableSet]
  refine mul_le_mul_right (measure_mono fun x m => ?_) _
  rw [mem_preimage, Nat.cast_ofNat, two_smul]
  exact ⟨by grw [map_add, norm_add_le, m.1, two_mul], add_mem m.2 m.2⟩

theorem Blocked.congr {S S' : Radii n} (h : Blocked S) (e : S.green = S'.green) (k : ∀ r ≠ 0, ∀ s, S.scale r s = S'.scale r s) : Blocked S' := by
  have stab : S.stab = S'.stab := by ext s u; change (∀ _ _, _) ↔ ∀ _ _, _; rw [e]
  have ball {s} : IsBall S s → IsBall S' s := fun ⟨a, p, pp, l, f⟩ =>
    ⟨e ▸ stab ▸ a, p, pp, k p (mod_cast pp.ne_zero) s ▸ l, fun d no => k d (Nat.cast_ne_zero.2 fun z => no (by simp [z])) s ▸ f d no⟩
  exact fun s => (h s).imp ball fun ⟨g, h⟩ =>
    ⟨⟨g.toGraph, g.ρ, g.mono, fun z t => k _ z _ ▸ g.scale_eq z t, e ▸ g.green_eq, fun m => (g.ends m).imp fun _ => .imp_left ball⟩, h⟩

theorem whole_of_radii {c : Chain n} {R : Ball.Radii n} (e : c.fwd.1 = Blocks.fwd R) : Whole c := by
  obtain ⟨S, d⟩ := exists_dual_fwd R
  refine ⟨e ▸ fun s => (cover R s).imp_right fun ⟨g, _, inj, m⟩ => ⟨g, by linarith [exponent_le g inj], m⟩,
    .congr (S := S) (fun s => (cover R (-s)).imp (fun b => neg_neg s ▸ d.isBall b) fun ⟨g, hm, _, t, e⟩ => ?_) (funext₂ fun s t => ?_) fun r z s => ?_⟩
  · exact (S.integrates s t).ext (c.bwd.integrates s t) fun φ => by rw [← (d.transform s t).eq', ← e, c.dual, neg_neg, neg_neg]
  · obtain ⟨s, rfl⟩ := neg_surjective s
    rw [d.scale, ← e, show c.bwd.scale r (-s) = _ from scale_mirror c z s, neg_inj, OrderIso.symm_apply_eq, scale_inv c z]
  · obtain ⟨g', a, b⟩ := exists_dual_gap d g
    exact ⟨g', by simp [a, hm], -t, by simp [b, e]⟩

end FormsAsCovers.Boundary.Bars
