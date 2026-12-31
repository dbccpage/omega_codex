import Gln.GaussianModel.AllRanks.Chain.Blocks.InitialSegment
import Gln.GaussianModel.AllRanks.Chain.Blocks.Tempered
import Gln.GaussianModel.AllRanks.Chain.Stabilizer
import Gln.GaussianModel.AllRanks.Ball.Radii

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Real

variable {n : ℕ} (R : Ball.Radii n) {s t : ℝ}

theorem bounded_green (s t) : Bounded (R.green s t) := fun _ k => have ⟨_, h⟩ := R.le_length k; ⟨_, h s t⟩

theorem continuous_green (φ : Test (Fin n) ℝ) : Continuous fun z : ℝ × ℝ => ∫ x, φ x ∂ R.green z.1 z.2 := by
  let P (t) := (∫ x, φ x ∂ R.green 0 t) - ∫ x, φ x ∂ R.green t 0
  have add {r s t} (h : r ≤ s) (k : s ≤ t) := R.green_add h k ▸ integral_add_measure ((bounded_green R r s).integrates φ) ((bounded_green R s t).integrates φ)
  have e {s t} (l : s ≤ t) : ∫ x, φ x ∂ R.green s t = P t - P s := by
    obtain a | a := le_total 0 s
    · simp [P, R.green_eq_zero a, R.green_eq_zero (a.trans l), add a l]
    obtain b | b := le_total 0 t
    · simp [P, R.green_eq_zero a, R.green_eq_zero b, add a b, add_comm]
    · simp [P, R.green_eq_zero a, R.green_eq_zero b, add l b]
  obtain ⟨A, -, h⟩ := exists_lintegral_le (Fin n)
  obtain ⟨C, b⟩ := R.le_length (isCompact_box 1 (φ.level : ℚ)⁻¹)
  have c : Continuous P := LipschitzWith.continuous <| .of_dist_le' (K := |φ.seminorm (n + 1) * A * C|) fun t s => by
    wlog l : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm t]; exact this s t (le_of_not_ge l)
    have := R.finite s t
    rw [dist_eq, dist_eq, ← e l, ← abs_mul, ← ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), ← enorm_eq_ofReal_abs]
    grw [enorm_integral_le_lintegral_enorm, h _ _ _ φ.level_pos.ne' (b s t) φ dvd_rfl, ← le_abs_self]; simp [mul_assoc]
  refine ((c.comp continuous_max).sub c.fst').congr fun z => ?_
  obtain l | l := le_total z.1 z.2
  · simp [l, e l]
  · simp [l, R.green_eq_zero l]

def scale (k : ℚ) : ℝ ≃o ℝ := if h : k = 0 then .refl ℝ else
  (R.act_mono (.mk0 k h)).orderIsoOfRightInverse _ (R.act (.mk0 k h)⁻¹) fun r => by rw [← R.act_mul, mul_inv_cancel, R.act_one]

theorem scale_apply {k} (h : k ≠ 0) : scale R k s = R.act (.mk0 k h) s := by simp [scale, h]

theorem exists_length {U} (o : U ∈ 𝓝 0) (M : ℕ) : ∃ L, ∀ s t, t - s = L → M ≤ R.green s t U :=
  have ⟨c, p, h⟩ := R.length_le o
  ⟨M / c, fun s t e => le_trans (by simp [e, mul_div_cancel₀ _ p.ne']) (h s t)⟩

theorem eq_top_of_nat {a : ENNReal} (h : ∀ M : ℕ, M ≤ a) : a = ⊤ := top_unique (ENNReal.iSup_natCast ▸ iSup_le h)

def fwd : Radii n where
  green := R.green
  add := R.green_add
  eq_zero := R.green_eq_zero
  pos l o := have ⟨_, p, h⟩ := R.length_le o; ((ENNReal.ofReal_pos.2 (mul_pos p (sub_pos.2 l))).trans_le (h ..)).ne'
  integrable φ s t := (bounded_green R s t).integrates φ
  continuous φ s := (continuous_green R φ).comp (.prodMk_right s)
  scale := scale R
  scale_mul a b s := by rw [scale_apply R a, scale_apply R b, scale_apply R (mul_ne_zero a b), ← R.act_mul, Units.mk0_mul]
  map_smul z s t := by rw [scale_apply R z, scale_apply R z]; exact R.green_act (.mk0 _ z) s t
  infinite o := eq_top_of_nat fun M => have ⟨L, h⟩ := exists_length R o M; le_iSup_of_le (-L) (h _ _ (by simp))

theorem exists_transform (s t) : ∃ ν, IsTransform (R.green s t) ν :=
  have : (R.green s t).IsNegInvariant := ⟨by simpa [R.act_neg] using! R.green_act (-1) s t⟩
  PosDef.exists_transform (fun _ => R.posDef s t) (bounded_green R s t)

theorem exists_dual_fwd : ∃ S, Dual (fwd R) S := by
  choose ν h using exists_transform R
  have i (s t) := (h s t).right
  have f (s t) := (i s t).finite
  let σ (k) : ℝ ≃o ℝ := (OrderIso.neg ℝ).trans (((scale R k).symm.dual).trans (OrderIso.neg ℝ).symm)
  have e (k s) : σ k s = -(scale R k).symm (-s) := rfl
  refine ⟨{ green s t := ν (-t) (-s), scale := σ, integrable φ _ _ := i _ _ φ
            add := ?_, eq_zero := ?_, pos := ?_, continuous := ?_, scale_mul := ?_, map_smul := ?_, infinite := ?_ },
    fun _ _ => (h ..).symm, fun k s => (e ..).trans (by rw [neg_neg]; rfl)⟩
  · refine fun a b => Integrates.ext (fun φ => (i _ _ φ).add_measure (i _ _ φ)) (i _ _) fun φ => ?_
    rw [add_comm, integral_add_measure (i _ _ φ) (i _ _ φ)]
    simp only [← (h _ _).eq, ← R.green_add (neg_le_neg b) (neg_le_neg a), integral_add_measure ((h _ _).left _) ((h _ _).left _)]
  · exact fun l => ext_of_test fun φ _ _ => by simp [← (h _ _).eq, R.green_eq_zero (neg_le_neg l)]
  · intro s t U l o z
    obtain ⟨V, v, C, b⟩ := exists_le_transform o
    exact (fwd R).pos (neg_lt_neg l) v (by simpa [z] using! b _ _ (h (-t) (-s)))
  · intro φ s; simp only [← (h _ _).eq]; exact (continuous_green R _).comp (continuous_neg.prodMk continuous_const)
  · intro k l a b s
    rw [e, e, e, neg_inj, neg_neg, OrderIso.symm_apply_eq, mul_comm]; exact .symm (((fwd R).scale_mul b a _).trans (by simp [fwd]))
  · intro k z s t
    have c := (continuous_const_smul k).aemeasurable (μ := ν (-t) (-s))
    refine Integrates.ext (fun φ => (integrable_map_measure φ.continuous.aestronglyMeasurable c).2 ((i _ _ _).congr (.of_forall (shrink_apply z φ)))) (i _ _) fun φ => ?_
    have := (fwd R).map_smul z ((scale R k).symm (-t)) ((scale R k).symm (-s))
    simp only [fwd, OrderIso.apply_symm_apply] at this
    simp only [integral_map c φ.continuous.aestronglyMeasurable, ← shrink_apply z, ← (h _ _).eq, e, neg_neg, mirror_shrink z, ← this]
    rw [integral_map (continuous_const_smul k).aemeasurable (Test.continuous _).aestronglyMeasurable]; simp [shrink_apply, z]
  intro U o
  obtain ⟨V, v, C, b⟩ := exists_le_transform o
  have : ENNReal.ofReal C * ⨆ s, ν (-0) (-s) U = ⊤ := eq_top_of_nat fun M =>
    have ⟨L, l⟩ := exists_length R v M
    (l (-0) (- -L) (by simp)).trans ((b _ _ (h _ _)).trans (mul_le_mul_right (le_iSup (fun s => ν (-0) (-s) U) (-L)) _))
  exact ((ENNReal.mul_eq_top.1 this).resolve_right (by simp)).2

theorem isBall_of_mem (m : s ∈ R.balls) : IsBall (fwd R) s := by
  obtain ⟨H, a, b⟩ := R.group m
  refine ⟨fun r => (a r).mono b, ?_⟩
  have neg (k : ℚ) (z : -k ≠ 0) : R.act (.mk0 _ z) s = R.act (.mk0 k (neg_ne_zero.1 z)) s := by rw [← R.act_neg (R.act (.mk0 k _) s), ← R.act_mul]; congr 1; ext; simp
  let G (L : LowerSet ℝ) : AddSubgroup ℚ :=
    { carrier := {k | ∀ z : k ≠ 0, R.act (.mk0 k z) s ∈ L}
      zero_mem' := by simp
      neg_mem' h z := neg _ z ▸ h _
      add_mem' {k l} a b := by
        obtain rfl | x := eq_or_ne k 0
        · rwa [zero_add]
        obtain rfl | y := eq_or_ne l 0
        · rwa [add_zero]
        exact fun z => L.lower (R.act_add (k := .mk0 k x) (l := .mk0 l y) m rfl) (max_rec' _ (a x) (b y)) }
  have le (d : ℕ) : (d : ℚ) ∈ G (.Iic s) := by simpa using (G (.Iic s)).nsmul_mem (x := 1) (fun _ => by simp [R.act_one]) d
  obtain ⟨g, e⟩ := Int.subgroup_cyclic ((G (.Iio s)).comap (Int.castAddHom ℚ))
  have e (d : ℕ) : (d : ℚ) ∈ G (.Iio s) ↔ g.natAbs ∣ d := by
    rw [← Int.dvd_natCast, ← Int.mem_zmultiples_iff, AddSubgroup.zmultiples_eq_closure, ← e]; rfl
  obtain ⟨p, pp, dv⟩ := Nat.exists_prime_and_dvd (n := g.natAbs) fun o => by simpa [R.act_one] using (e 1).2 o.dvd one_ne_zero
  have p0 : (p : ℚ) ≠ 0 := mod_cast pp.ne_zero
  refine ⟨p, pp, (scale_apply R p0).trans_le (le p p0), fun d no => ?_⟩
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => no (z ▸ dvd_zero p)
  exact (scale_apply R z).trans (eq_of_le_of_not_lt (le d z) fun l => no (dv.trans ((e d).1 fun _ => l)))

def variance (r : ℝ) : ℝ := exp (2 * r) / (4 * π)

theorem variance_pos (r) : 0 < variance r := by unfold variance; positivity

theorem variance_mono : StrictMono variance := fun _ _ _ => by unfold variance; gcongr

theorem exists_graph (γ : Ball.Graph n) : ∃ δ : Graph (Fin n), ∀ s t, Ball.between γ.μ (variance s) (variance t) = δ.shell s t := by
  have := γ.haar.finite
  have h : IsHaar (γ.H.comap (arg.prod pt) ⊓ waste.ker).toAddSubgroup (γ.m.map pair) :=
    IsHaar.map ⟨γ.haar.isClosed, γ.haar.finite, γ.haar.ne_zero, γ.haar.ae_mem, γ.haar.map_add⟩ pair.toAddMonoidHom continuous_pair
      ((γ.haar.isClosed.preimage (continuous_arg.prodMk continuous_pt)).inter (isClosed_eq continuous_waste continuous_const))
      (le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun _ m => ⟨m, rfl⟩) fun _ m => ⟨_, m.1, pair_arg m.2⟩)
      fun _ k => ⟨_, k.image (continuous_arg.prodMk continuous_pt), fun _ _ m => ⟨_, m, rfl⟩⟩
  refine ⟨⟨γ.ℓ, γ.ℓ - 2, _, _, h.smul (c := (2 * π)⁻¹) (by positivity), (·.2)⟩, fun s t => Measure.ext_of_lintegral _ fun F m => ?_⟩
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
  rw [Ball.gaussianDensity, variance, mul_div_cancel₀ _ (by positivity), ← exp_mul, weight, arg_pair, show -((γ.ℓ - 2) * r) = 2 * r + 2 * r * (-γ.ℓ / 2) by ring, exp_add, neg_mul 2, exp_neg]
  field_simp; ring

theorem covered : Covered (fwd R) where
  transform := exists_transform R
  free h := R.free fun s t => h s s t le_rfl
  spans {ξ} h := by
    have all (x) : psi (x ⬝ᵥ ξ) = 1 := not_not.1 fun z => (R.dense (isOpen_ne_fun (f := fun x => psi (x ⬝ᵥ ξ)) (by fun_prop) continuous_const) ⟨x, z⟩ 0).elim fun t a => a (h 0 t)
    exact (perp_perp (H := ⊥) isClosed_singleton).le fun u _ => dotProduct_comm u ξ ▸ all u
  cover r := (em (r ∈ R.balls)).imp (isBall_of_mem R) fun m => by
    obtain ⟨γ, τ, mono, image, act, green⟩ := R.gap m
    obtain ⟨δ, e⟩ := exists_graph γ
    have onto : range variance = Ioi 0 := (range_subset_iff.2 variance_pos).antisymm fun t (p : 0 < t) =>
      ⟨log (4 * π * t) / 2, by rw [variance, mul_div_cancel₀ _ two_ne_zero, exp_log (by positivity)]; field_simp⟩
    rw [← onto, ← range_comp] at image
    refine ⟨⟨δ, τ ∘ variance, fun _ _ l => mono (variance_pos _) (variance_pos _) (variance_mono l), fun {k} z t => ?_,
      fun _ => (green _ (variance_pos _) _ (variance_pos _)).trans (e ..), fun {s} a => ?_⟩, image.ge (by simpa)⟩
    · refine (scale_apply R z).trans ((act _ _ (variance_pos t)).trans (congrArg τ ?_))
      rw [variance, variance, mul_add, exp_add, show 2 * log k = log ((k : ℝ) ^ 2) by simp, exp_log (by positivity), Units.val_mk0]; ring
    obtain ⟨b, i, ball⟩ := not_disjoint_iff.1 (mt (image.ge ·) a)
    have out (t) := disjoint_right.1 (image.le ⟨t, rfl⟩) ball
    exact ⟨b, isBall_of_mem R ball, (mem_uIcc.1 i).imp (fun l => ⟨l.2, fun t => le_of_not_ge fun k => out t (mem_uIcc_of_le l.1 k)⟩)
      fun l => ⟨l.1, fun t => le_of_not_ge fun k => out t (mem_uIcc_of_ge k l.2)⟩⟩

theorem _root_.Grand.Ball.Radii.exists_loose (z : n ≠ 0) : ∃ c : Loose n, c.fwd.green = R.green :=
  have ⟨S, d⟩ := exists_dual_fwd R
  ⟨⟨fwd R, S, z, (covered R).begins z, (d.covered (covered R)).begins z, fun φ s t => by simpa only [neg_neg] using (d.transform (-t) (-s)).eq' φ,
    fun φ s t => (d.transform s t).eq φ⟩, rfl⟩

end Grand.Chain.Blocks
