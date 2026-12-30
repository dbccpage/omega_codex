import Gln.GaussianModel.AllRanks.Chain.Blocks.Main

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Real

variable {n : ℕ}

section

open Module BallForms
open Matrix hiding vec exp_neg vec_add vec_smul

theorem rank_add_le_of_sq {ι : Type} [Fintype ι] {ℓ d j : ℕ} {f : Euc ι →ₗ[ℝ] Euc (Fin ℓ)} {A : Euc (Fin d) →ₗ[ℝ] Euc ι} {W : Submodule ℝ (Euc ι)}
    (sq : ∀ v, ∀ w ∈ W, ‖f (w + A v)‖ ^ 2 = ‖f w‖ ^ 2 + ‖v‖ ^ 2) (X : Matrix (Fin ℓ) (Fin j) ℝ) (mem : ∀ i, .toLp 2 (X.col i) ∈ W.map f) : X.rank + d ≤ ℓ := by
  have a : X.rank ≤ finrank ℝ (W.map f) := by
    rw [rank_eq_finrank_span_cols, ← (WithLp.linearEquiv 2 ℝ _).finrank_map_eq (W.map f)]
    exact Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨_, mem i, rfl⟩))
  have b := LinearMap.finrank_le_finrank_of_injective (f := (W.map f).subtype.coprod (f ∘ₗ A)) <| (injective_iff_map_eq_zero _).2 <| by
    rintro ⟨⟨_, w, m, rfl⟩, v⟩ (z : f w + f (A v) = 0)
    have := (sq v w m).symm
    rw [map_add, z, norm_zero, zero_pow two_ne_zero, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at this
    simpa [Subtype.ext_iff] using this
  simp only [finrank_prod, finrank_euclideanSpace_fin] at b
  omega

theorem Graph.First.exists_rank {γ : Graph (Fin n)} (h : γ.First) : ∃ j, ∃ b : BlurredBall n j, b.q.rank + γ.m ≤ γ.ℓ ∧
    ∃ c > 0, ∀ r, γ.ball r = ENNReal.ofReal c • (b.flow r).measure := by
  obtain ⟨A, W, inj, range, compl, sq⟩ := exists_frame _ _ h.real_eq_zero
  obtain ⟨j, e, mem, li, gen⟩ := exists_integral_basis γ.haar.isClosed h.eq_zero compl.disjoint
  obtain ⟨c, p, sh⟩ := γ.haar.lintegral_sheet h.eq_zero inj range
  let Λ := Fintype.linearCombination ℚ e
  let X : Matrix (Fin γ.ℓ ⊕ Fin n) (Fin j) ℝ := .of fun a i => (e i a).1
  let gf : Matrix (Fin n) (Fin j) Zhat := .of fun a i => ⟨_, mem_lattice_one.1 (mem i).2.2 (.inr a)⟩
  have iX : Function.Injective X.mulVec := mulVec_injective_iff.2 (li.map' (WithLp.linearEquiv 2 ℝ _).toLinearMap (LinearEquiv.ker _))
  have mH (t) : Λ t ∈ γ.H := γ.H.sum_mem (t := .univ) fun i _ => γ.H.smul_mem (t i) (mem i).1
  have mW (t) : real (Λ t) ∈ W := Submodule.sum_mem ((W.restrictScalars ℚ).comap real) fun i _ => Submodule.smul_mem _ _ (mem i).2.1
  have re (t) : real (Λ t) = .toLp 2 (X *ᵥ fun i => t i) := by
    ext a; simp [Λ, X, Fintype.linearCombination_apply, mulVec, dotProduct, Rat.smul_def, mul_comm]
  have fi (t) : finite (pt (Λ t)) = gf.map Zhat.subtype *ᵥ ratToFinite t := by
    ext a; simp [Λ, gf, pt, Fintype.linearCombination_apply, mulVec, dotProduct, Algebra.smul_def, mul_comm, Prod.snd_sum]
  have cast (m : Fin j → ℤ) : Λ (fun i => m i) = ∑ i, m i • e i := by simp only [Λ, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  have zero (t) (z : finite (Λ t) = 0) : t = 0 := by
    have := (re t).symm.trans (Submodule.disjoint_def.1 compl.disjoint _ ((γ.haar.mem_sheet h.eq_zero (mH t)).2 z).1 (mW t))
    simpa [funext_iff] using iX ((congrArg WithLp.ofLp this).trans (mulVec_zero X).symm)
  have iΛ := (injective_iff_map_eq_zero (finite ∘ₗ Λ)).2 zero
  have uniq (z) (m : z ∈ γ.H) : ∃! t, finite (Λ t) = finite z := by
    obtain ⟨x, m, w, f⟩ := exists_real_mem γ.haar.isClosed compl m
    obtain ⟨D, n, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
    obtain ⟨v, q⟩ := gen ((D : ℚ) • x) (γ.H.smul_mem _ m) (W.smul_of_tower_mem (D : ℚ) w) (by simpa [n] using smul_mem_lattice D l)
    exact iΛ.existsUnique_of_mem_range ⟨(D : ℚ)⁻¹ • fun i => (v i : ℚ), by rw [LinearMap.comp_apply, map_smul, cast, q, inv_smul_smul₀ (mod_cast n), f]⟩
  obtain ⟨k, left⟩ := exists_left_inverse gf fun t l => (gen _ (mH t) (mW t) (mem_lattice.2 (Sum.rec (fun a => by
    rw [show finite (Λ t) (.inl a) = 0 from congrFun (γ.waste_eq (mH t)) a]; exact zero_mem _) (mem_lattice.1 (mem_of_eq_of_mem (fi t) l))))).imp fun m q =>
      iΛ (congrArg finite ((cast m).trans q).symm)
  let U := toEuclideanLin.symm (part .inr ∘ₗ A)
  let b : BlurredBall n j := ⟨⟨X.toRows₂, X.toRows₁ᵀ * X.toRows₁, U * Uᵀ, rankCondition_iff_matrix.1 inferInstance _ _ _ _ left,
    posSemidef_conjTranspose_mul_self _, posSemidef_self_mul_conjTranspose _, by
      convert Matrix.PosDef.conjTranspose_mul_self X iX using 1; ext; simp [mul_apply]⟩, gf, k, left⟩
  have rank : b.q.rank + γ.m ≤ γ.ℓ := by
    rw [h.m_eq, show b.q.rank = _ from rank_transpose_mul_self X.toRows₁]
    exact_mod_cast rank_add_le_of_sq sq X.toRows₁ fun i => ⟨_, (mem i).2.1, rfl⟩
  refine ⟨j, b, rank, c, p, fun r => Measure.ext_of_lintegral _ fun F m => ?_⟩
  rw [γ.lintegral_ball m, γ.haar.lintegral_eq_tsum h.eq_zero mH uniq (by fun_prop), lintegral_smul_measure, BlurredBall.measure, lintegral_sum_measure, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  have cv : Continuous fun v => vec (b.pos (fun i => t i) + v) (b.fin t) := by fun_prop
  have cU := (toEuclideanLin U).continuous_of_finiteDimensional
  have G : gauss (b.flow r).q' = (gauss 1).map fun v => toEuclideanLin U (exp r • v) := by
    convert (map_gauss .one (exp r • U)).symm using 2
    · simp [b, BlurredBall.flow, flow, smul_smul, two_mul, exp_add]
    · ext1; simp
  have q : ‖part .inl (real (Λ t))‖ ^ 2 = b.quad fun i => t i := by
    rw [re, ← real_inner_self_eq_norm_sq, quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  rw [sh _ (by fun_prop), lintegral_smul_measure, lintegral_map m (by exact cv.measurable), G, lintegral_map (by exact m.comp cv.measurable) (by fun_prop)]
  refine congrArg _ (.trans ?_ (congrArg _ (lintegral_weight r (m.comp (cv.comp cU).measurable))))
  rw [smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun v => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine congrArg₂ (ENNReal.ofReal · * F ·) ?_ (ext_parts ?_ ((add_zero (finite (pt (Λ t)))).trans (fi t)))
  · rw [weight, show arg (Λ t + vec (A v) 0) = part .inl (real (Λ t) + A v) from rfl, sq v _ (mW t), q, h.m_eq]
    simp only [weight, ← exp_add, quad, BlurredBall.flow, flow, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring_nf
  · change part .inr (real (Λ t) + A v) = _ + toEuclideanLin U v
    rw [LinearEquiv.apply_symm_apply, re]; rfl

end

variable (R : Ball.Radii n)

theorem exists_graph_exponent (γ : Ball.Graph n) : ∃ δ : Graph (Fin n), δ.m = δ.ℓ - 2 ∧ ∀ s t, Ball.between γ.μ (variance s) (variance t) = δ.shell s t := by
  have := γ.haar.finite
  have h : IsHaar (γ.H.comap (arg.prod pt) ⊓ waste.ker).toAddSubgroup (γ.m.map pair) :=
    IsHaar.map ⟨γ.haar.isClosed, γ.haar.finite, γ.haar.ne_zero, γ.haar.ae_mem, γ.haar.map_add⟩ pair.toAddMonoidHom continuous_pair
      ((γ.haar.isClosed.preimage (continuous_arg.prodMk continuous_pt)).inter (isClosed_eq continuous_waste continuous_const))
      (le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun _ m => ⟨m, rfl⟩) fun _ m => ⟨_, m.1, pair_arg m.2⟩)
      fun _ k => ⟨_, k.image (continuous_arg.prodMk continuous_pt), fun _ _ m => ⟨_, m, rfl⟩⟩
  refine ⟨⟨γ.ℓ, γ.ℓ - 2, _, _, h.smul (c := (2 * π)⁻¹) (by positivity), (·.2)⟩, rfl, fun s t => Measure.ext_of_lintegral _ fun F m => ?_⟩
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

theorem cover_exponent (r) : IsBall (fwd R) r ∨ ∃ g : Gap (fwd R), g.m = g.ℓ - 2 ∧ r ∈ range g.ρ :=
  (em (r ∈ R.balls)).imp (isBall_of_mem R) fun m => by
    obtain ⟨γ, τ, mono, image, act, green⟩ := R.gap m
    obtain ⟨δ, two, e⟩ := exists_graph_exponent γ
    have onto : range variance = Ioi 0 := (range_subset_iff.2 variance_pos).antisymm fun t (p : 0 < t) =>
      ⟨log (4 * π * t) / 2, by rw [variance, mul_div_cancel₀ _ two_ne_zero, exp_log (by positivity)]; field_simp⟩
    rw [← onto, ← range_comp] at image
    refine ⟨⟨δ, τ ∘ variance, fun _ _ l => mono (variance_pos _) (variance_pos _) (variance_mono l), fun {k} z t => ?_,
      fun _ => (green _ (variance_pos _) _ (variance_pos _)).trans (e ..), fun {s} a => ?_⟩, two, image.ge (by simpa)⟩
    · refine (scale_apply R z).trans ((act _ _ (variance_pos t)).trans (congrArg τ ?_))
      rw [variance, variance, mul_add, exp_add, show 2 * log k = log ((k : ℝ) ^ 2) by simp, exp_log (by positivity), Units.val_mk0]; ring
    obtain ⟨b, i, ball⟩ := not_disjoint_iff.1 (mt (image.ge ·) a)
    have out (t) := disjoint_right.1 (image.le ⟨t, rfl⟩) ball
    exact ⟨b, isBall_of_mem R ball, (mem_uIcc.1 i).imp (fun l => ⟨l.2, fun t => le_of_not_ge fun k => out t (mem_uIcc_of_le l.1 k)⟩)
      fun l => ⟨l.1, fun t => le_of_not_ge fun k => out t (mem_uIcc_of_ge k l.2)⟩⟩

theorem exists_loose_fwd (z : n ≠ 0) : ∃ c : Loose n, c.fwd = fwd R :=
  have ⟨S, d⟩ := exists_dual_fwd R
  ⟨⟨fwd R, S, z, (covered R).begins z, (d.covered (covered R)).begins z, fun φ s t => by simpa only [neg_neg] using (d.transform (-t) (-s)).eq' φ,
    fun φ s t => (d.transform s t).eq φ⟩, rfl⟩

end Grand.Chain.Blocks
