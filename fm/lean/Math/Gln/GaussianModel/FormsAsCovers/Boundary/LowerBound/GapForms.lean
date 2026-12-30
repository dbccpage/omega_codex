import Gln.GaussianModel.AllRanks.Chain.Blocks.InitialSegment
import Gln.GaussianModel.AllRanks.Chain.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Filter Topology Set Real Module BallForms
open Matrix hiding vec exp_neg vec_add vec_smul
variable {n j : ℕ}

structure HasForms (γ : Graph (Fin n)) (b : BlurredBall n j) (c : ℝ) : Prop where
  pos : 0 < c
  ball (r : ℝ) : γ.ball r = ENNReal.ofReal c • (b.flow r).measure
  sheet (r : ℝ) : ∫⁻ z in sheet γ.H, .ofReal (weight γ.m r (arg z)) ∂γ.μ = .ofReal c
  atoms : ∃ X : (Fin j → ℝ) →ₗ[ℝ] Euc (Fin γ.ℓ ⊕ Fin n), (∀ s, (part .inr (X s)).ofLp = b.g *ᵥ s) ∧
    (∀ s, ∀ w ∈ realPart γ.H, ‖part .inl (X s + w)‖ ^ 2 = b.quad s + ‖part .inl w‖ ^ 2) ∧ ∀ z ∈ γ.H, ∃ s, real z - X s ∈ realPart γ.H
  blur (ξ : Fin n → ℝ) : ∃ w ∈ realPart γ.H, (part .inr w).ofLp = b.q' *ᵥ ξ ∧ ‖part .inl w‖ ^ 2 = ξ ⬝ᵥ b.q' *ᵥ ξ

theorem exists_forms {γ : Graph (Fin n)} (h : γ.First) : ∃ (j : ℕ) (b : BlurredBall n j) (c : ℝ), HasForms γ b c := by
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
  have q (s) : ‖part .inl (.toLp 2 (X *ᵥ s))‖ ^ 2 = b.quad s := by
    rw [← real_inner_self_eq_norm_sq, quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  have iso (v) : ‖part .inl (A v)‖ ^ 2 = ‖v‖ ^ 2 := by simpa using sq v 0 (zero_mem _)
  refine ⟨j, b, c, p, fun r => Measure.ext_of_lintegral _ fun F m => ?_, fun r => ?_, ⟨(WithLp.linearEquiv 2 ℝ _).symm.1 ∘ₗ X.mulVecLin, fun _ => rfl, ?_, fun z m => ?_⟩, fun ξ => ?_⟩
  rotate_left
  · rw [sh _ (by fun_prop), ← mul_one (ENNReal.ofReal c), mul_assoc, one_mul]
    refine congrArg _ (.trans (lintegral_congr fun v => ?_) ((lintegral_weight (F := fun _ => 1) r measurable_const).trans (by simp)))
    rw [mul_one, weight, weight, ← iso, h.m_eq]; rfl
  · rw [← range]
    rintro s _ ⟨v, rfl⟩
    rw [← q, iso]
    refine sq v (.toLp 2 (X *ᵥ s)) ?_
    convert W.sum_mem (t := .univ) fun i _ => W.smul_mem (s i) (mem i).2.1 using 1
    ext a; simp [X, mulVec, dotProduct, mul_comm]
  · obtain ⟨t, e, -⟩ := uniq z m
    exact ⟨(t ·), by simpa [re] using show real (z - Λ t) ∈ realPart γ.H from ((γ.haar.mem_sheet h.eq_zero (sub_mem m (mH t))).2 (by simp [e])).1⟩
  · refine ⟨A (.toLp 2 (Uᵀ *ᵥ ξ)), range.le ⟨_, rfl⟩, ?_, ?_⟩
    · rw [← LinearMap.comp_apply, ← toEuclideanLin.apply_symm_apply (_ ∘ₗ A)]; exact mulVec_mulVec ξ U Uᵀ
    · rw [iso, ← real_inner_self_eq_norm_sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]; rfl
  rw [γ.lintegral_ball m, γ.haar.lintegral_eq_tsum h.eq_zero mH uniq (by fun_prop), lintegral_smul_measure, BlurredBall.measure, lintegral_sum_measure, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  have cv : Continuous fun v => vec (b.pos (fun i => t i) + v) (b.fin t) := by fun_prop
  have cU := (toEuclideanLin U).continuous_of_finiteDimensional
  have G : gauss (b.flow r).q' = (gauss 1).map fun v => toEuclideanLin U (exp r • v) := by
    convert (map_gauss .one (exp r • U)).symm using 2
    · simp [b, BlurredBall.flow, flow, smul_smul, two_mul, exp_add]
    · ext1; simp
  rw [sh _ (by fun_prop), lintegral_smul_measure, lintegral_map m (by exact cv.measurable), G, lintegral_map (by exact m.comp cv.measurable) (by fun_prop)]
  refine congrArg _ (.trans ?_ (congrArg _ (lintegral_weight r (m.comp (cv.comp cU).measurable))))
  rw [smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun v => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine congrArg₂ (ENNReal.ofReal · * F ·) ?_ (ext_parts ?_ ((add_zero (finite (pt (Λ t)))).trans (fi t)))
  · rw [weight, show arg (Λ t + vec (A v) 0) = part .inl (real (Λ t) + A v) from rfl, sq v _ (mW t), re, q, h.m_eq]
    simp only [weight, ← exp_add, quad, BlurredBall.flow, flow, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring_nf
  · change part .inr (real (Λ t) + A v) = _ + toEuclideanLin U v
    rw [LinearEquiv.apply_symm_apply, re]; rfl

def Weak (b : BlurredBall n j) (κ : ℝ) : Prop := ∀ s ξ, b.g *ᵥ s = b.q' *ᵥ ξ → b.quad s ≤ κ ^ 2 * (ξ ⬝ᵥ b.q' *ᵥ ξ)

theorem Weak.flow {b : BlurredBall n j} {κ} (h : Weak b κ) (a) : Weak (b.flow a) κ := fun s ξ e => by
  rw [SmoothedBallAction.quad_flow]
  grw [h s (exp (2 * a) • ξ) (e.trans (by rw [mulVec_smul]; exact smul_mulVec ..))]
  simp only [BlurredBall.flow, BallForms.flow, mulVec_smul, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, neg_mul, exp_neg]
  exact le_of_eq (by field_simp)

theorem Weak.exists_map {b : BlurredBall n j} {κ} (h : Weak b κ) (g : GL (Fin n) 𝔸) (z : b.q' ≠ 0) :
    ∃ b' : BlurredBall n j, b'.q' ≠ 0 ∧ Weak b' κ ∧ ∀ a, (b'.flow a).measure = (b.flow a).measure.map (g.1 *ᵥ ·) := by
  let f := (finiteGL g).1.mulVecLin.restrictScalars ℚ ∘ₗ b.fin
  let Λ := ((lattice (Fin n) 1).comap f.toAddMonoidHom).toIntSubmodule
  have : Λ.IsLattice ℚ := by
    refine ⟨?_, eq_top_iff.2 fun t _ => ?_⟩
    · obtain ⟨N, h⟩ := (eventually_subset_lattice ((isCompact_lattice (q := 1)).image (continuous_const.matrix_mulVec continuous_id : Continuous ((finiteGL g)⁻¹.1 *ᵥ ·)))).exists
      refine (Submodule.fg_range ((N : ℚ)⁻¹ • (Algebra.linearMap ℤ ℚ).compLeft (Fin j))).of_le fun t m => ?_
      exact (b.fin_mem_lattice.1 (h _ ⟨(finiteGL g).1 *ᵥ b.fin t, m, by simp only [id, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩)).imp fun _ => Eq.symm
    obtain ⟨N, o, h⟩ := (divisible_ne_zero.and (eventually_mem_lattice (f t))).exists
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 o)).1 <| Submodule.subset_span <|
      show f _ ∈ lattice _ 1 by simpa [o] using smul_mem_lattice N h
  let B : Module.Basis (Fin j) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ (by simpa using Submodule.IsLattice.finrank_of_pi ℚ Λ)
  let e := (B.extendOfIsLattice ℚ).equivFun.symm
  have E (t) : e t = ∑ i, t i • (B i).1 := by simp [e]
  let gf : Matrix (Fin n) (Fin j) Zhat := .of fun i k => ⟨f (B k) i, mem_lattice_one.1 (B k).2 i⟩
  have F (t) : gf.map Zhat.subtype *ᵥ ratToFinite t = f (e t) := by
    rw [E, map_sum]; simp only [map_smul]; ext i; simp [gf, mulVec, dotProduct, Algebra.smul_def, mul_comm]
  obtain ⟨γ, G⟩ : ∃ γ : GL (Fin j) ℝ, ∀ t, (γ.1 *ᵥ fun i => (t i : ℚ)) = fun i => (e t i : ℝ) :=
    ⟨GeneralLinearGroup.map (Rat.castHom ℝ) ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, by simp [← LinearMap.toMatrix'_comp],
      by simp [← LinearMap.toMatrix'_comp]⟩, fun t => funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [LinearMap.toMatrix'_mulVec]; rfl)⟩
  have Q (t) : t ⬝ᵥ (γ.1ᵀ * b.q * γ.1) *ᵥ t = b.quad (γ.1 *ᵥ t) := by rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  have q : (γ.1ᵀ * b.q * γ.1).PosSemidef := by simpa using b.q_nonneg.conjTranspose_mul_mul_same γ.1
  let A := b.toBallForms.act (realGL g)
  refine ⟨⟨⟨A.g * γ.1, _, A.q', b.rank_le, q, A.q'_nonneg, (BallForms.posDef_add_gram_iff q).2 fun t x y => ?_⟩, gf, Blocks.exists_left_inverse gf fun t m => ?_⟩,
    ?_, fun s ξ e => ?weak, SmoothedBallAction.map_measure_eq g e.toEquiv rfl (fun t => (Q _).trans (congrArg b.quad (G t))) (fun t => ?_) F⟩
  case weak =>
    have k : A.q' *ᵥ ξ = (realGL g).1 *ᵥ b.q' *ᵥ (realGL g).1ᵀ *ᵥ ξ := by simp only [mulVec_mulVec, ← mul_assoc]; rfl
    refine (Q s).trans_le ((h _ _ (mulVec_injective_of_isUnit (realGL g).isUnit (.trans (by simp only [mulVec_mulVec, ← Matrix.mul_assoc]; rfl) (e.trans k)))).trans_eq ?_)
    dsimp only; rw [k, dotProduct_mulVec ξ, mulVec_transpose]
  · exact mulVec_injective_of_isUnit γ.isUnit ((A.eq_zero_of_quad ((Q t).symm.trans x) (by rwa [mulVec_mulVec])).trans (mulVec_zero _).symm)
  · rw [F] at m
    refine ⟨B.repr ⟨e t, m⟩, e.injective ((congrArg Subtype.val (B.sum_repr ⟨e t, m⟩)).symm.trans ?_)⟩
    refine .trans ?_ (E _).symm; simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  · exact fun o => z ((realGL g).isUnit.mul_right_eq_zero.1 (((isUnit_transpose _).2 (realGL g).isUnit).mul_left_eq_zero.1 o))
  · rw [← mulVec_mulVec, G, mulVec_mulVec]; rfl

theorem Weak.smul {c : Chain n} {b : BlurredBall n j} {κ} (h : Weak b κ) (B : c.IsSmoothedChain b) (g : GL (Fin n) 𝔸) :
    ∃ b' : BlurredBall n j, (g • c).IsSmoothedChain b' ∧ Weak b' κ := by
  obtain ⟨ρ, B, -⟩ := B.2
  obtain ⟨b', z, weak, e⟩ := h.exists_map g B.ne_zero
  suffices (g • c).Blurs b' c.z ρ from have ⟨_, a⟩ := this.exists_centred; ⟨_, a.isBlurred, weak.flow _⟩
  refine ⟨B.pos, z, B.mono, B.lower, fun t t' φ => ?_, fun s m t t' => Radii.ae_move g one_pos (B.carried s m t t')⟩
  have := (c.carries_smul g).upto_eq
  simp only [OrderIso.refl_apply] at this
  simp only [e, integral_map_mulVec, ← B.upto_sub, this, sub_sub_sub_cancel_right]

theorem HasForms.isBlurred {c : Chain n} {g : Gap c.fwd.1} {b : BlurredBall n j} {z} (F : HasForms g.1 b z) (h : g.Thin) (cov : Covered c.fwd.1) :
    c.z = z ∧ ∃ a, c.IsSmoothedChain (b.flow a) := by
  have p := F.pos
  have r : range (fun t => g.ρ (t / z)) = range g.ρ := (Equiv.divRight₀ z p.ne').surjective.range_comp g.ρ
  suffices c.Blurs b z fun t => g.ρ (t / z) from have ⟨_, a⟩ := this.exists_centred; ⟨a.z_eq, _, a.isBlurred⟩
  refine ⟨p, h.q'_ne_zero cov c.dim_ne_zero p F.ball, g.mono.comp (strictMono_id.div_const p), r ▸ ?_, fun t t' φ => ?_, r ▸ fun s m t t' => ?_⟩
  · rintro _ s l ⟨t, rfl⟩
    exact not_not.1 fun m => have ⟨_, _, x, y⟩ := h.above m; (g.mono (lt_add_one t)).not_ge ((y _).trans (x.trans l))
  · wlog l : t ≤ t' generalizing t t'
    · rw [← neg_sub, this t' t (le_of_not_ge l), ← intervalIntegral.integral_symm]
    rw [c.upto_sub (g.mono.monotone (by gcongr)), g.green_eq (by gcongr), g.integral_shell φ.continuous (by gcongr) (g.integrates_shell ..),
      intervalIntegral.integral_comp_div (fun r => ∫ x, φ x ∂(b.flow r).measure) p.ne']
    simp [F.ball, p.le]
  obtain ⟨a, ball, x, y⟩ := h.above m
  filter_upwards [ae_mono (c.fwd.green_mono le_rfl (y _)) (ball.1 _)] with u i using c.stab_mono x i

end FormsAsCovers.Boundary.Lower
