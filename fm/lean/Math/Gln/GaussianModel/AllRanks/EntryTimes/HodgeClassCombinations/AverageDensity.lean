import Gln.GaussianModel.AllRanks.EntryTimes.HodgeClassCombinations.ShortAtomCount
import Gln.GaussianModel.AllRanks.Chart.Cover
import Gln.GaussianModel.AllRanks.TestFunctions.Poisson

noncomputable section

namespace Grand.Entry

open Real Filter Matrix Tube MeasureTheory Limit
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {N : Window} {β ψ : 𝓢(Euc (Fin n), ℝ)} {b ρ L : ℝ}

theorem fits_average : N.Fits (average N ψ b ρ) := by
  classical
  refine ⟨fun {x} h => by_contra fun m => h (by simp [average, Test.cell_apply, NeZero.ne, m]), fun {x y} e m => ?_⟩
  have := add_mem_cancel_left (N.inCell_zero.2 m).mem (y := 𝔸.finite y)
  rw [sub_add_cancel] at this
  simp [average, Test.cell_apply, NeZero.ne, e, this]

section

variable (transform : ∀ ξ, ψ ξ = (𝓕 (fun u => (β u : ℂ)) ξ).re)

include transform

theorem integral_transform : ∫ ξ, ψ ξ = β 0 := by
  let f := β.postcompCLM Complex.ofRealCLM
  have := congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) 0
  simp only [fourierInv_eq, inner_zero_right, AddChar.map_zero_eq_one, one_smul] at this
  simp only [transform]
  exact (integral_re (𝓕 f).integrable).trans (congrArg Complex.re this)

theorem hasSum_transform (pos : β 0 ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (h : ∀ m (ξ : Euc (Fin n)), Aᵀ *ᵥ ξ = pt m → β ξ ≠ 0 → m = 0) :
    HasSum (fun m => ψ (.toLp 2 (A *ᵥ pt m))) (β 0 / |A.det|) := by
  have det : (toEuclideanLin Aᵀ).det = A.det := by simp
  let E := ((toEuclideanLin Aᵀ).equivOfDetNeZero (det ▸ hA)).toContinuousLinearEquiv
  have hE : ⇑E = ⇑(toEuclideanLin Aᵀ) := rfl
  let f := (subst E.symm β).postcompCLM Complex.ofRealCLM
  have hf (u) : f u = β (E.symm u) := rfl
  have P := (Schwartz.poisson f).trans <| tsum_eq_single 0 fun m ne => by_contra fun z =>
    ne (h m (E.symm (.toLp 2 (pt m))) (congrArg WithLp.ofLp (E.apply_symm_apply _)) (Complex.ofReal_ne_zero.1 z))
  rw [hf, show (WithLp.toLp 2 fun i => ((0 : Fin n → ℤ) i : ℝ)) = 0 by ext; simp, map_zero] at P
  have S := (by_contra fun z => Complex.ofReal_ne_zero.2 pos (P.symm.trans (tsum_eq_zero_of_not_summable z)) : Summable _).hasSum_iff.2 P
  refine ((Complex.hasSum_re S).div_const |A.det|).congr_fun fun m => ?_
  have e := integral_map_equiv (μ := volume) E.toHomeomorph.toMeasurableEquiv fun v => 𝐞 (-inner ℝ v (WithLp.toLp 2 (pt m))) • f v
  rw [show ⇑E.toHomeomorph.toMeasurableEquiv = ⇑(toEuclideanLin Aᵀ) from hE, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (det ▸ hA),
    integral_smul_measure, det, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at e
  rw [transform, div_eq_inv_mul, ← smul_eq_mul, ← Complex.smul_re]
  refine congrArg Complex.re (Eq.trans ?_ e.symm)
  rw [fourier_eq]
  congr 1 with v
  congr 1
  · simp [inner_eq_dot, toLpLin_apply, dotProduct_mulVec, mulVec_transpose]
  · rw [hf, ← hE, E.symm_apply_apply]

theorem mass_average (support : ∀ {u}, β u ≠ 0 → ‖u‖ ≤ 1) (pos : β 0 ≠ 0) {B : AtomicBall n N} (sharp : B.IsSharp) (spans : B.Spans L) (hρ : 0 < ρ)
    (l : L < ρ ^ 2) : B.mass (average N ψ (β 0 * N.den ^ n)⁻¹ ρ) = B.density := by
  classical
  obtain ⟨f, rfl, A, det, cols⟩ := spans
  obtain ⟨q, q'⟩ := (AtomicBall.isSharp_ball f).1 sharp
  have d1 := Ample.Inner.one_le_den N
  have g : f.g.det ≠ 0 := by simpa [q] using f.posDef.det_pos.ne'
  have S := hasSum_transform transform pos (A := (ρ * N.den)⁻¹ • f.g) (by rw [det_smul]; positivity) fun m ξ e z =>
    eq_zero_of_vecMul_eq_zero det <| funext fun i => by
      have e : ((m ᵥ* A) i : ℝ) = ξ ⬝ᵥ f.g *ᵥ pt (A.col i) / (ρ * N.den) := by
        rw [div_eq_inv_mul, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec, ← mulVec_transpose _ ξ.ofLp, e]
        simp [vecMul, dotProduct]
      have c := cols i
      rw [BallForms.Q, q, q', quad_form_sharp] at c
      have := dot_nonneg (f.g *ᵥ pt (A.col i))
      have : ((m ᵥ* A) i : ℝ) ^ 2 < 1 := by
        grw [e, div_pow, dot_sq_le_dot, ← norm_sq_eq_dot, support z, ← d1, div_lt_one (by positivity)]
        linarith
      exact Int.abs_lt_one_iff.1 ((sq_lt_one_iff_abs_lt_one _).1 (mod_cast this))
  have T := S.mul (hasSum_fintype fun _ : f.tors => (1 : ℝ)) (summable_mul_of_summable_norm (g := fun _ : f.tors => (1 : ℝ)) S.summable.norm .of_finite)
  rw [AtomicBall.mass_ball, AtomicBall.density_ball, Coord.density_sharp (x := f.coords) q q']
  refine (tsum_congr fun a => ?_).trans ((T.mul_left ((β 0 * N.den ^ n)⁻¹ / ρ ^ n)).tsum_eq.trans ?_)
  · simp only [BallForms.m, BallForms.quad, q, q', BallForms.gauss_zero, integral_dirac, average_point N ψ hρ, zero_mulVec, dotProduct_zero, mul_zero,
      exp_zero, one_mul, mul_one, add_zero, BallForms.pos_apply]
    congr 2 with i
    simp [mulVec, dotProduct, Finset.mul_sum, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · simp only [det_smul, abs_mul, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, BallForms.coords_g]
    rw [abs_of_pos (a := _ ^ n) (by positivity), inv_pow, mul_pow]
    field_simp

end

variable (N) in
structure Averages (φ : Test (Fin n) ℝ) (C : ℕ) (r X : ℝ) : Prop where
  le : r ≤ X
  fits : N.Fits φ
  nonneg (x) : 0 ≤ φ x
  zero_lt : φ 0 < 2⁻¹
  early {c : Chain n} (A : Atoms c N) {s t t₀ : ℝ} : s ≤ r → Ample.Central s (c.ball N t₀) → t₀ ∈ c.times N.mod → t ≤ t₀ → 2⁻¹ < A.theta φ t →
    t₀ - t ≤ stay N (big s ^ C) c
  late {c : Chain n} (A : Atoms c N) {s t t₀ θ : ℝ} : s ≤ r → Ample.Central s (c.ball N t₀) → t ∈ c.times N.mod → spread c t ≤ 1 →
    HasSum (fun a => φ (N.point (A.addr a)) * A.jump t a) θ → θ < 2 → t - t₀ ≤ X * c.z + stay N (big s ^ C) c
  moderate {c : Chain n} {t} : c.z = 0 → c ∈ Omega N r → t ∈ c.times N.mod → c.mass N.mod t φ < 2 → Moderate X (c.ball N t)
  step_eq {c : Chain n} {t} : c.z = 0 → c ∈ Omega N r → t ∈ c.times N.mod → step (c.mass N.mod t φ) = step (c.ball N t).density

variable (N) in
theorem exists_averages (hn : n ≠ 0) (support : ∀ {u}, β u ≠ 0 → ‖u‖ ≤ 1) (transform : ∀ ξ, ψ ξ = (𝓕 (fun u => (β u : ℂ)) ξ).re) (nonneg : ∀ u, 0 ≤ ψ u)
    (pos : 0 < ψ 0) : ∃ C ≥ 1, ∃ b > 0, ∀ {r ρ X : ℝ}, big r ^ C ≤ ρ → ρ ≤ X → Averages N (average N ψ b ρ) C r X := by
  have β0 : 0 < β 0 := integral_transform transform ▸ integral_pos_of_integrable_nonneg_nonzero ψ.continuous ψ.integrable nonneg pos.ne'
  have d1 := Ample.Inner.one_le_den N
  have hb : 0 < (β 0 * N.den ^ n)⁻¹ := by positivity
  obtain ⟨K, shape⟩ := AtomicBall.exists_shapeLE n
  obtain ⟨D, D0, sparse, dense, large⟩ := ((eventually_ne_atTop 0).and <| (eventually_theta_le N ψ hb.le).and <| (eventually_le_theta N ψ hb nonneg pos).and
    (eventually_le_pow fun _ => max N.size (4 * (β 0 * N.den ^ n)⁻¹ * ψ 0))).exists
  have two (s) : 2 ≤ big s ^ 5 := (two_le_big s).trans (le_self_pow₀ (one_le_big s) (by decide))
  have l₁ (s) : s ≤ big s ^ 5 := (le_big s).trans (le_self_pow₀ (one_le_big s) (by decide))
  have l₂ (s) : big s ^ 5 ≤ (big s ^ 5) ^ D := le_self_pow₀ (by linarith [two s]) D0
  have l₃ (s) : (big s ^ 5) ^ D ≤ ((big s ^ 5) ^ D) ^ 2 := le_self_pow₀ (by linarith [two s, l₂ s]) two_ne_zero
  obtain ⟨C, C1, l₄, l₅⟩ : ∃ C ≥ 1, (∀ s, ((big s ^ 5) ^ D) ^ 2 ≤ big s ^ C) ∧ ∀ s, (((big s ^ 5) ^ D) ^ 2) ^ K ≤ big s ^ C := by
    simp only [← pow_mul]
    exact ⟨5 * D * 2 + 5 * D * 2 * K, by omega, fun s => big_pow_le s (by omega), fun s => big_pow_le s (by omega)⟩
  have le_stay {c : Chain n} {s t t' : ℝ} (ht : t' ∈ c.times N.mod) (a : (c.ball N t).Spans (((big s ^ 5) ^ D) ^ 2))
      (b : (c.ball N t').Spaced (((big s ^ 5) ^ D) ^ 2)) (sp : spread c t' ≤ big s) : t' - t ≤ stay N (big s ^ C) c := by
    rw [Tube.stay_eq]
    refine le_trans (by simp) (measureReal_mono (s₁ := Set.Icc t t') (fun u m => ?_) (volume_heightLE c N _))
    have hu := c.isLowerSet_times _ m.2 ht
    refine ⟨hu, ((shape N _ _ (by linarith [two s, l₂ s, l₃ s]) (.inl ⟨(precedes ht m.2).spaced (sq_nonneg _) b, (precedes hu m.1).spans a⟩)).mono (l₅ s)).heightLE
      fun ξ => ?_⟩
    have := dot_nonneg ξ
    grw [q'_ball, Ample.Inner.quad_le_trace (blur_nonneg c u), (sqrt_le_iff.1 ((spread_mono c m.2).trans sp)).2, big_pow_le s (by decide : 2 ≤ 5), l₂, l₃, l₄]
  refine ⟨C, C1, _, hb, fun {r ρ X} rρ ρX => ?_⟩
  have ρ2 : 2 ≤ ρ := by linarith [two r, l₂ r, l₃ r, l₄ r]
  have hρ : 0 < ρ := by linarith
  have r0 := big_pos r
  have wide {s} (p : 0 < s) (l : s ≤ r) : (big s ^ 5) ^ D ≤ ρ := by
    have := big_pos s
    grw [show big s ≤ big r from max_le_max le_rfl (abs_le_abs_of_nonneg p.le l), l₃, l₄, rρ]
  obtain ⟨size, small⟩ := max_le_iff.1 (large _ (two r))
  refine ⟨by linarith [l₁ r, l₂ r, l₃ r, l₄ r], fits_average, fun x => ?_, ?_, fun {c} A s t t₀ sr cen h₀ l lt => ?_, fun {c} A s t t₀ θ sr cen ht sp sum lt => ?_,
    fun {c t} s ⟨t₀, h₀, H⟩ ht lt => ?_, fun {c t} s ⟨t₀, h₀, H⟩ ht => ?_⟩
  · have := nonneg (ρ⁻¹ • 𝔸.real x)
    rw [average, Test.smul_apply, Test.cell_apply _ _ (inv_ne_zero N.den_ne_zero), stretch_apply hρ.ne']
    positivity
  · grw [← N.point_zero, average_point N ψ hρ, Prod.fst_zero, smul_zero, ← le_self_pow₀ (a := ρ) (by linarith) hn, div_mul_eq_mul_div, div_lt_iff₀ hρ]
    linarith [l₃ r, l₄ r]
  · have spaced : (c.ball N t₀).Spaced (big s ^ 5) := (Ample.Inner.spaced_of_moderate cen.pos cen.moderate).mono <| by
      have := cen.pos
      have := two_le_big s
      calc _ ≤ big s ^ 2 * (1 + big s ^ 2) := by gcongr <;> exact le_big s
        _ ≤ big s ^ 2 * big s ^ 3 := by gcongr; nlinarith only [this, sq_nonneg (big s)]
        _ = _ := by ring
    exact le_stay h₀ (by_contra fun h => lt.not_ge (sparse A (c.isLowerSet_times _ l h₀) (two s) (wide cen.pos sr)
      ((precedes h₀ l).spaced (by linarith [two s]) spaced) h)) (spaced.mono ((l₂ s).trans (l₃ s))) (((A.moderate_iff h₀).1 cen.moderate).1.trans (le_big s))
  · have hz := c.z_nonneg
    grw [← ρX]
    obtain l | l := le_or_gt (t - ρ * c.z) t₀
    · linarith [Tube.stay_nonneg N (big s ^ C) c]
    have le : t - ρ * c.z ≤ t := sub_le_self _ (by positivity)
    have ht' := c.isLowerSet_times _ le ht
    obtain spans | blur := cen.late
    · linarith [le_stay ht' (spans.mono (by grw [← l₃, ← l₂, ← l₁])) (dense A ht' (two s) hρ ((spread_mono c le).trans sp)
        (((precedes ht' l.le).spans spans).mono (l₁ s)) (by rwa [sub_add_cancel]) lt) (((spread_mono c le).trans sp).trans (one_le_big s))]
    rw [q'_ball, ← sq_sqrt (blur_nonneg c t₀).trace_nonneg, ← spread] at blur
    have p := (z_cases c).resolve_left fun s => by norm_num [spread_of_sharp s] at blur
    have sp0 := spread_pos p t₀
    have : s ≤ (t - t₀) / c.z := by grw [l₁ s, l₂, wide cen.pos sr, le_div_iff₀ p]; linarith
    grw [spread_eq c t t₀, ← add_one_le_exp, ← this] at sp
    nlinarith only [sp, blur, sp0, mul_pos cen.pos sp0]
  · obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
    refine Ample.Inner.moderate_of_spaced (R := ((big r ^ 5) ^ D) ^ 2) (by linarith) (sq_nonneg _) ?_ (by simp [q'_of_sharp s, sq_nonneg])
      (by grw [den_le_size, size, ← sq, l₄, rρ, ρX])
    obtain l | l := le_total t t₀
    · exact (precedes h₀ l).spaced (sq_nonneg _) (H.shapeLE.spaced.mono (by grw [← l₃, ← l₂, ← l₁]))
    · exact dense A ht (two r) hρ (by simp [spread_of_sharp s]) ((precedes ht l).spans (H.shapeLE.spans.mono (l₁ r)))
        (by simpa only [s, mul_zero, add_zero] using A.hasSum_of_sharp s ht fits_average) lt
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  by_cases spans : (c.ball N t).Spans (big r ^ C)
  · rw [c.mass_eq_ball N ht fits_average, mass_average transform support β0.ne' (isSharp_of_z s N t) spans hρ (by nlinarith only [rρ, ρ2])]
  have l : t ≤ t₀ := le_of_not_ge fun l => spans ((precedes ht l).spans (H.shapeLE.spans.mono (by grw [← l₄, ← l₃, ← l₂, ← l₁])))
  have spaced := (precedes h₀ l).spaced (by linarith [two r]) (H.shapeLE.spaced.mono (l₁ r))
  rw [step_eq_one, step_eq_one]
  · exact le_of_not_ge fun h => spans ((shape N _ _ (by linarith [two r, l₂ r, l₃ r]) (.inr (.inl
      ⟨spaced.mono ((l₂ r).trans (l₃ r)), size.trans (l₃ r), by grw [← h, ← l₃, ← l₂, ← two]; norm_num⟩))).spans.mono (l₅ r))
  · rw [← (A.hasSum_of_sharp s ht fits_average).tsum_eq]
    exact (sparse A ht (two r) (by linarith [l₃ r, l₄ r]) spaced fun h => spans (h.mono (l₄ r))).trans (by norm_num)

end Grand.Entry
