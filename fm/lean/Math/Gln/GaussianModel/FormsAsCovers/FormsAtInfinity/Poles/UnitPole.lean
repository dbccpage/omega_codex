import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.BallMass
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.GraphNeighbourhood

noncomputable section

namespace FormsAsCovers.Infinity.Pole
open Real Set MeasureTheory NumberField Grand Grand.𝔸 Patch
open Matrix hiding vec exp_neg
open FormsAsCovers.Tube (view ι)
open FormsAsCovers.Graph (IsGauss RankOne)
open FormsAsCovers.Graph.GraphBandOrders (acting quarter squareFrame theta node)
open FormsAsCovers.Boundary.Leaf (IsWeak isWeak_iff isWeak_smul)
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n} {b : BlurredBall n n} {K : Complexify n 1} {x : Point 1}

theorem length_eq (hb : c.IsSmoothedChain b) (h : Represents K b.toBallForms x) :
    0 < ‖x.2.1 0 * x.2.2 0‖ ∧ c.mirror.z * (‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2) = c.z := by
  have pp : x.2.1 0 ≠ 0 := by simpa [funext_iff] using (h.tame hb).p_ne
  have pa : x.2.2 0 ≠ 0 := by simpa [alphaAt, atomVec, dotProduct] using (h.tame hb).alpha_ne 1 one_ne_zero
  have z' : 0 < c.mirror.z := hb.mirror_z ▸ div_pos hb.z_pos (Real.sqrt_pos.2 hb.det_pos)
  refine ⟨by simp [pp, pa], ?_⟩
  rw [mul_comm, ← eq_div_iff z'.ne', ← h.length hb]
  simp [detAt, detSigma, ← Complex.sq_norm, dotProduct, mul_comm]

variable (K) in
theorem exists_green : ∃ C ≥ 0, ∀ {F : 𝓢(Euc (Fin n), ℝ)} {f M}, (∀ v, F v = f (K.e v 0)) → Tempered M f → f 0 = 0 → ∫ v, F v = 0 → ∫ v, f v = 0 →
    ∀ {c : Chain n} {b : BlurredBall n n} {x}, c.IsSmoothedChain b → Represents K b.toBallForms x →
      |c.G (Test.cell F 0 1) - c.z * log (max (‖x.1 0 0‖ / ‖x.2.1 0 * x.2.2 0‖) 1) * ∑' t : Atom 1, f (x.1 0 0 * t 0)| ≤ C * M * (c.z + c.mirror.z) := by
  obtain ⟨C, pC, mass⟩ := exists_mass
  refine ⟨8 * C, by positivity, fun {F f M} hF hf at0 zero zero' c b x hb h => ?_⟩
  have z := hb.z_pos
  have pM := hf.nonneg
  obtain ⟨pρ, len⟩ := length_eq hb h
  have pp : 0 < ‖x.2.1 0‖ := norm_pos_iff.2 (left_ne_zero_of_mul (norm_pos_iff.1 pρ))
  have T := (Entry.hasTotal_mass c 1 (φ := Test.cell F 0 1) (by simp [Test.integral_cell, zero])).congr (a' := 0) (T' := c.G (Test.cell F 0 1))
    (fun _ => rfl) (by simp [Test.cell_apply, hF, at0]) (by simp [hb.tailPart_eq_zero])
  generalize eρ : ‖x.2.1 0 * x.2.2 0‖ = ρ at *
  rw [← div_self pρ.ne', max_div_div_right pρ.le]
  generalize em : max ‖x.1 0 0‖ ρ = m
  obtain ⟨gm, ρm⟩ := max_le_iff.1 em.le
  have pm := pρ.trans_le ρm
  obtain ⟨τ₁, e₁⟩ : ∃ τ, τ = -(c.z * log ‖x.2.1 0‖) := ⟨_, rfl⟩
  obtain ⟨τ₀, e₀⟩ : ∃ τ, τ = τ₁ - c.z * log (m / ρ) := ⟨_, rfl⟩
  have order : τ₀ ≤ τ₁ := e₀ ▸ sub_le_self _ (mul_nonneg z.le (log_nonneg ((one_le_div pρ).2 ρm)))
  have key (r : ℝ) : |c.mass 1 r (Test.cell F 0 1) - (∑' t : Atom 1, f (x.1 0 0 * t 0)) * ((Iic τ₁).indicator 1 r - (Iic τ₀).indicator 1 r)| ≤
      C * (M * (1 + (m ^ 2)⁻¹)) * (exp (-|r - τ₁| / c.z) + exp (-|r - τ₀| / c.z)) := by
    obtain ⟨s, es⟩ : ∃ s, s = exp (r / c.z) * ‖x.2.1 0‖ := ⟨_, rfl⟩
    have p₁ : exp ((r - τ₁) / c.z) = s := by rw [e₁, sub_neg_eq_add, add_div, mul_div_cancel_left₀ _ z.ne', exp_add, exp_log pp, es]
    have p₀ : exp ((r - τ₀) / c.z) = s / (ρ / m) := by
      rw [e₀, ← sub_add, add_div, mul_div_cancel_left₀ _ z.ne', exp_add, p₁, exp_log (by positivity)]; field_simp
    have before {τ} : r ≤ τ ↔ exp ((r - τ) / c.z) ≤ 1 := by simp [div_le_iff₀ z]
    obtain ⟨late, early, middle⟩ := mass hf at0 zero' (p := exp (r / c.z) * x.2.1 0) (s := s) pρ (p₁ ▸ exp_pos _) (by rw [norm_mul, Complex.norm_real]; simp [es]) em
    have S := Boundary.Leaf.hasSum_cell (b := b.flow (r / c.z)) (h.flow (r / c.z)) hf.continuous hF
    replace S : HasSum (fun t : Atom 1 => bell (ρ / s * ‖(t 0 : ℂ)‖) * smear f (x.1 0 0 * t 0) (exp (r / c.z) * x.2.1 0)) (c.mass 1 r (Test.cell F 0 1)) := by
      rw [c.mass_apply, hb.measure_eq]
      refine S.congr_fun fun t => congrArg (bell · * _) ?_
      simp only [rescale, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, norm_eq_abs, abs_exp, ← eρ, es]
      rw [Real.exp_neg]; field_simp
    rw [S.tsum_eq] at late early middle
    obtain l | l := le_or_gt r τ₀
    · grw [Entry.peak_of_le l, p₀, ← le_add_of_nonneg_left (a := s / (ρ / m)) (exp_nonneg _)]
      simpa [l, l.trans order] using early ((div_le_one (by positivity)).1 (p₀ ▸ before.1 l))
    obtain l' | l' := le_or_gt r τ₁
    · rw [Entry.peak_of_le l', Entry.peak_of_ge l.le, ← neg_sub r τ₀, neg_div, Real.exp_neg, p₀, p₁, inv_div]
      simpa [l.not_ge, l'] using middle ((one_lt_div (by positivity)).1 (p₀ ▸ not_le.1 (before.not.1 l.not_ge))) (p₁ ▸ before.1 l')
    grw [Entry.peak_of_ge l'.le, ← neg_sub r τ₁, neg_div, Real.exp_neg, p₁, ← le_add_of_nonneg_right (a := s⁻¹) (exp_nonneg _)]
    simpa [l.not_ge, l'.not_ge] using late (p₁ ▸ le_of_not_ge (before.not.1 l'.not_ge))
  have D := T.sub (((Entry.hasTotal_step τ₁).sub (Entry.hasTotal_step τ₀)).mul (∑' t : Atom 1, f (x.1 0 0 * t 0)))
  have E := ((Entry.hasTotal_peak z τ₁).add (Entry.hasTotal_peak z τ₀)).mul (C * (M * (1 + (m ^ 2)⁻¹)))
  have upper := D.mono E (by simp) fun r => le_of_abs_le (key r)
  have lower := (E.mul (-1)).mono D (by simp) fun r => (neg_one_mul _).trans_le (abs_le.1 (key r)).1
  have z' := c.mirror.z_nonneg
  have : c.z * (m ^ 2)⁻¹ ≤ 2 * c.mirror.z := by
    rw [mul_inv_le_iff₀ (by positivity), ← len]; grw [gm, ρm]; linarith
  replace := mul_le_mul_of_nonneg_left this (mul_nonneg pC pM)
  rw [e₀] at upper lower
  exact abs_le.2 (by constructor <;> linarith [show 0 ≤ C * M * c.z by positivity])

def depth (c : Chain n) : ℝ := c.z * sSup {E | 0 < E ∧ IsWeak c (exp (-E))}

def spot (c : Chain n) : ℝ := log (c.mirror.z / c.z * (1 + exp (-(depth c / c.z)) ^ 2))

theorem depth_nonneg (c : Chain n) : 0 ≤ depth c := mul_nonneg c.z_nonneg (Real.sSup_nonneg fun _ m => m.1.le)

@[simp] theorem depth_smul {g : GL (Fin n) 𝔸} : depth (g • c) = depth c := by simp [depth]

theorem depth_eq (hb : c.IsSmoothedChain b) (h : Represents K b.toBallForms x) :
    depth c = c.z * log (max (‖x.1 0 0‖ / ‖x.2.1 0 * x.2.2 0‖) 1) ∧ ∀ E > 0, IsWeak c (exp (-E)) ↔ c.z * E ≤ depth c := by
  have pρ := (length_eq hb h).1
  have key {E} (p : 0 < E) : IsWeak c (exp (-E)) ↔ E ≤ log (max (‖x.1 0 0‖ / ‖x.2.1 0 * x.2.2 0‖) 1) := by
    rw [isWeak_iff h hb, ← mul_pow, sq_le_sq₀ (norm_nonneg _) (by positivity), le_log_iff_exp_le (by simp), le_max_iff, or_iff_left (by simpa),
      le_div_iff₀ pρ, Real.exp_neg, le_inv_mul_iff₀ (exp_pos _)]
    simp [detAt, detSigma, dotProduct, mul_comm]
  have e : depth c = c.z * log (max (‖x.1 0 0‖ / ‖x.2.1 0 * x.2.2 0‖) 1) := by
    rw [depth, show {E | 0 < E ∧ IsWeak c (exp (-E))} = Ioc 0 _ from Set.ext fun _ => and_congr_right key]
    obtain l | l := (log_nonneg (le_max_right (‖x.1 0 0‖ / ‖x.2.1 0 * x.2.2 0‖) 1)).eq_or_lt'
    · rw [l]; simp
    · rw [csSup_Ioc l]
  exact ⟨e, fun E p => by rw [key p, e, mul_le_mul_iff_right₀ hb.z_pos]⟩

theorem exists_isometry (K : Complexify n 1) {R : GL (Fin n) ℝ} (det : |R.1.det| = 1) (h : K.J * R.1 = R.1 * quarter n) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] Euc (Fin n), (∀ v, WithLp.toLp 2 (R⁻¹.1 *ᵥ v) = e (K.e v 0)) ∧
      ∀ g : ℂ, ∃ O, ∀ σ, exp (-σ) = ‖g‖ ^ 2 → ∀ F, theta F σ O = ∑' t : Atom 1, F (e (g * t 0)) := by
  obtain rfl : n = 2 := rank_eq K.f
  replace h : R⁻¹.1 * K.J = quarter 2 * R⁻¹.1 := SemiconjBy.units_inv_symm_left h.symm
  obtain ⟨l, hl⟩ : ∃ l : ℂ, ∀ v, R⁻¹.1 *ᵥ v = ![(l * K.e v 0).re, (l * K.e v 0).im] := by
    refine ⟨⟨(R⁻¹.1 *ᵥ K.e.symm 1) 0, (R⁻¹.1 *ᵥ K.e.symm 1) 1⟩, fun v => ?_⟩
    have e : v = (K.e v 0).re • K.e.symm 1 + (K.e v 0).im • K.J *ᵥ K.e.symm 1 := K.e.injective (by
      simp only [map_add, map_smul, K.e_J, K.e.apply_symm_apply]; simp [funext_iff, Matrix.vecHead])
    generalize K.e v 0 = w at e
    rw [e, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, h, ← mulVec_mulVec]
    generalize R⁻¹.1 *ᵥ K.e.symm 1 = u
    ext i; fin_cases i <;> simp [quarter, mulVec, dotProduct] <;> ring
  let u : (Fin 2 → ℤ) ≃+ Atom 1 := ⟨⟨fun v _ => ⟨v 0, v 1⟩, fun t => ![(t 0).re, (t 0).im], fun _ => by simp [funext_iff], fun _ => by simp [funext_iff]⟩, fun _ _ => rfl⟩
  have one : ‖l‖ = 1 := by
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ∀ v, A *ᵥ v = K.f.symm (u v) :=
      ⟨LinearMap.toMatrix' (u.trans K.f.symm).toIntLinearEquiv.toLinearMap, fun _ => LinearMap.toMatrix'_mulVec ..⟩
    have unit := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det A).1 (mulVec_surjective_iff_isUnit.1 (funext hA ▸ K.f.symm.surjective.comp u.surjective)))
    have : R⁻¹.1 * A.map Int.cast = !![l.re, -l.im; l.im, l.re] := Matrix.ext fun i j => (congrFun (hl fun a => (A.col j a : ℤ)) i).trans (by
      rw [K.comm, ← mulVec_single_one, hA, K.f.apply_symm_apply]
      fin_cases i <;> fin_cases j <;> simp [atomVec, u, GaussianInt.toComplex_def'])
    replace := congrArg (|·.det|) (R.inv_mul_eq_iff_eq_mul.1 this)
    simp only [det_mul, abs_mul, det, det_fin_two_of, ← Int.cast_det, ← Int.cast_abs, unit, neg_mul, sub_neg_eq_add, ← Complex.normSq_apply] at this
    simpa [Complex.norm_def, abs_of_nonneg l.normSq_nonneg] using this.symm
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨f, ef⟩ : ∃ f : ℂ ≃ₗᵢ[ℝ] Euc (Fin 2), ∀ w, f w = e (l * w) := ⟨(rotation ⟨l, mem_sphere_zero_iff_norm.2 one⟩).trans e, fun _ => rfl⟩
  refine ⟨f, fun v => by rw [ef, hl]; rfl, fun g => ⟨(e.symm.trans (rotation (Circle.exp g.arg))).trans f, fun σ eq F => ?_⟩⟩
  rw [← u.toEquiv.tsum_eq]
  refine tsum_congr fun v => congrArg F ?_
  rw [node, Nat.cast_ofNat, exp_half, eq, sqrt_sq (norm_nonneg _), LinearIsometryEquiv.trans_apply, ← map_smul]
  congr 1
  simp [e, u, ← mul_assoc, GaussianInt.toComplex_def', Tube.ι_apply]

structure IsQuaternion (c : Chain n) [HasField n] : Prop where
  fixed : c.IsFixed
  full : ∃ b : BlurredBall n n, c.IsSmoothedChain b

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [RankOne n]

theorem exists_pole (two : n = 2) : ∃ C ≥ 0, ∀ c : Chain n, IsQuaternion c → ∃ O, ∀ F : 𝓢(Euc (Fin n), ℝ), F 0 = 0 → ∫ v, F v = 0 →
    |c.G (squareFrame n • Test.cell F 0 1) - depth c * theta F (spot c) O| ≤ C * Schwartz.size 8 F * (c.z + c.mirror.z) := by
  obtain ⟨R, det, ⟨i, hi, comm⟩, frame⟩ : ∃ R : GL (Fin n) ℝ, |R.1.det| = 1 ∧ (∃ i, i * i = -1 ∧ (acting n i).map Int.cast * R.1 = R.1 * quarter n) ∧
      squareFrame n = ratGL (Tube.coords n).mat * Chain.join R 1 :=
    have h := (Graph.GraphBandOrders.exists_square n).choose_spec; ⟨_, h.1, h.2.2 two, by rw [squareFrame]⟩
  obtain ⟨K, rot⟩ := Boundary.Leaf.exists_acting (k := 1) hi two
  obtain ⟨e, conf, turn⟩ := exists_isometry K det (by rwa [Complexify.J, rot])
  obtain ⟨C, pC, green⟩ := exists_green K
  refine ⟨C, pC, fun c ⟨fixed, b, hb⟩ => ?_⟩
  have z := hb.z_pos
  obtain ⟨b, hb, -⟩ := Chain.Motion.exists_isBlurred hb (1 * ratGL (Tube.coords n).mat)⁻¹
  obtain ⟨b, x, hb, h⟩ := (Boundary.Leaf.isComplex_view hi rot fixed
    ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩ (one_mem _)).exists_point hb
  refine (turn (x.1 0 0)).imp fun O sum F at0 zero => ?_
  obtain ⟨a', b'⟩ : (Chain.join R 1 • Test.cell F 0 1) 0 = 0 ∧ ∫ x, (Chain.join R 1 • Test.cell F 0 1) x = 0 :=
    let φ := Chain.join R 1 • (⟨Test.cell F 0 1, by simpa, by simpa [Test.integral_cell]⟩ : Exponent n); ⟨φ.2, φ.3⟩
  obtain ⟨F', val, same⟩ : ∃ F' : 𝓢(Euc (Fin n), ℝ), (∀ v, F' v = F (e (K.e v 0))) ∧ Chain.join R 1 • Test.cell F 0 1 = Test.cell F' 0 1 := by
    have (x : Fin n → 𝔸) : finite ((Chain.join R 1)⁻¹.1.mulVec x) = finite x := by
      rw [finite_mulVec]; change (finiteGL (Chain.join R 1)⁻¹).1.mulVec _ = _
      rw [map_inv, show finiteGL (Chain.join R 1) = 1 from map_one (Matrix.GeneralLinearGroup.map (n := Fin n) Zhat.subtype)]; simp
    refine ⟨(Chain.join R 1 • Test.cell F 0 1).slice 0, fun v => ?_, ?_⟩
    · simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.slice_apply, Test.act_apply, real_mulVec]
      rw [this, ← conf, real_vec]; exact ite_eq_left (by simp)
    ext x
    simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.slice_apply, Test.act_apply, real_mulVec]
    rw [this, this]; simp
  have le := green (f := fun v => F (e v)) val (tempered_of F e.toLinearIsometry fun j l => Schwartz.le_size (k := 8) F (by omega)) (by simpa)
    (by rw [same] at b'; simpa [Test.integral_cell] using b') ((e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F).trans zero) hb h
  obtain ⟨pρ, len⟩ := length_eq hb h
  have d : depth c = _ := depth_smul.symm.trans (depth_eq hb h).1
  simp only [Tube.view_z, Tube.view_mirror_z, map_one, one_mul] at le len d
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_) le
  · rw [← same, view, Chain.smul_G, a', b', frame, ← mul_smul]; simp
  generalize ‖x.2.1 0 * x.2.2 0‖ = ρ at d len pρ
  obtain l | l := le_total (‖x.1 0 0‖ / ρ) 1
  · simp [d, l]
  have pg : 0 < ‖x.1 0 0‖ := pρ.trans_le ((one_le_div pρ).1 l)
  have z' : 0 < c.mirror.z := pos_of_mul_pos_left (z.trans_eq len.symm) (by positivity)
  rw [← d, sum]
  rw [spot, Real.exp_neg, exp_log (by positivity), d, max_eq_left l, mul_div_cancel_left₀ _ z.ne', Real.exp_neg, exp_log (by positivity), ← len]
  field_simp

end FormsAsCovers.Infinity.Pole
