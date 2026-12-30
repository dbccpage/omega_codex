import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ComplexPlanarChain
import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.GapForms

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Real Set Filter Topology MeasureTheory Grand Grand.𝔸 FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch
open Matrix hiding vec exp_neg
open FormsAsCovers.Boundary.Lower (Weak)

variable {n k : ℕ} {K : Complexify n k} {c : Chain n} {b b' : BlurredBall n n} {x : Point k} {κ δ : ℝ}

def IsWeak (c : Chain n) (κ : ℝ) : Prop := ∃ b : BlurredBall n n, c.IsSmoothedChain b ∧ Weak b κ

theorem IsWeak.smul (h : IsWeak c κ) (g : GL (Fin n) 𝔸) : IsWeak (g • c) κ := let ⟨_, a, w⟩ := h; w.smul a g

@[simp] theorem isWeak_smul {g : GL (Fin n) 𝔸} : IsWeak (g • c) κ ↔ IsWeak c κ := ⟨fun h => by simpa using h.smul g⁻¹, (·.smul g)⟩

theorem IsWeak.weak (h : IsWeak c κ) (hb' : c.IsSmoothedChain b') : Weak b' κ := by
  obtain ⟨b, hb, w⟩ := h
  have m : b'.measure = b.measure := hb'.measure_eq_of_G hb rfl
  obtain ⟨Γ, -, G, Q⟩ := exists_matrix (g := 1) (b := b') (b' := b) (by simpa)
  simp only [map_one, Units.val_one, Matrix.one_mul] at G
  intro s ξ e
  rw [← (Chain.SmoothedBallAction.exists_atom_eq m).1] at e ⊢
  rw [← G, ← mulVec_mulVec] at e
  refine le_of_eq_of_le ?_ (w _ _ e)
  rw [BallForms.quad, ← Q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl

section
variable (h : Represents K b.toBallForms x) (hb : c.IsSmoothedChain b)
include h hb

theorem weak_iff : Weak b κ ↔ ∀ s (w : ℂ), of x.1 *ᵥ s = w • x.2.1 → ‖x.2.2 ⬝ᵥ s‖ ^ 2 ≤ κ ^ 2 * ‖w‖ ^ 2 := by
  obtain ⟨B, e, f⟩ := h.exists_blur
  have onto : Function.Surjective fun ξ => ((Bᵀ *ᵥ ξ) 0 + (Bᵀ *ᵥ ξ) 1 * Complex.I : ℂ) := fun w => by
    obtain ⟨u, a⟩ := LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 ((ker_mulVecLin_transpose_mul_self B).trans
      (LinearMap.ker_eq_bot'.2 fun y (z : B *ᵥ y = 0) => by
        have := (smul_eq_zero_iff_left (h.tame hb).p_ne).1 ((f y).symm.trans (by rw [z, map_zero]))
        simpa [Complex.ext_iff, funext_iff] using this))) ![w.re, w.im]
    exact ⟨B *ᵥ u, by simp only [mulVec_mulVec, show (Bᵀ * B) *ᵥ u = _ from a]; simp⟩
  rw [K.e.surjective.forall]
  refine forall_congr' fun s => .trans (forall_congr' fun ξ => ?_) onto.forall.symm
  rw [← K.e.injective.eq_iff, h.pos, h.quad, e, ← mulVec_mulVec, f, dotProduct_mulVec ξ, ← mulVec_transpose, Complex.sq_norm (_ + _), Complex.normSq_add_mul_I]
  simp only [dotProduct, Fin.sum_univ_two, sq]

theorem det_ne_zero (le : ‖detSigma x‖ ^ 2 ≤ κ ^ 2 * ‖detAt x‖ ^ 2) : detAt x ≠ 0 := fun e => by
  have z' : 0 < c.mirror.z := hb.mirror_z ▸ div_pos hb.z_pos (Real.sqrt_pos.2 hb.det_pos)
  refine (div_pos hb.z_pos z').not_ge ?_
  simpa [← h.length hb, e, ← Complex.sq_norm] using le

theorem isWeak_iff : IsWeak c κ ↔ ‖detSigma x‖ ^ 2 ≤ κ ^ 2 * ‖detAt x‖ ^ 2 := by
  refine ⟨fun w => (weak_iff h hb).1 (w.weak hb) _ _ (by rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]; rfl),
    fun le => ⟨b, hb, (weak_iff h hb).2 fun s w e => ?_⟩⟩
  have ne := det_ne_zero h hb le
  have : detAt x * (x.2.2 ⬝ᵥ s) = w * detSigma x := by
    simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul, detAt, detSigma]
      using congrArg (x.2.2 ⬝ᵥ (of x.1).adjugate *ᵥ ·) e
  refine le_of_mul_le_mul_left ?_ (show 0 < ‖detAt x‖ ^ 2 by positivity)
  grw [← mul_pow, ← norm_mul, this, norm_mul, mul_pow, le]; exact le_of_eq (by ring)

theorem exists_addresses (hc : IsComplex K c) (ne : detAt x ≠ 0) :
    ∃ G : GL (Fin n) 𝔸, (realGL G).1 = b.g ∧ (finiteGL G).1 = b.gf.map Zhat.subtype ∧ Commute G.1 (K.rot.map Int.cast) := by
  have unit : IsUnit b.g := by simpa [isUnit_iff_isUnit_det, h.det_g]
  obtain ⟨f, inv⟩ := b.primitive
  refine ⟨Chain.join unit.unit ⟨b.gf, f, mul_eq_one_comm.1 inv, inv⟩, rfl, rfl, ?_⟩
  obtain ⟨-, -, g, e, m⟩ := hc b hb
  have R : (realGL g).1 = K.J := by change g.1.map Prod.fst = _; rw [e]; rfl
  have Z : (finiteGL g).1 = K.rot.map Int.cast := by change g.1.map Prod.snd = _; rw [e]; rfl
  have real : b.g * K.J = K.J * b.g := ext_iff_mulVec.2 fun v => K.e.injective (by simp only [← mulVec_mulVec, h.pos, K.e_J, mulVec_smul])
  obtain ⟨Γ, F, G, -⟩ := exists_matrix m
  rw [R, ← real] at G
  obtain rfl : Γ = K.rot.map Int.cast := map_injective (Rat.cast_injective (α := ℝ)) ((unit.mul_left_cancel G).trans (by ext; simp [Complexify.J]))
  ext1 i j
  refine Prod.ext ?_ ?_ <;> simp only [mul_apply, Prod.fst_sum, Prod.snd_sum]
  · exact congrFun₂ real i j
  change ∑ a, (b.gf i a).1 * (K.rot a j : 𝔸f) = ∑ a, (K.rot i a : 𝔸f) * (b.gf a j).1
  simpa [Z, BlurredBall.fin_apply, mulVec, dotProduct, Pi.single_apply, apply_ite] using congrFun (F (Pi.single j 1)) i
end

theorem trace_conj (M q : Matrix (Fin n) (Fin n) ℝ) : (M * q * Mᵀ).trace = ∑ j, M j ⬝ᵥ q *ᵥ M j := by
  rw [mul_assoc]; rfl

def spread (b : BlurredBall n n) (B : Matrix (Fin n) (Fin n) ℝ) : ℝ := (Bᵀ * b.q * B).trace * ((b.g * B)⁻¹ * b.q' * (b.g * B)⁻¹ᵀ).trace

variable (K) in
theorem exists_conjugate (pδ : 0 < δ) : ∃ κ > 0, ∀ {c : Chain n} {b x}, Represents K b.toBallForms x → c.IsSmoothedChain b → IsWeak c κ →
    ∃ B, Commute B K.J ∧ IsUnit (b.g * B) ∧ spread b B < δ := by
  obtain ⟨A, pA, up : ∀ v, ‖K.e v‖ ≤ _⟩ := K.e.toLinearMap.toContinuousLinearMap.bound
  obtain ⟨L, pL, down : ∀ v, ‖K.e.symm v‖ ≤ _⟩ := K.e.symm.toLinearMap.toContinuousLinearMap.bound
  obtain ⟨κ, pκ, small⟩ := ((Continuous.tendsto' (f := fun κ : ℝ => 2 * (n * A * L * κ) ^ 2) (by fun_prop) 0 0 (by simp)).eventually_lt_const pδ).exists_gt
  refine ⟨κ, pκ, fun {c b x} h hb w => ?_⟩
  have ne := det_ne_zero h hb ((isWeak_iff h hb).1 w)
  obtain ⟨v, ev : of x.1 *ᵥ v = _⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ne.isUnit) x.2.1
  have y := (weak_iff h hb).1 (w.weak hb) v 1 (by rwa [one_smul])
  have v₀ : v ≠ 0 := fun e => (h.tame hb).p_ne (by simp [← ev, e])
  have : Nonempty (Fin k) := (Function.ne_iff.1 v₀).nonempty
  obtain ⟨i, ei : ‖v i‖ = _⟩ := (IsGreatest.pi_norm v).1
  have vi : v i ≠ 0 := by rwa [← norm_ne_zero_iff, ei, norm_ne_zero_iff]
  obtain ⟨T, eT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u, K.e (T *ᵥ u) = (K.e u i / v i) • v :=
    ⟨LinearMap.toMatrix' (K.e.symm.1 ∘ₗ ((LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).smulRight ((v i)⁻¹ • v)).restrictScalars ℝ ∘ₗ K.e.1),
      fun u => by rw [LinearMap.toMatrix'_mulVec]; simp [smul_smul, div_eq_mul_inv]⟩
  have first : (Tᵀ * b.q * T).trace ≤ n * ((A / ‖v‖) ^ 2 * κ ^ 2) := (trace_conj Tᵀ _).trans_le <|
    (Finset.sum_le_card_nsmul _ _ ((A / ‖v‖) ^ 2 * κ ^ 2) fun j _ => (h.quad _).trans_le (by
      grw [show Tᵀ j = T *ᵥ Pi.single j 1 from (mulVec_single_one ..).symm, eT, dotProduct_smul, norm_smul, mul_pow, y, norm_div, ei, norm_le_pi_norm (K.e _) i, up]
      simp [Pi.norm_single])).trans (by simp)
  obtain ⟨ε, pε, lt⟩ := ((Continuous.tendsto (f := fun ε : ℝ => ((ε • 1 + T)ᵀ * b.q * (ε • 1 + T)).trace * (n * (2 * (L * ‖v‖) ^ 2))) (by fun_prop) 0).eventually_lt_const
    (lt_of_le_of_lt (by grw [zero_smul, zero_add, first]; exact le_of_eq (by field_simp)) small)).exists_gt
  have eB (u) : K.e ((ε • 1 + T) *ᵥ u) = (ε : ℂ) • K.e u + (K.e u i / v i) • v := by simp [add_mulVec, smul_mulVec, eT]
  generalize ε • 1 + T = B at lt eB
  have o : (ε + 1 : ℂ) ≠ 0 := by norm_cast; positivity
  have unit : IsUnit (b.g * B) := .mul (by simpa [isUnit_iff_isUnit_det, h.det_g]) <| mulVec_injective_iff_isUnit.1 <|
    (injective_iff_map_eq_zero B.mulVecLin).2 fun u (z : B *ᵥ u = 0) => by
      have e := (eB u).symm
      rw [z, map_zero] at e
      have : K.e u i = 0 := (mul_eq_zero_iff_left o).1 (by simpa [add_mul, vi] using congrFun e i)
      simpa [this, pε.ne'] using e
  refine ⟨B, ext_iff_mulVec.2 fun u => K.e.injective (by simp only [← mulVec_mulVec, eB, K.e_J, Pi.smul_apply, smul_eq_mul]; module), unit,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (b.q_nonneg.conjTranspose_mul_mul_same B).trace_nonneg) lt⟩
  have le (j) (s : ℂ) (one : ‖s‖ = 1) : ((b.g * B)⁻¹ j ⬝ᵥ K.e.symm (s • x.2.1)) ^ 2 ≤ (L * ‖v‖) ^ 2 := by
    have : K.e.symm (s • x.2.1) = (b.g * B) *ᵥ K.e.symm ((s / (ε + 1)) • v) := K.e.symm_apply_eq.2 <| by
      rw [← mulVec_mulVec, h.pos, eB, K.e.apply_symm_apply, ← ev, ← mulVec_smul]; congr 1
      simp only [Pi.smul_apply, smul_eq_mul]; match_scalars; field_simp
    change ((b.g * B)⁻¹ *ᵥ _) j ^ 2 ≤ _
    rw [this, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 unit), one_mulVec, ← sq_abs]; gcongr
    grw [← norm_eq_abs, norm_le_pi_norm, down, norm_smul, norm_div, one, ← show 1 ≤ ‖(ε + 1 : ℂ)‖ from le_trans (by simpa using pε.le) (Complex.re_le_norm _)]
    simp
  rw [trace_conj]
  refine (Finset.sum_le_card_nsmul _ _ (2 * (L * ‖v‖) ^ 2) fun j _ => ?_).trans (by simp)
  rw [h.blur, two_mul]
  exact add_le_add (by simpa using le j 1 norm_one) (le j _ Complex.norm_I)

theorem exists_rational {B} (comm : Commute B K.J) (unit : IsUnit (b.g * B)) (lt : spread b B < δ) :
    ∃ γ : GL (Fin n) ℚ, Commute γ.1 (K.rot.map Int.cast) ∧ spread b (realGL (ratGL γ)) < δ := by
  rw [isUnit_iff_isUnit_det] at unit
  have inv : ContinuousAt (fun B => (b.g * B)⁻¹) B :=
    (continuousAt_matrix_inv (b.g * B) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ unit.ne_zero)).comp (f := (b.g * ·)) (by fun_prop)
  have cont : ContinuousAt (spread b) B := by
    have : Continuous fun y : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => (y.1ᵀ * b.q * y.1).trace * (y.2 * b.q' * y.2ᵀ).trace := by fun_prop
    unfold spread
    simpa only [Function.comp_def, id] using this.continuousAt.comp (continuousAt_id.prodMk inv)
  have near := (Continuous.tendsto' (f := fun M => (2⁻¹ : ℝ) • (M - K.J * M * K.J)) (by fun_prop) B B
    (by rw [← comm.eq, mul_assoc, K.J_sq, mul_neg_one]; module)).eventually ((cont.eventually_lt_const lt).and
      (continuous_id.matrix_det.continuousAt.eventually_ne (right_ne_zero_of_mul (det_mul b.g B ▸ unit.ne_zero))))
  let f := (Rat.castHom ℝ).mapMatrix (m := Fin n)
  obtain ⟨M, lt, ne⟩ := (show DenseRange f from .piMap fun _ => .piMap fun _ => Rat.denseRange_cast).mem_nhds near
  have J : f (K.rot.map Int.cast) = K.J := by ext; simp [f, Complexify.J]
  obtain ⟨γ, e⟩ : ∃ γ, f γ = (2⁻¹ : ℝ) • (f M - K.J * f M * K.J) := ⟨(2⁻¹ : ℚ) • (M - K.rot.map Int.cast * M * K.rot.map Int.cast), by
    rw [map_rat_smul, map_sub, map_mul, map_mul, J, ← Rat.cast_smul_eq_qsmul ℝ]; norm_num⟩
  rw [← e] at lt ne
  refine ⟨.mkOfDetNeZero γ fun z => ne (((Rat.castHom ℝ).map_det γ).symm.trans (by simp [z])),
    .of_map (f := f) (map_injective Rat.cast_injective) (show Commute (f γ) _ from ?_), lt⟩
  rw [e, J]
  refine .smul_left (show _ = _ from ?_) _
  rw [sub_mul, mul_sub, mul_assoc, ← mul_assoc K.J (K.J * _), ← mul_assoc K.J K.J, K.J_sq]; simp [add_comm]

theorem exists_moved (hb : c.IsSmoothedChain b) (u : GL (Fin n) 𝔸) (γ : GL (Fin n) ℚ) (f : GL (Fin n) Zhat)
    (e : f.1.map Zhat.subtype = (finiteGL u).1 * (b.gf.map Zhat.subtype * (finiteGL (ratGL γ)).1)) :
    ∃ b' : BlurredBall n n, (u • c).IsSmoothedChain b' ∧ b'.g = (realGL u).1 * (b.g * (realGL (ratGL γ)).1) ∧
      rho b' = √(((realGL (ratGL γ)).1ᵀ * b.q * (realGL (ratGL γ)).1).trace * ((realGL u).1 * b.q' * (realGL u).1ᵀ).trace) := by
  have G (t : Fin n → ℚ) : ((realGL (ratGL γ)).1 *ᵥ fun i => t i) = fun i => ((γ.1 *ᵥ t) i : ℝ) := funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm
  generalize realGL (ratGL γ) = Γ at G
  have Q (t) : t ⬝ᵥ (Γ.1ᵀ * b.q * Γ.1) *ᵥ t = b.quad (Γ.1 *ᵥ t) := by rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  have q : (Γ.1ᵀ * b.q * Γ.1).PosSemidef := by simpa using b.q_nonneg.conjTranspose_mul_mul_same Γ.1
  let A := b.toBallForms.act (realGL u)
  let b' : BlurredBall n n := ⟨⟨A.g * Γ.1, _, A.q', le_rfl, q, A.q'_nonneg, (BallForms.posDef_add_gram_iff q).2 fun t x y =>
    mulVec_injective_of_isUnit Γ.isUnit ((A.eq_zero_of_quad ((Q t).symm.trans x) (by rwa [mulVec_mulVec])).trans (mulVec_zero _).symm)⟩, f, _, f.inv_mul⟩
  have m := Chain.SmoothedBallAction.map_measure_eq (b := b) (b' := b') u (GeneralLinearGroup.toLin γ).toLinearEquiv.toEquiv rfl
    (fun t => (Q _).trans (congrArg b.quad (G t))) (fun t => by change (A.g * Γ.1) *ᵥ _ = _; rw [← mulVec_mulVec, G, mulVec_mulVec]; rfl) fun t => by
      change f.1.map Zhat.subtype *ᵥ ratToFinite t = (finiteGL u).1 *ᵥ b.gf.map Zhat.subtype *ᵥ ratToFinite (γ.1 *ᵥ t)
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec]; congr 2
      exact funext fun i => (RingHom.map_mulVec (algebraMap ℚ 𝔸f) _ t i).symm
  obtain ⟨ρ, B, -⟩ := hb.2
  have : (u • c).Blurs b' c.z ρ := by
    refine ⟨B.pos, fun o => B.ne_zero ((realGL u).isUnit.mul_right_eq_zero.1 (((isUnit_transpose _).2 (realGL u).isUnit).mul_left_eq_zero.1 o)),
      B.mono, B.lower, fun t t' φ => ?_, fun s m t t' => Chain.Radii.ae_move u one_pos (B.carried s m t t')⟩
    have := (c.carries_smul u).upto_eq
    simp only [OrderIso.refl_apply] at this
    simp only [m, Chain.integral_map_mulVec, ← B.upto_sub, this, sub_sub_sub_cancel_right]
  obtain ⟨a, h⟩ := this.exists_centred
  generalize a / c.z = a at h
  refine ⟨_, h.isBlurred, mul_assoc .., ?_⟩
  rw [rho, ← sqrt_mul (b'.flow a).q_nonneg.trace_nonneg]; congr 1
  change (exp (-2 * a) • b'.q).trace * (exp (2 * a) • b'.q').trace = b'.q.trace * b'.q'.trace
  simp only [trace_smul, smul_eq_mul, neg_mul, exp_neg]; field_simp

variable (K) in
theorem exists_frames (pδ : 0 < δ) : ∃ κ > 0, ∀ c : Chain n, IsComplex K c → IsWeak c κ →
    ∃ u : GL (Fin n) 𝔸, Commute u.1 (K.rot.map Int.cast) ∧ ∀ᶠ u in 𝓝 u, ∃ b, InPatch (u • c) δ b := by
  refine (exists_conjugate K (pow_pos pδ 2)).imp fun κ => .imp_right fun conj c hc w => ?_
  obtain ⟨b, x, hb, h⟩ := hc.exists_point w.choose_spec.1
  obtain ⟨G, real, fin, comm⟩ := exists_addresses h hb hc (det_ne_zero h hb ((isWeak_iff h hb).1 w))
  obtain ⟨B, h₁, h₂, h₃⟩ := conj h hb w
  obtain ⟨γ, comm', lt⟩ := exists_rational h₁ h₂ h₃
  refine ⟨(G * ratGL γ)⁻¹, .units_inv_left (comm.mul_left ?_), ?_⟩
  · convert comm'.map (algebraMap ℚ 𝔸).mapMatrix using 1 <;> first | rfl | ext1; simp
  rw [spread, ← real, ← Units.val_mul, ← map_mul, ← coe_units_inv, ← map_inv] at lt
  have one := (continuous_mul_const (G * ratGL γ)).tendsto' _ _ (inv_mul_cancel _)
  have cr : Continuous fun u : GL (Fin n) 𝔸 => (realGL u).1 := Units.continuous_val.comp continuous_realGL
  filter_upwards [((continuous_finiteGL.tendsto' 1 1 (map_one _)).comp one).eventually (isOpen_integralGL.mem_nhds (one_mem _)),
    one.eventually (eventually_all.2 fun i : Fin n => (Continuous.tendsto' (f := fun u : GL (Fin n) 𝔸 =>
      ‖WithLp.toLp 2 ((realGL u).1 *ᵥ Pi.single i 1) - EuclideanSpace.single i 1‖) (by fun_prop) 1 0 (by simp only [map_one, Units.val_one, one_mulVec]; simp)).eventually_le_const pδ),
    ((((cr.mul (continuous_const (y := b.q'))).mul cr.matrix_transpose).matrix_trace.const_mul _).tendsto _).eventually_le_const lt] with u ⟨f, e⟩ near small
  obtain ⟨b', hb', g, r⟩ := exists_moved hb u γ f (by rw [← fin, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]; exact congrArg Units.val e)
  exact ⟨b', hb', by simpa only [BallForms.pos_apply, g, map_mul, Units.val_mul, real] using near, r.trans_le ((sqrt_le_left pδ.le).2 small)⟩

end FormsAsCovers.Boundary.Leaf
