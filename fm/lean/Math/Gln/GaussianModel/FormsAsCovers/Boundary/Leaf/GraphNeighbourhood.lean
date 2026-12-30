import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.LogarithmicPole
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.OpenFrames
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaProfileEquations

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Real Set MeasureTheory NumberField Grand Grand.𝔸 FormsAsCovers.Infinity.Patch
open Matrix hiding vec exp_neg
open FormsAsCovers.Tube (view coords reframe)
open FormsAsCovers.Graph (thetaUnit IsGauss seedMap)
open FormsAsCovers.Graph.GraphBandOrders (acting quarter squareFrame exists_square)
open scoped SchwartzMap

variable {n k : ℕ}

theorem exists_conformal (K : Complexify n 1) {R : GL (Fin n) ℝ} (h : K.J * R.1 = R.1 * quarter n) :
    ∃ μ > 0, ∀ v, Graph.GraphBandOrders.seed (WithLp.toLp 2 (R⁻¹.1 *ᵥ v)) = radial (μ * ‖K.e v 0‖ ^ 2) := by
  obtain rfl : n = 2 := rank_eq K.f
  replace h : R⁻¹.1 * K.J = quarter 2 * R⁻¹.1 := SemiconjBy.units_inv_symm_left h.symm
  refine ⟨‖(WithLp.toLp 2 (R⁻¹.1 *ᵥ K.e.symm 1) : Euc (Fin 2))‖ ^ 2, pow_pos (norm_pos_iff.2 fun e => ?_) 2, fun v => (seed_eq _).trans (congrArg radial ?_)⟩
  · simpa using mulVec_injective_of_isUnit R⁻¹.isUnit ((congrArg WithLp.ofLp e).trans (mulVec_zero _).symm)
  have e : v = (K.e v 0).re • K.e.symm 1 + (K.e v 0).im • K.J *ᵥ K.e.symm 1 := K.e.injective (by
    simp only [map_add, map_smul, K.e_J, K.e.apply_symm_apply]; simp [funext_iff, Matrix.vecHead])
  generalize K.e v 0 = w at e
  rw [e, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, h, ← mulVec_mulVec]
  generalize R⁻¹.1 *ᵥ K.e.symm 1 = u
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Complex.sq_norm]
  simp [quarter, mulVec, dotProduct, Complex.normSq_apply]; ring

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {i : 𝓞 (Fld n)} {c : Chain n} {K : Complexify n k}

section
variable (hi : i * i = -1)
include hi

theorem exists_acting (e : n = k + k) : ∃ K : Complexify n k, K.rot = acting n i := by
  obtain ⟨f, hf⟩ := exists_gaussian (acting n i).mulVecLin.toAddMonoidHom (by simp [acting, ← map_mul, smul_smul, hi, neg_mulVec]) e
  obtain ⟨K, rfl⟩ := exists_complexify f
  exact ⟨K, ext_of_mulVec_single fun a => (mulVec_single_one ..).trans (K.f.symm_apply_eq.2 (hf _).symm)⟩

theorem exists_root : ∃ u : (Fld n)ˣ, u.1 * u.1 = -1 ∧ (reframe.symm (multGL n u)).1 = (acting n i).map Int.cast :=
  have sq : (i : Fld n) * i = -1 := by simpa using congrArg (algebraMap _ (Fld n)) hi
  ⟨⟨i, -i, by simp [sq], by simp [sq]⟩, sq, Tube.isInt_mult rfl⟩

theorem isComplex_view (e : K.rot = acting n i) (fixed : c.IsFixed) (planar : c.IsPlanar) {h} (m : h ∈ linearGL n) : IsComplex K (view c h) :=
  have ⟨u, sq, int⟩ := exists_root hi
  isComplex_of_fixed fixed planar (i := u) (Units.ext (by simp; grind)) (by rw [Tube.conj_mult m, int, e])

theorem reframe_mem (two : fdeg n = 2) {g : GL (Fin n) 𝔸} (comm : Commute g.1 ((acting n i).map Int.cast)) : reframe g ∈ linearGL n := by
  obtain ⟨u, sq, int⟩ := exists_root hi
  replace comm := ((Commute.units_of_val (int ▸ comm)).map (reframe (n := n))).units_val
  rw [MulEquiv.apply_symm_apply, val_multGL] at comm
  have free : LinearIndependent ℚ ![1, u.1] := (LinearIndependent.pair_iff' one_ne_zero).2 fun a e => by
    rw [← e, Rat.smul_one_eq_cast] at sq
    linarith [mul_self_nonneg a, show a * a = -1 from mod_cast sq]
  refine mem_linearIn.2 fun a => Commute.eq ?_
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ((free.span_eq_top_of_card_eq_finrank two.symm).ge (Submodule.mem_top (x := a)))
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, cons_val_zero, map_one]
  exact ((Commute.one_right _).smul_right _).add_right (comm.smul_right _)
end

variable [IsGauss (Fld n)] [Graph.RankOne n] [NeZero n] (two : n = 2)
include two

theorem exists_radial : ∃ (K : Complexify n 1) (F : 𝓢(Euc (Fin n), ℝ)), ∃ μ > 0, (∀ v, F v = radial (μ * ‖K.e v 0‖ ^ 2)) ∧ ∫ v, F v = 0 ∧
    ∀ c : Chain n, c.val (thetaUnit n 0) = (view c 1).G (Test.cell F 0 1) ∧ (c.IsFixed → IsComplex K (view c 1)) := by
  obtain ⟨R, ⟨i, hi, comm⟩, a, b, e⟩ : ∃ R : GL (Fin n) ℝ, (∃ i, i * i = -1 ∧ (acting n i).map Int.cast * R.1 = R.1 * quarter n) ∧ ∃ a b, thetaUnit n 0 =
      (ratGL (coords n).mat * Chain.join R 1) • (⟨Test.cell (Graph.GraphBandOrders.moved (seedMap n) 0 (.refl ..)) 0 1, a, b⟩ : Exponent n) :=
    ⟨_, (exists_square n).choose_spec.2.2 two, _, _, by rw [thetaUnit, Graph.GraphBandOrders.IsPair.exponent, squareFrame]⟩
  obtain ⟨K, rot⟩ := exists_acting (k := 1) hi two
  obtain ⟨μ, pμ, conf⟩ := exists_conformal K (R := R) (by rwa [Complexify.J, rot])
  have hF : ⇑(Graph.GraphBandOrders.moved (seedMap n) 0 (.refl ..)) = Graph.GraphBandOrders.seed := by ext; simp; rfl
  generalize Graph.GraphBandOrders.moved (seedMap n) 0 (.refl ..) = F at a b e hF
  obtain ⟨a', b'⟩ : (Chain.join R 1 • Test.cell F 0 1) 0 = 0 ∧ ∫ x, (Chain.join R 1 • Test.cell F 0 1) x = 0 :=
    let φ := Chain.join R 1 • (⟨Test.cell F 0 1, a, b⟩ : Exponent n); ⟨φ.2, φ.3⟩
  obtain ⟨F', val, h⟩ : ∃ F' : 𝓢(Euc (Fin n), ℝ), (∀ v, F' v = radial (μ * ‖K.e v 0‖ ^ 2)) ∧ Chain.join R 1 • Test.cell F 0 1 = Test.cell F' 0 1 := by
    have (x : Fin n → 𝔸) : finite ((Chain.join R 1)⁻¹.1.mulVec x) = finite x := by
      rw [finite_mulVec]; change (finiteGL (Chain.join R 1)⁻¹).1.mulVec _ = _
      rw [map_inv, show finiteGL (Chain.join R 1) = 1 from map_one (Matrix.GeneralLinearGroup.map (n := Fin n) Zhat.subtype)]; simp
    refine ⟨(Chain.join R 1 • Test.cell F 0 1).slice 0, fun v => ?_, ?_⟩
    · simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.slice_apply, Test.act_apply, real_mulVec]
      rw [this, ← conf, hF, real_vec]; exact ite_eq_left (by simp)
    ext x
    simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.slice_apply, Test.act_apply, real_mulVec]
    rw [this, this]; simp
  rw [h] at a' b'
  refine ⟨K, F', μ, pμ, val, by simpa [Test.integral_cell] using b', fun c => ⟨?_, fun fixed => isComplex_view hi rot fixed
    ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩ (one_mem _)⟩⟩
  rw [view, Chain.smul_G, a', b', ← h, e, ← mul_smul]; simp

theorem exists_le_theta (R : ℝ) : ∃ C, ∀ (c : Chain n) (E : ℝ), c.IsFixed → IsWeak c (exp (-E)) → c.z ≤ R * c.mirror.z → c.mirror.z ≤ R * c.z →
    c.z * E ≤ C * (max (c.val (thetaUnit n 0)) 0 + c.z) := by
  obtain ⟨K, F, μ, pμ, val, zero, theta⟩ := exists_radial two
  obtain ⟨C, low⟩ := exists_le_unit pμ val zero R
  refine ⟨C + |log √R|, fun c E fixed w lo hi => ?_⟩
  replace w : IsWeak (view c 1) _ := w.smul _
  obtain ⟨b, x, hb, h⟩ := ((theta c).2 fixed).exists_point w.choose_spec.1
  have e : (view c 1).mirror.z = c.mirror.z := by simp [Tube.view_mirror_z]
  have z : 0 < c.z := by simpa using hb.z_pos
  have le := low hb h (by rwa [e, Tube.view_z]) (by rwa [e, Tube.view_z])
  rw [← (theta c).1, Tube.view_z] at le
  have pp : 0 < ‖x.2.1 0‖ := by simpa [funext_iff] using (h.tame hb).p_ne
  have pa : 0 < ‖x.2.2 0‖ := by simpa [Infinity.alphaAt, Infinity.atomVec, dotProduct] using (h.tame hb).alpha_ne 1 one_ne_zero
  have pR := pos_of_mul_pos_left (z.trans_le lo) c.mirror.z_nonneg
  have det : ‖Infinity.detAt x‖ ^ 2 ≤ R := by
    have := (h.length hb).trans_le (div_le_of_le_mul₀ (Chain.z_nonneg _) pR.le (by rwa [e, Tube.view_z]))
    linarith [Complex.sq_norm (Infinity.detAt x), Complex.normSq_nonneg (detSigma x)]
  have : ‖x.2.1 0 * x.2.2 0‖ ≤ exp (-E) * √R := le_of_sq_le_sq (by
    rw [mul_pow, sq_sqrt pR.le]
    grw [← det, ← (isWeak_iff h hb).1 w]; simp [detSigma, dotProduct, mul_comm]) (by positivity)
  replace := log_le_log (by rw [norm_mul]; positivity) this
  grw [log_mul (exp_ne_zero _) (by positivity), log_exp, le_abs_self (log √R)] at this
  linarith [mul_le_mul_of_nonneg_left this z.le, mul_nonneg (abs_nonneg (log √R)) (le_max_right (c.val (thetaUnit n 0)) 0)]

end FormsAsCovers.Boundary.Leaf
