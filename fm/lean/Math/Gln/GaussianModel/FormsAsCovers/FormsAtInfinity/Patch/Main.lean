import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PatchConstruction
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.DurationDivisor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.LeafDeterminant
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.UnitOrderRankOne
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.DiagonalEquation

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand Grand.𝔸 FormsAsCovers.Graph Set Filter Topology NumberField MeasureTheory
open Grand.Limit hiding Tame
open FormsAsCovers.Tube (view)
open FormsAsCovers.Graph.GraphBandOrders (squareFrame square_mirror_z turns)
open Complex (normSq)

variable {n k : ℕ} {P : Type}

theorem HasUnits.moved [Divisors P] {c : P → Chain n} (h : HasUnits c) (g : GL (Fin n) 𝔸) : HasUnits fun p => g • c p :=
  have U := Tests.Flat.IsUnits.smul ⟨h.1, h.2⟩ g
  ⟨U.1, U.2⟩

theorem mirror_z_of_empty {c : Chain n} (T : Graph.GraphBandOrders.Turns c) {b : BlurredBall n 0} (h : c.IsSmoothedChain b) : c.mirror.z = 0 := by
  obtain ⟨-, -, late⟩ | ⟨e, -, core, -⟩ := c.atomic_cases
  · let β : ContDiffBump (0 : Euc (Fin n)) := default
    let f := β.hasCompactSupport.toSchwartzMap β.contDiff
    obtain ⟨φ, ne, z⟩ : ∃ φ : Test (Fin n) ℝ, ∫ x, φ x ≠ 0 ∧ ∀ x, finite x = 0 → φ x = 0 := by
      refine ⟨Test.cell f 0 1 - Test.cell f 0 2, ?_, fun x e => by simp [Test.cell_apply, e]⟩
      have : 0 < ∫ x, f x := β.integral_pos
      have : ((2 : ℝ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two c.dim_ne_zero)
      rw [← Test.mirror_apply_zero, map_sub, Test.sub_apply]
      simp [Test.integral_cell]; nlinarith
    have G := c.G_shrink two_ne_zero φ
    have z' (x) (e : finite x = 0) : (Chain.shrink 2 φ - φ) x = 0 := by
      rw [Test.sub_apply, Chain.shrink_apply two_ne_zero, z x e, z _ (by simp [e, two_smul]), sub_self]
    have mass (r) : c.mass 1 r (Chain.shrink 2 φ - φ) = 0 := ((toBlurred h).hasSum r _).unique <| hasSum_zero.congr_fun fun t =>
      mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => z' _ (by rw [Subsingleton.elim (α := Fin 0 → ℚ) t 0, map_zero]; simp)))
    obtain ⟨-, total⟩ := Entry.hasTotal_mass c 1 (φ := Chain.shrink 2 φ - φ) (by
      rw [← Test.mirror_apply_zero, map_sub, Test.sub_apply, Test.mirror_apply_zero, Test.mirror_apply_zero, Chain.integral_shrink two_ne_zero, sub_self])
    simp only [mass, z' 0 (map_zero _), late] at total
    rw [map_sub, G, z 0 (map_zero _)] at total
    simp [Chain.z, show c.mirror.anomaly 2 = 0 by simpa [ne] using total]
  have line {c : Chain n} {j} {b : BlurredBall n j} (h : c.IsSmoothedChain b) : ∃ v, b.q'.mulVec v ≠ 0 := by
    simpa [Matrix.ext_iff_mulVec] using h.q'_ne_zero
  by_contra ne
  obtain ⟨j, b', h'⟩ := c.mirror.exists_isBlurred (c.mirror.z_nonneg.lt_of_ne' ne)
  obtain ⟨v, hv⟩ := line h
  obtain ⟨v', hv'⟩ := line h'
  obtain ⟨ρ, H⟩ := h'.hidden
  obtain ⟨t, ht⟩ := H.lower (min_le_left (ρ 0) (-e)) (mem_range_self 0)
  have := c.support_subset_perp (ht.trans_le (min_le_right ..))
    (H.mem_of_ae Measure.isClosed_support (sub_one_lt t) Measure.support_mem_ae 0 v')
  replace := T.perp_real ⟨.toLp 2 (b.q'.mulVec v), by simpa, fun s => by
    simpa [Matrix.mulVec_smul] using h.blur_mem_core (s • v)⟩ (core ▸ this)
  exact hv' (by simpa only [Chain.SmoothedBallAction.pos_cast_zero, zero_add, real_vec, WithLp.toLp_eq_zero] using this)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem view_one_mirror_z (c : Chain n) : (view c 1).mirror.z = c.mirror.z := by
  rw [Chain.z, view, Tube.mirror_anomaly _ two_ne_zero, one_mul, absDet_rationalGL, one_mul]; rfl

variable [IsGauss (Fld n)] {I : 𝓞 (Fld n)} (hI : I * I = -1) (two : fdeg n = 2)

variable (n) in
theorem exists_theta_view [RankOne n] [NeZero n] : ∃ F : SchwartzMap (Euc (Fin n)) ℝ, F 0 = 0 ∧ ∫ v, F v = 0 ∧
    ∀ c : Chain n, c.val (thetaUnit n 0) = (view c 1).G (Test.cell F 0 1) := by
  obtain ⟨R, F, a, b, e⟩ : ∃ R F a b, thetaUnit n 0 = (ratGL (Tube.coords n).mat * Chain.join R 1) • (⟨Test.cell F 0 1, a, b⟩ : Exponent n) :=
    ⟨_, _, _, _, by rw [thetaUnit, Graph.GraphBandOrders.IsPair.exponent, squareFrame]⟩
  obtain ⟨a', b'⟩ : (Chain.join R 1 • Test.cell F 0 1) 0 = 0 ∧ ∫ x, (Chain.join R 1 • Test.cell F 0 1) x = 0 :=
    let φ := Chain.join R 1 • (⟨Test.cell F 0 1, a, b⟩ : Exponent n); ⟨φ.2, φ.3⟩
  obtain ⟨F', h⟩ : ∃ F', Chain.join R 1 • Test.cell F 0 1 = Test.cell F' 0 1 := ⟨(Chain.join R 1 • Test.cell F 0 1).slice 0, by
    have (x : Fin n → 𝔸) : finite ((Chain.join R 1)⁻¹.1.mulVec x) = finite x := by
      rw [finite_mulVec]; change (finiteGL (Chain.join R 1)⁻¹).1.mulVec _ = _
      rw [map_inv, show finiteGL (Chain.join R 1) = 1 from map_one (Matrix.GeneralLinearGroup.map (n := Fin n) Zhat.subtype)]; simp
    ext x
    simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.slice_apply, Test.act_apply, real_mulVec]
    rw [this, this]; simp⟩
  rw [h] at a' b'
  refine ⟨F', by simpa [Test.cell_apply] using a', by simpa [Test.integral_cell] using b', fun c => ?_⟩
  rw [view, Chain.smul_G, a', b', ← h, e, ← mul_smul]; simp

include hI two

theorem exists_base_points : ∃ K : Complexify (base n) 1, ∀ c : Chain (base n), c.IsFixed → 0 < c.z → 0 < c.mirror.z →
    ∃ (b : BlurredBall (base n) (base n)) (x : Point 1), (view c 1).IsSmoothedChain b ∧ Represents K b.toBallForms x := by
  refine (exists_complex_view (n := base n) (k := 1) hI two).imp fun K h c fixed z z' => ?_
  obtain ⟨j, b, hb⟩ := c.exists_isBlurred z
  obtain rfl : j = base n := by
    obtain ⟨ρ, -⟩ := fixed.exists_isLinear hb
    have : (ρ (I : Fld n)).det * (ρ (I : Fld n)).det = (-1) ^ j := by
      rw [← Matrix.det_mul, ← map_mul, show (I : Fld (base n)) * I = -1 from congrArg (algebraMap _ (Fld n)) hI]; simp [Matrix.det_neg]
    have h₁ : j ≠ 1 := by rintro rfl; linarith [mul_self_nonneg (ρ (I : Fld n)).det]
    have h₀ : j ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb, -⟩ := Chain.Motion.exists_isBlurred hb (squareFrame (base n))⁻¹
      exact z'.ne' (square_mirror_z.symm.trans (mirror_z_of_empty (turns fixed) hb))
    have := b.rank_le
    have : base n = 2 := two
    omega
  obtain ⟨b, hb, -⟩ := Chain.Motion.exists_isBlurred hb (1 * ratGL (Tube.coords (base n)).mat)⁻¹
  exact (h c fixed ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩
    1 (one_mem _)).exists_point hb

omit hI two

variable [PairPlaces n P]

def OnBase (K : Complexify (base n) 1) (p : P) (x : Point 1) : Prop :=
  ∃ b : BlurredBall (base n) (base n), (view (pair p).det 1).IsSmoothedChain b ∧ Represents K b.toBallForms x

omit [IsGauss (Fld n)] in
variable (P) in
theorem hasUnits_views : (HasUnits fun p : P => view (pair p).chain 1) ∧ HasUnits fun p : P => view (pair p).det 1 :=
  ⟨.moved ⟨(PairPlaces.chains P).2, (PairPlaces.chains P).3⟩ _, .moved ⟨(PairPlaces.dets P).2, (PairPlaces.dets P).3⟩ _⟩

theorem exists_boundary (rank : 2 ≤ frank n) (K : Complexify (base n) 1) : ∃ δ > 0, ∀ (P : Type) [PairPlaces n P],
    ∃ C ≥ (0 : ℝ), ∃ D : P → ℝ, IsVertical pole D ∧
    ∀ p b x, InPatch (view (pair p).chain 1) δ b → OnBase K p x →
      -(pole p * Real.log (rho b)) ≤ D p + C * (1 + (‖x.2.1 0 * x.2.2 0‖ ^ 2)⁻¹) * pole p := by
  obtain ⟨F, a, b, theta⟩ := exists_theta_view (base n)
  obtain ⟨C₁, p₁, upper⟩ := exists_unit_le K F a b
  have two : base n ≤ 2 := (rank_eq K.f).le
  obtain ⟨m, pm, lt⟩ := exists_between (Graph.GraphBandOrders.profile_pos two (Tube.position (1 : linearGL n).1))
  obtain ⟨_, _, _, der⟩ := Graph.GraphBandOrders.decays_profile (base n) 3
  obtain ⟨N, hN, big⟩ := (mem_nhds_subtype _ _ _).1
    (((continuous_iff_continuousAt.2 fun σ => (der σ).1.continuousAt).comp continuous_position).continuousAt.eventually_const_le lt)
  obtain ⟨ε, pε, frame⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (Tests.Flat.eventually_frame (one_mem _) hN)
  have := HasField.neZero n
  refine (exists_deep n pε).imp fun δ ⟨pδ, deep⟩ => ⟨pδ, fun P _ => ?_⟩
  obtain ⟨E, H, C₂, dom, lower, sharp⟩ := deep ⟨(hasUnits_views P).1.1, (hasUnits_views P).1.2⟩
  let Θ (p : P) := max ((view (pair p).det 1).G (Test.cell F 0 1)) 0
  refine ⟨|C₂| + 2 / m * C₁, by positivity, fun p => max (E p - 2 / m * Θ p) 0, isVertical_of_two (C := 0)
    (.max (.sub ⟨_, dom⟩ (.const_mul (.max (.of_unit ((hasUnits_views P).2.unit _)) .zero) _)) .zero) (fun _ => le_max_right ..) ?_,
    fun p b x h ⟨b', hb', r⟩ => ?_⟩
  · filter_upwards [almost_tropical P rank] with p trop z _
    rw [zero_mul, max_le_iff, and_iff_left le_rfl, sub_nonpos]
    obtain l | l := le_or_gt (E p) 0
    · exact l.trans (by positivity)
    obtain ⟨g, near, stays, le⟩ := sharp p (Tube.view_z.trans z) l
    obtain ⟨h, mN, lin, e⟩ := frame near _ (pair p).fixed stays
    rw [← e] at stays le
    obtain ⟨i, hi⟩ := (trop h lin stays).le
    have S := le_hasSum (hasSum_thetaUnit (pair p).det_fixed ((pair p).isFinite_det.2 (isFinite_of_stays (h := ⟨h, lin⟩) stays)) 0)
      (Tube.position h) fun _ _ => mul_nonneg (graph_nonneg ..) (Graph.GraphBandOrders.profile_pos two _).le
    rw [theta, sub_zero] at S
    replace S := (mul_le_mul_of_nonneg_left (@big ⟨h, lin⟩ mN) (graph_nonneg ..)).trans (S.trans (le_max_left _ 0))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left S (by positivity))
    rw [mul_left_comm, div_mul_cancel₀ _ pm.ne']
    unfold Tube.term Tube.left Tube.right at hi
    linarith [stays.age_nonneg ((Tube.coords n).vec (Pi.single i 1)), stays.mirror.age_nonneg ((Tube.coords n).covec (Pi.single i 1))]
  have z : 0 ≤ pole p := Chain.z_nonneg _
  have h₁ := lower p b h
  have h₂ := upper hb' r
  rw [Tube.view_z] at h₁ h₂
  rw [z_eq_of_fieldAnomaly (pair p).first] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (max_le h₂ (by positivity) : Θ p ≤ _) (show 0 ≤ 2 / m by positivity)
  unfold pole at z ⊢
  linarith [le_max_left (E p - 2 / m * Θ p) 0, mul_le_mul_of_nonneg_right (le_abs_self C₂) z,
    show 0 ≤ |C₂| * (‖x.2.1 0 * x.2.2 0‖ ^ 2)⁻¹ * (pair p).chain.z by positivity]

theorem exists_isBase (rank : 2 ≤ frank n) (K : Complexify n k) (K' : Complexify (base n) 1) : ∃ r > 0,
    ∀ {P : Type} [PairPlaces n P] [TopologicalSpace P] [DiscreteTopology P] {A : units P}, fib A = pole → ∀ (Z : Sheet k A) {M y} (x : P → Point 1),
      (∀ p ∈ Z.S, (OnLeaf K (view (pair p).chain 1) M y (Z.pt p) ∧ offset (Z.pt p) ≤ r) ∧ OnBase K' p (x p)) →
      Z.IsBase (fun p => ‖(x p).1 0 0‖ ^ 2) fun p => ‖(x p).2.1 0 * (x p).2.2 0‖ ^ 2 := by
  obtain ⟨δ, pδ, bound⟩ := exists_boundary rank K'
  obtain ⟨L, pL, comp⟩ := exists_comparable K
  refine ⟨δ / L, by positivity, fun {P _ _ _ A} hA Z M y x h => ?_⟩
  obtain ⟨C, pC, D, v, bound⟩ := bound P
  rw [← hA] at v bound
  have z (p : P) : (view (pair p).det 1).z = fib A p := by rw [Tube.view_z, z_eq_of_fieldAnomaly (pair p).first, hA]
  have length {p} (m : p ∈ Z.S) : ‖(x p).1 0 0‖ ^ 2 + ‖(x p).2.1 0 * (x p).2.2 0‖ ^ 2 = normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) := by
    obtain ⟨⟨⟨b, hb, r, -⟩, -⟩, b', hb', r'⟩ := h p m
    have e := r'.length hb'
    rw [r.length hb]
    rw [Tube.view_z, view_one_mirror_z, ← Chain.fieldMirror_z] at e ⊢
    rw [← z_eq_of_fieldAnomaly (pair p).first, ← z_eq_of_fieldAnomaly (pair p).second, ← e]
    simp [detAt, detSigma, ← Complex.sq_norm, dotProduct, mul_comm]
  refine ⟨fun _ => ⟨sq_nonneg _, sq_nonneg _⟩, length, fun t ε pε => ?_, ?_⟩
  · obtain ⟨φ, a, c, bump, zero, near⟩ := exists_zonal t pε
    refine ⟨_, add_mem (Submodule.smul_mem _ a ((hasUnits_views P).2.unit (Test.cell (K'.schwartz bump) 0 1))) (Submodule.smul_mem _ c A.2), fun p m => ?_⟩
    obtain ⟨-, b, hb, r⟩ := h p m
    have pos := Z.pos m
    have e : (view (pair p).det 1).G (Test.cell (K'.schwartz bump) 0 1) = fib A p * cellGreen 1 0 φ (x p) := by
      rw [← z]; simpa [← Pi.zero_def] using (r.green_eq hb bump zero one_ne_zero 0).2
    refine le_of_eq_of_le ?_ (near (x p) (by simpa [funext_iff] using (r.tame hb).p_ne) ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, ← show fib A p = A.1 p from max_eq_left (le_of_lt (by simpa [fib] using pos))]
      congr 2; field_simp
    · grw [length m, ← Complex.normSq_nonneg (detSigma _), ← Complex.sq_norm, ← Z.label m]; norm_num
  obtain ⟨N, pN, hN⟩ := ((isCompact_closedBall (fun i j => if i = j then 1 else 0, 0) (δ / L)).image
    (f := fun x : (Fin k → Fin k → ℂ) × (Fin k → Fin k → ℂ) => normSq (Matrix.of x.1).det + normSq (∑ b, ∑ a, (Matrix.of x.1).adjugate b a * x.2 a b))
    ((Complex.continuous_normSq.comp (Continuous.matrix_det continuous_fst)).add (Complex.continuous_normSq.comp
      (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
        ((Continuous.matrix_adjugate continuous_fst).matrix_elem b a).mul (by fun_prop))))).isBounded.exists_pos_norm_le
  have pD (p) : 0 ≤ D p := v.nonneg p
  refine ⟨fun p => N * D p + (N * (C + |Real.log L|) + C) * fib A p, ⟨v.1, v.2, (v.divisor.const_mul _).add (v.1.isDivisor.const_mul _),
    fun p => by have := pD p; have := fib_nonneg A p; dsimp; positivity, fun y => ?_⟩, fun p m => ?_⟩
  · rw [cl_add, cl_mul, cl_mul]; simp only [add_mul, smul_mul_assoc, map_add, map_smul, v.eq, Region.isVertical_fib.eq]; simp
  obtain ⟨⟨⟨b, hb, r, -⟩, near⟩, on⟩ := h p m
  have pos := Z.pos m
  have h₁ := bound p b (x p) (((comp r).1 hb).mono ((le_div_iff₀' pL).1 near)) on
  have h₂ : rho b ≤ L * ‖(matrices (Z.pt p)).2‖ := by
    grw [(comp (c := view (pair p).chain 1) r).2.2, show ‖(Z.pt p).2.2‖ * ‖(Z.pt p).2.1‖ ≤ _ from (offset_spec (fun i j => if i = j then 1 else 0, (Z.pt p).2)).2]
    simp [offset, matrices]
  have h₃ := Real.log_le_log (rho_pos hb) h₂
  grw [Real.log_mul pL.ne' (pos_of_mul_pos_right ((rho_pos hb).trans_le h₂) pL.le).ne', le_abs_self (Real.log L)] at h₃
  have h₄ : ‖(x p).2.1 0 * (x p).2.2 0‖ ^ 2 ≤ N := by
    refine (le_add_of_nonneg_left (sq_nonneg _)).trans (le_of_eq_of_le ((length m).trans ?_) (le_of_abs_le (hN _ ⟨_, near, rfl⟩)))
    simp only [detAt, detSigma, dotProduct, Matrix.mulVec, Finset.mul_sum, matrices]
    congr! 4; ring
  have pB := sq_nonneg ‖(x p).2.1 0 * (x p).2.2 0‖
  generalize ‖(x p).2.1 0 * (x p).2.2 0‖ ^ 2 = B at h₁ h₄ pB
  have := pD p
  linarith [mul_le_mul_of_nonneg_left h₁ pB, mul_le_mul_of_nonneg_left h₃ (mul_nonneg pB pos.le),
    mul_le_mul_of_nonneg_left (mul_inv_le_one (a := B)) (mul_nonneg pC pos.le),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ D p + (C + |Real.log L|) * fib A p by positivity)]

end FormsAsCovers.Infinity.Patch
