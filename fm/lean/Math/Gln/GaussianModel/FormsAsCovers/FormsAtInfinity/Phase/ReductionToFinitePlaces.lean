import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.GenericFibre

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Chain FormsAsCovers.Graph Set Filter Topology Patch NumberField
open Grand.Limit hiding Tame
open FormsAsCovers.Tube (view Stays)
open scoped Matrix

variable {n k : ℕ} {P : Type}

noncomputable def complexDet (K : Complexify n k) (a : Matrix (Fin n) (Fin n) ℝ) : ℂ := (Matrix.of fun i j => K.e (a *ᵥ K.e.symm (Pi.single j 1)) i).det

@[fun_prop] theorem continuous_complex_det (K : Complexify n k) : Continuous (complexDet K) :=
  .matrix_det (continuous_matrix fun i _ => (continuous_apply i).comp (K.e.continuous_of_finiteDimensional.comp (continuous_id.matrix_mulVec continuous_const)))

theorem complexDet_eq_detAt {K : Complexify n k} {b x} (h : Represents K b x) : complexDet K b.g = detAt x := by simp [complexDet, h.pos, detAt]

theorem exists_compact (K : Complexify n k) {S : Set (Fin k → Fin k → ℂ)} (c : IsCompact S) :
    ∃ T, IsCompact T ∧ ∀ {b x}, Represents K b x → x.1 ∈ S → b.g ∈ T :=
  ⟨_, c.image (f := fun g => Matrix.of fun a i => K.e.symm (Matrix.of g *ᵥ K.e (Pi.single i 1)) a) (continuous_matrix fun a _ =>
    (continuous_apply a).comp (K.e.symm.continuous_of_finiteDimensional.comp (continuous_id.matrix_mulVec continuous_const))),
    fun h m => ⟨_, m, by simp only [← h.pos]; ext; simp⟩⟩

theorem isClosed_wrong {m l} (K : Complexify n k) (K' : Complexify m l) (δ₀ : ℂ) (ε : ℝ) : IsClosed {a : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ |
    a.1 * K.J = K.J * a.1 ∧ a.2 * K'.J = K'.J * a.2 ∧ 4⁻¹ ≤ a.1.det ∧ a.2.det = a.1.det ∧ ε ≤ ‖complexDet K a.1 ^ 4 - δ₀ * complexDet K' a.2 ^ 4‖} := by
  refine .and (isClosed_eq ?_ ?_) (.and (isClosed_eq ?_ ?_) (.and (isClosed_le ?_ ?_) (.and (isClosed_eq ?_ ?_) (isClosed_le ?_ ?_)))) <;> fun_prop

open MatrixOrder in
theorem exists_trace_le (M : Matrix (Fin n) (Fin n) ℝ) : ∃ L > 0, ∀ q : Matrix (Fin n) (Fin n) ℝ, q.PosSemidef → (M * q * Mᵀ).trace ≤ L * q.trace := by
  refine ⟨∑ i, ∑ j, M i j ^ 2 + 1, by positivity, fun q h => le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h.trace_nonneg)⟩
  obtain ⟨B, rfl : q = B * Bᵀ⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 h.nonneg
  have e (B : Matrix (Fin n) (Fin n) ℝ) : (B * Bᵀ).trace = ∑ i, ∑ j, B i j ^ 2 := by simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [← mul_assoc, mul_assoc (M * B), ← Matrix.transpose_mul, e, e, Finset.sum_comm (f := (B · · ^ 2)), Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq .univ (M i) (B · j)

theorem exists_deep_at [NeZero n] [Divisors P] {c : P → Chain n} (U : Tests.Flat.IsUnits c) {a : Matrix (Fin n) (Fin n) ℝ} (ne : a.det ≠ 0) {N} (m : N ∈ 𝓝 a) :
    ∃ V ∈ 𝓝 a, ∃ D : P → ℝ, IsDivisor D ∧ (∀ p (b : BlurredBall n n), (c p).IsSmoothedChain b → b.g ∈ V → -((c p).z * Real.log (rho b)) ≤ D p) ∧
      ∀ p, (c p).z = 0 → 0 < D p → ∃ g : GL (Fin n) ℝ, g.1 ∈ N ∧ Stays ((join g 1)⁻¹ • c p) := by
  obtain ⟨a, rfl⟩ := (Matrix.isUnit_iff_isUnit_det a).2 ne.isUnit
  obtain ⟨ε, pε, frame⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((Continuous.tendsto' (f := fun g : GL (Fin n) ℝ => (a * g).1) (by fun_prop) 1 a (by simp)).comp Tests.Flat.tendsto_frame).eventually m)
  obtain ⟨δ, pδ, deep⟩ := exists_deep n pε
  obtain ⟨D, H, C, dom, lower, sharp⟩ := deep (U.smul (join a⁻¹ 1))
  obtain ⟨L, pL, trace⟩ := exists_trace_le a⁻¹.1
  obtain ⟨u, unit, eu⟩ := HasUnits.exists_z (c := c) ⟨U.1, U.2⟩
  refine ⟨_, eventually_all.2 fun i : Fin n => (Continuous.tendsto' (f := fun g : Matrix (Fin n) (Fin n) ℝ =>
      ‖WithLp.toLp 2 ((a⁻¹.1 * g) *ᵥ Pi.single i 1) - EuclideanSpace.single i 1‖) (by fun_prop) a 0
      (by simp only [a.inv_mul, Matrix.one_mulVec]; simp)).eventually_le_const pδ,
    fun p => max (D p + C * (c p).z) (-Real.log δ * (c p).z) + Real.log √L * (c p).z, ?_, fun p b h near => ?_, fun p z pos => ?_⟩
  · have z : IsDivisor fun p => (c p).z := ((IsDivisor.of_unit unit).max .zero).congr fun p => (eu p).symm
    exact ((IsDivisor.add ⟨H, dom⟩ (z.const_mul _)).max (z.const_mul _)).add (z.const_mul _)
  · have h' := h.smul (g := a⁻¹) (k := 1)
    generalize _ / (c p).z = t at h'
    have le : rho ((b.flow t).act a⁻¹ 1) ≤ √L * rho b := by
      change √(Real.exp (-2 * t) • b.q).trace * √(a⁻¹.1 * Real.exp (2 * t) • b.q' * a⁻¹.1ᵀ).trace ≤ _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      grw [trace _ b.q'_nonneg]
      simp only [Real.sqrt_mul (Real.exp_nonneg _), Real.sqrt_mul pL.le, rho]
      rw [neg_mul, Real.exp_neg, Real.sqrt_inv]; exact le_of_eq (by field_simp)
    replace le := mul_le_mul_of_nonneg_left ((Real.log_le_log (rho_pos h') le).trans_eq (Real.log_mul (by positivity) (rho_pos h).ne')) h.z_pos.le
    rw [← sub_le_iff_le_add, le_max_iff]
    refine (le_total (rho ((b.flow t).act a⁻¹ 1)) δ).imp (fun l => ?_) fun l => ?_
    · have := lower p _ ⟨h', near, l⟩
      rw [smul_z] at this; linarith
    · linarith [mul_le_mul_of_nonneg_left (Real.log_le_log pδ l) h.z_pos.le]
  obtain ⟨g, near, s, -⟩ := sharp p (by simpa) (by simpa [z] using pos)
  refine ⟨a * Tests.Flat.frame g, frame near, ?_⟩
  rwa [show (join (a * Tests.Flat.frame g) 1)⁻¹ = (join (Tests.Flat.frame g) 1)⁻¹ * join a⁻¹ 1 by simp only [Tube.join_inv]; simp [Chain.join, 𝔸.joinGL_mul], mul_smul]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (P) in
def HasPhase [PairPlaces n P] (K : Complexify n k) (K' : Complexify (base n) 1) (δ₀ : ℂ) : Prop := ∀ᶠ p in Near.Cross.horizontal P, ∀ g g',
  Commute g.1 K.J → Commute g'.1 K'.J → Stays ((join g 1)⁻¹ • view (pair p).chain 1) → Stays ((join g' 1)⁻¹ • view (pair p).det 1) →
    |g.1.det| < 2 * |g'.1.det| → |g'.1.det| < 2 * |g.1.det| → complexDet K g ^ 4 = δ₀ * complexDet K' g' ^ 4

theorem eventually_linear {a : Matrix (Fin n) (Fin n) ℝ} (ne : a.det ≠ 0) {i} (comm : Commute a ((GraphBandOrders.acting n i).map Int.cast)) :
    ∀ᶠ x in 𝓝 a, ∀ (g : GL (Fin n) ℝ) (c : Chain n), g.1 = x → c.IsFixed → Stays ((join g 1)⁻¹ • view c 1) → Commute g.1 ((GraphBandOrders.acting n i).map Int.cast) := by
  obtain rfl | nz := eq_or_ne i 0
  · simp [GraphBandOrders.acting]
  obtain ⟨a, rfl⟩ := (Matrix.isUnit_iff_isUnit_det a).2 ne.isUnit
  have t : Tendsto (fun x => x⁻¹ * ((GraphBandOrders.acting n i).map Int.cast * x)) (𝓝 a.1) (𝓝 (a.1⁻¹ * ((GraphBandOrders.acting n i).map Int.cast * a.1))) :=
    (continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ ne)).mul (continuousAt_const.mul continuousAt_id)
  rw [← comm.eq, ← Matrix.coe_units_inv, a.inv_mul_cancel_left] at t
  filter_upwards [eventually_all.2 fun u => eventually_all.2 fun v => Metric.tendsto_nhds.1 ((t.apply_nhds u).apply_nhds v) 1 one_pos]
  rintro _ near g c rfl fixed s
  obtain ⟨h, int, keeps⟩ := GraphBandOrders.acts_view fixed (by simpa using s.sharp) (one_mem _) i nz
  obtain ⟨r, T, e⟩ := s.nonempty
  replace T := (mem_times_smul ..).1 (Tube.join_inv ▸ T)
  rw [← Tube.join_inv, inv_inv] at T
  refine (g.inv_mul_eq_iff_eq_mul.1 (Matrix.ext fun u v => ?_)).symm
  obtain ⟨x, m, real, win⟩ := Tube.mem_points_inv.1 (e.ge (Tube.ι_mem (Pi.single v 1)))
  obtain ⟨w, k⟩ := e.le (Tube.mem_points_inv (v := .toLp 2 ((g⁻¹.1 * ((GraphBandOrders.acting n i).map Int.cast * g.1)) *ᵥ Tube.ι (Pi.single v 1))) |>.2
    ⟨_, group_of_mem _ T ▸ keeps _ (atomic_radius _ T) x (group_of_mem _ T ▸ m), by
      rw [Matrix.mulVec_mulVec, g.mul_inv_cancel_left, ← Matrix.mulVec_mulVec, ← show (𝔸.real x).ofLp = g.1 *ᵥ _ from congrArg WithLp.ofLp real, int]
      ext; simp [Matrix.mulVec, dotProduct, Prod.fst_sum, GraphBandOrders.acting], int.mem win⟩)
  replace k : (w u : ℝ) = (g⁻¹.1 * ((GraphBandOrders.acting n i).map Int.cast * g.1) : Matrix _ _ ℝ) u v :=
    (congrArg (· u) k).trans (by simp [Matrix.mulVec, dotProduct, Pi.single_apply, -Matrix.coe_units_inv])
  have := near u v
  rw [← Matrix.coe_units_inv, ← k, Matrix.map_apply, Real.dist_eq] at this
  exact k.symm.trans (congrArg Int.cast (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this))))

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} {K : Complexify n k} {K' : Complexify (base n) 1} {δ₀ : ℂ}

theorem HasPhase.exists_vertical [PairPlaces n P] (h : HasPhase P K K' δ₀) (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i)
    {T : Set (_ × _)} (c : IsCompact T) (wrong : ∀ a ∈ T, Commute a.1 K.J ∧ Commute a.2 K'.J ∧ 0 < a.1.det ∧ a.2.det = a.1.det ∧ complexDet K a.1 ^ 4 ≠ δ₀ * complexDet K' a.2 ^ 4) :
    ∃ D : P → ℝ, IsVertical pole D ∧ ∀ p (b : BlurredBall n n) (b' : BlurredBall (base n) (base n)), (view (pair p).chain 1).IsSmoothedChain b →
      (view (pair p).det 1).IsSmoothedChain b' → (b.g, b'.g) ∈ T → ∀ r, rho b ≤ r → rho b' ≤ r → -(pole p * Real.log r) ≤ D p := by
  have := HasField.neZero n
  have vertical {D : P → ℝ} (a : IsDivisor D) (z : ∀ᶠ p in Near.Cross.horizontal P, D p ≤ 0) : IsVertical pole fun p => max (D p) 0 :=
    ⟨convex_pole, fun _ => z_nonneg _, a.max .zero, fun _ => le_max_right .., fun x => by
      rw [mul_comm _ (cl pole), mul_assoc]
      exact @deg_eq_zero _ P (Near.Cross.fibreMeets P) _ (a.max .zero) (fun _ => le_max_right ..) (z.mono fun _ => max_eq_right) x⟩
  suffices ∃ D : P → ℝ, IsDivisor D ∧ (∀ᶠ p in Near.Cross.horizontal P, D p ≤ 0) ∧ ∀ p (b : BlurredBall n n) (b' : BlurredBall (base n) (base n)),
      (view (pair p).chain 1).IsSmoothedChain b → (view (pair p).det 1).IsSmoothedChain b' → (b.g, b'.g) ∈ T → ∀ r, rho b ≤ r → rho b' ≤ r → -(pole p * Real.log r) ≤ D p from
    this.elim fun D ⟨a, o, l⟩ => ⟨_, vertical a o, fun p b b' x y m r u v => le_max_of_le_left (l p b b' x y m r u v)⟩
  refine c.induction_on ⟨_, .zero, by simp⟩ (fun _ _ l ⟨D, a, o, k⟩ => ⟨D, a, o, fun p b b' x y m => k p b b' x y (l m)⟩)
    (fun _ _ ⟨_, a, o, k⟩ ⟨_, a', o', k'⟩ => ⟨_, a.max a', (o.and o').mono fun _ => max_le_iff.2, fun p b b' x y m r u v =>
      le_max_iff.2 (m.imp (k p b b' x y · r u v) (k' p b b' x y · r u v))⟩) fun a m => ?_
  obtain ⟨c₁, c₂, pos, same, ne⟩ := wrong a m
  obtain ⟨N, hN, N', hN', sub⟩ := mem_nhds_prod_iff.1 <| IsOpen.mem_nhds (x := a)
    (s := {a | |a.1.det| < 2 * |a.2.det| ∧ |a.2.det| < 2 * |a.1.det| ∧ complexDet K a.1 ^ 4 ≠ δ₀ * complexDet K' a.2 ^ 4})
    ((isOpen_lt (by fun_prop) (by fun_prop)).and ((isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_ne_fun (by fun_prop) (by fun_prop))))
    (by simp [same, pos.ne', ne])
  rw [Complexify.J, rot] at c₁
  rw [Complexify.J, rot'] at c₂
  obtain ⟨V, hV, D, d, low, tube⟩ := exists_deep_at ⟨(hasUnits_views P).1.1, (hasUnits_views P).1.2⟩ pos.ne' (inter_mem hN (eventually_linear pos.ne' c₁))
  obtain ⟨V', hV', D', d', low', tube'⟩ := exists_deep_at ⟨(hasUnits_views P).2.1, (hasUnits_views P).2.2⟩ (same.trans_ne pos.ne')
    (inter_mem hN' (eventually_linear (n := base n) (same.trans_ne pos.ne') c₂))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hV hV'), _, d.min d', ?_, fun p b b' x y m r u v => ?_⟩
  · filter_upwards [h, Near.Cross.horizontal_pole] with p h z
    by_contra! l
    obtain ⟨g, m, s⟩ := tube p (by simpa) (lt_min_iff.1 l).1
    obtain ⟨g', m', s'⟩ := tube' p (by simpa [z_eq_of_fieldAnomaly (pair p).first]) (lt_min_iff.1 l).2
    obtain ⟨u, v, ne⟩ := sub (mk_mem_prod m.1 m'.1)
    exact ne (h g g' (by rw [Complexify.J, rot]; exact m.2 g _ rfl (pair p).fixed s) (by rw [Complexify.J, rot']; exact m'.2 g' _ rfl (pair p).det_fixed s') s s' u v)
  have := (pair p).chain.z_nonneg
  have := rho_pos x
  have := rho_pos y
  refine le_min (le_trans ?_ (low p b x m.1)) (le_trans ?_ (low' p b' y m.2)) <;> simp only [Tube.view_z, z_eq_of_fieldAnomaly (pair p).first] <;> gcongr

set_option maxHeartbeats 600000 in
theorem almost_phase_of_finite (rank : 2 ≤ frank n) {K : Complexify n (frank n)} (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i) : ∃ r > 0,
    ∀ {P : Type} [PairPlaces n P] [TopologicalSpace P] [DiscreteTopology P] {A : units P}, fib A = pole → ∀ (Z : Sheet (frank n) A) {M y} (q : P → Point 1),
      (∀ p ∈ Z.S, (OnLeaf K (view (pair p).chain 1) M y (Z.pt p) ∧ offset (Z.pt p) ≤ r) ∧ OnBase K' p (q p)) →
      (∀ p ∈ Z.S, ‖(q p).1 0 0‖ = ‖detAt (Z.pt p)‖) → ∀ δ₀ : Circle, HasPhase P K K' δ₀ →
      ∀ᶠ p in almost P, p ∈ Z.S → offset (Z.pt p) < Z.δ / 20 → detAt (Z.pt p) ^ 4 = δ₀ * (q p).1 0 0 ^ 4 := by
  obtain ⟨r, pr, main⟩ := almost_phase rank K K'
  obtain ⟨r', pr', base⟩ := exists_isBase rank K K'
  refine ⟨_, lt_min pr pr', fun {P _ _ _ A} hA Z M y q on modulus δ₀ h => ?_⟩
  simp only [le_min_iff] at on
  refine main hA Z q (fun p m => (on p m).imp_left (.imp_right And.left)) modulus δ₀ fun ε pε => ?_
  have length {p} := (base hA Z q fun p m => (on p m).imp_left (.imp_right And.right)).length (p := p)
  have ball := isCompact_closedBall (fun i j : Fin (frank n) => if i = j then (1 : ℂ) else 0) r
  obtain ⟨B, pB, bound⟩ := (ball.image (f := fun g => ((Matrix.of g).det, ∑ b, ∑ a, ‖(Matrix.of g).adjugate b a‖))
    (.prodMk (Continuous.matrix_det continuous_id) (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
      ((Continuous.matrix_adjugate continuous_id).matrix_elem b a).norm))).isBounded.exists_pos_norm_le
  obtain ⟨T, c, mem⟩ := exists_compact K ball
  obtain ⟨T', c', mem'⟩ := exists_compact K' (isCompact_closedBall 0 B)
  obtain ⟨D, v, le⟩ := h.exists_vertical rot rot' ((c.prod c').inter_right (isClosed_wrong K K' δ₀ ε)) fun a m =>
    ⟨m.2.1, m.2.2.1, lt_of_lt_of_le (by simp) m.2.2.2.1, m.2.2.2.2.1, norm_sub_pos_iff.1 (pε.trans_le m.2.2.2.2.2)⟩
  obtain ⟨L, pL, comp⟩ := exists_comparable K
  obtain ⟨L', pL', comp'⟩ := exists_comparable K'
  rw [← hA] at v le
  refine ⟨fun p => D p + |Real.log (max L (L' * B))| * fib A p, ⟨v.1, v.2, v.divisor.add (v.1.isDivisor.const_mul _),
    fun p => add_nonneg (v.nonneg p) (mul_nonneg (abs_nonneg _) (fib_nonneg A p)), fun y => ?_⟩, fun p m far => ?_⟩
  · rw [cl_add, cl_mul]; simp only [add_mul, smul_mul_assoc, map_add, map_smul, v.eq, Region.isVertical_fib.eq]; simp
  obtain ⟨⟨⟨b, hb, s, -⟩, near, -⟩, b', hb', s'⟩ := on p m
  replace near := le_of_max_le_left near
  obtain ⟨b₁, b₂⟩ := norm_prod_le_iff.1 (bound _ ⟨_, near, rfl⟩)
  have comm {n k} {K : Complexify n k} {b x} (h : Represents K b x) : b.g * K.J = K.J * b.g :=
    Matrix.ext_iff_mulVec.2 fun v => K.e.injective (by simp only [← Matrix.mulVec_mulVec, h.pos, K.e_J, Matrix.mulVec_smul])
  have h₁ : rho b ≤ max L (L' * B) * ‖(matrices (Z.pt p)).2‖ := by
    grw [← le_max_left, (comp (c := view (pair p).chain 1) s).2.2,
      show ‖(Z.pt p).2.2‖ * ‖(Z.pt p).2.1‖ ≤ _ from (offset_spec (fun i j => if i = j then 1 else 0, (Z.pt p).2)).2]
    simp [offset, Patch.matrices]
  have h₂ : rho b' ≤ max L (L' * B) * ‖(matrices (Z.pt p)).2‖ := by
    have e : ‖(q p).2.1 0 * (q p).2.2 0‖ = ‖detSigma (Z.pt p)‖ := by simpa [← Complex.sq_norm, modulus p m, -norm_mul, -Complex.norm_mul] using length m
    have one (v : Vec 1) : ‖v‖ ≤ ‖v 0‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (by simp)
    grw [← le_max_right, (comp' (c := view (pair p).det 1) s').2.2, one, one, mul_comm ‖(q p).2.2 0‖, ← norm_mul, e, mul_assoc, ← le_of_abs_le b₂]
    gcongr
    simp only [detSigma, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun u _ => norm_sum_le_of_le _ fun v _ => ?_
    rw [mul_left_comm, mul_comm ((Z.pt p).2.2 u)]
    exact norm_mul_le_of_le le_rfl ((norm_le_pi_norm ((matrices (Z.pt p)).2 v) u).trans (norm_le_pi_norm _ v))
  have base : detAt (q p) = (q p).1 0 0 := Matrix.det_fin_one _
  have := le p b b' hb hb' ⟨⟨mem s near, mem' s' (by simpa [pi_norm_le_iff_of_nonneg pB.le] using (modulus p m).trans_le b₁)⟩, comm s, comm s',
    by grw [s.det_g, ← Z.label m]; norm_num, by simp only [s.det_g, s'.det_g, base, modulus p m], by simpa only [complexDet_eq_detAt s, complexDet_eq_detAt s', base]⟩ _ h₁ h₂
  rw [Real.log_mul (by positivity) (right_ne_zero_of_mul ((rho_pos hb).trans_le h₁).ne')] at this
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log (max L (L' * B)))) (fib_nonneg A p)]

end FormsAsCovers.Infinity.Phase
