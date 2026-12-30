import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.OrbitIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasisExpansion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ExtensionByZero

noncomputable section
namespace ProPGrothendieck.IR
open Filter Matrix IsUltrametricDist ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.SurfaceGroupOuterActions (Fr ActionLogarithm an_holds₂ cb)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E} {O : Subgroup X.Q}
theorem exists_norm_le_of_zmod_vanish_padic {φ : X.Q → ℚ_[p]} (h : IsZeroExtendedHom O φ) : ∃ M, ∀ m n, (∀ g : X.Q → ZMod (p ^ m), IsZeroExtendedHom O g → g n = 0) → ‖φ n‖ ≤ M * (p : ℝ)⁻¹ ^ m := by
  obtain ⟨M, -, hM⟩ := (isCompact_range h.1).isBounded.exists_pos_norm_le
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[p] M
  have a0 : 0 < ‖a‖ := ((norm_nonneg _).trans (hM _ ⟨1, rfl⟩)).trans_lt ha
  let g : X.Q → ℤ_[p] := fun y => ⟨a⁻¹ * φ y, by rw [norm_mul, norm_inv, inv_mul_le_one₀ a0]; exact (hM _ ⟨y, rfl⟩).trans ha.le⟩
  have gc : Continuous g := (h.1.const_mul _).subtype_mk _
  refine ⟨‖a‖, fun m n u => ?_⟩
  have : (0 : ℝ) < (p : ℝ)⁻¹ ^ m := pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) _
  have lc : IsLocallyConstant (PadicInt.toZModPow (p := p) m) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    mem_of_superset (Metric.closedBall_mem_nhds x this) fun z s => (toZModPow_eq_iff_norm_sub_le₂ m z x).2 (by simpa [dist_eq_norm] using s)
  have := (toZModPow_eq_iff_norm_sub_le₂ m (g n) 0).1 ((u (PadicInt.toZModPow m ∘ g) ⟨lc.continuous.comp gc, fun x v => by
    rw [Function.comp_apply, show g x = 0 from Subtype.ext (by simp [g, h.2.1 x v]), map_zero], fun x v y w => by
    simp only [Function.comp_apply, ← map_add]; exact congrArg _ (Subtype.ext (by simp [g, h.2.2 x v y w, mul_add]; rfl))⟩).trans (map_zero _).symm)
  rw [sub_zero, PadicInt.norm_def, norm_mul, norm_inv] at this
  exact (inv_mul_le_iff₀ a0).1 this
theorem exists_norm_le_of_zmod_vanish (s : IsOpenActionStableSubgroup O) {f : X.F} (h : IsZeroExtendedHom O f) : ∃ M, ∀ m n, (∀ g : X.Q → ZMod (p ^ m), IsZeroExtendedHom O g → g n = 0) → ‖f n‖ ≤ M * (p : ℝ)⁻¹ ^ m := by
  obtain ⟨-, d, ρ, φ, t, a⟩ := ((layerCohomology_of_basisDualToPoints basisDualToPoints_holds).1 p X O).2 s
  obtain ⟨x, rfl⟩ := (((layerCohomology_of_basisDualToPoints basisDualToPoints_holds).2 p X _ ρ φ O t a).2.2.2.2.2.2.1 f).2 h
  choose M hM using fun i => exists_norm_le_of_zmod_vanish_padic (isZeroExtendedHom_of_homBasis a i)
  refine ⟨∑ i, M i * ‖x i‖, fun m n u => ?_⟩
  simp only [cb, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, mul_right_comm]
  gcongr
  exact hM i m n u
theorem continuous_log_matrix (s : IsOpenActionStableSubgroup O) {j} (u : Fin j → G) (f : Fin j → X.F) (h : ∀ i, IsZeroExtendedHom O (f i)) : Continuous fun q => of fun a i => ActionLogarithm (u a).1 (f i) q :=
  continuous_matrix fun _ i => (action_pow_pow_sub_norm_bound an_holds₂ s.1 (polynomial_two_of_isZeroExtendedHom _ _ (h i)) _).1
theorem pow_dvd_index_of_log_det_bound (s : IsOpenActionStableSubgroup O) {j} (u : Fin j → G) (f : Fin j → X.F) (h : ∀ i, IsZeroExtendedHom O (f i)) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ c in atTop, ∀ m, ∀ N ≤ O, IsOpenActionStableSubgroup N → (∀ n ∈ N, ∀ g : X.Q → ZMod (p ^ m), IsZeroExtendedHom O g → g n = 0) → ∀ q (l : ℕ), q ^ l ∈ O → ε ≤ ‖(of fun a i => ActionLogarithm (u a).1 (f i) (q ^ l)).det‖ →
      ∀ S : Subgroup G, (∀ u, u ∈ S ↔ ∃ y, (y * q * y⁻¹)⁻¹ * X.κ u q ∈ N) → p ^ (j * m) ∣ p ^ c * S.index := by
  obtain ⟨K, K0, hK⟩ := exists_norm_le_mul_norm_vecMul_of_le_det _ (continuous_log_matrix s u f h) e0
  obtain ⟨k, v, hv⟩ := norm_sub_vecMul_log_matrix_le s u f (fun i => polynomial_two_of_isZeroExtendedHom _ _ (h i)) (η := (2 * K)⁻¹) (by positivity)
  choose M hM using fun i => exists_norm_le_of_zmod_vanish s (h i)
  obtain ⟨e, he⟩ := (eventually_mul_inv_pow_lt (p := p) (2 * K * (‖((p : ℂ_[p]) ^ k)⁻¹‖ * ‖M‖)) one_pos).exists
  have := O.quotient_finite_of_isOpen s.1
  have on := normal_of_stable s
  filter_upwards [eventually_ge_atTop (j * e + O.index)] with c hc m N NO sN hN q l ql hq S hS
  have := normal_of_stable sN
  rcases le_total m e with a | a
  · exact (pow_dvd_pow _ (((Nat.mul_le_mul_left j a).trans (Nat.le_add_right _ _)).trans hc)).mul_right _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le a
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  have : ∀ w : G, ∃ y : X.Q, ∀ i, ‖f i (X.κ w (q ^ l)) - f i (y⁻¹ * X.κ (w : G ⧸ S).out (q ^ l) * y)‖ ≤ ‖M‖ * (p : ℝ)⁻¹ ^ (e + n) := fun w => by
    obtain ⟨y, hy⟩ := (hS _).1 (QuotientGroup.eq.1 (w : G ⧸ S).out_eq')
    generalize (w : G ⧸ S).out = r at hy
    have z := sN.2 r _ (QuotientGroup.eq.1 (show (((y * q * y⁻¹) ^ l : X.Q) : X.Q ⧸ N) = (X.κ (r⁻¹ * w : G) q ^ l : X.Q) from congrArg (· ^ l) (QuotientGroup.eq.2 hy)))
    refine ⟨(X.κ r y)⁻¹, fun i => le_trans (le_of_eq ?_) ((hM i _ _ (hN _ z)).trans ?_)⟩
    · have := (h i).2.2 _ (on.conj_mem' _ (s.2 r _ ql) (X.κ r y)⁻¹) _ (NO z)
      rw [← sub_eq_of_eq_add' this, conj_pow]
      simp [mul_assoc]
    · gcongr; exact (le_abs_self _).trans (norm_le_pi_norm M i)
  choose y hy using this
  rw [mul_add, pow_add]
  refine (mul_dvd_mul_left _ (pow_dvd_pow_card_mul_index S (fun w => ?_) j n v (fun t => (y (v t) : X.Q ⧸ O)) fun t t' a b => ?_)).trans
    (by rw [← mul_assoc, ← pow_add]; exact mul_dvd_mul_right (pow_dvd_pow _ hc) _)
  · obtain ⟨r, hr⟩ := exists_inv_mul_action_pow_pow_mem an_holds₂ ⟨⟨N, sN.1⟩, this⟩ w.1
    refine ⟨r, fun b => (hS _).2 ⟨1, ?_⟩⟩
    simpa using sN.2 b.1 _ (hr (X.κ b.1⁻¹ q))
  have b : ∀ i, ‖f i (X.κ (v t) (q ^ l)) - f i (X.κ (v t') (q ^ l))‖ ≤ ‖M‖ * (p : ℝ)⁻¹ ^ (e + n) := fun i => by
    have x := hy (v t') i
    rw [← ho_conj_eq_of_mem (h i) (QuotientGroup.eq.1 b) (_ * _ * _), ← a, norm_sub_rev] at x
    refine le_of_eq_of_le (congrArg _ ?_) (ultrametric_norm_add_le_of_le₉ (hy (v t) i) x)
    simp [mul_assoc]
  have d := (hK _ hq fun a => (t a : ℂ_[p]) - t' a).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_le_norm_add_norm_sub _ _).trans (add_le_add (norm_mul_le_of_le_of_mul_le le_rfl (b i) le_rfl) (hv t t' _ i))) K0.le)
  rw [mul_add, mul_left_comm K _ (2 * K)⁻¹, show K * (2 * K)⁻¹ = 2⁻¹ by field_simp, pow_add] at d
  rw [← inv_pow]
  have := mul_le_mul_of_nonneg_right he.le (pow_pos p0 n).le
  linarith
theorem Ly_mono_right {N : Subgroup X.Q} {a b} (h : IsDifferenceNilpotentLayer N a) (l : a ≤ b) : IsDifferenceNilpotentLayer N b := fun f i => by
  induction l with
  | refl => exact h f i
  | step _ ih =>
    rintro (_ | ⟨x, t⟩) u
    · simp at u
    · funext y; simp [SurfaceGroupOuterActions.IteratedDifference₂, ih t (by simpa using u)]
theorem characteristicLayerOrbitBound_of (ly : AbelianTowerOverLayer) (go : PowerOrbitsOfUnboundedRank) : CharacteristicLayerOrbitBound := fun p _ X G g1 g2 g3 gl O j => by
  choose V k cr mv u f h d using fun x : ((O : Set X.Q)ᶜ : Set X.Q) => go p X G g1 g2 g3 gl x.1 (fun e => x.2 (e ▸ O.one_mem')) j
  obtain ⟨t, ht⟩ := O.isOpen.isClosed_compl.isCompact.elim_finite_subcover
    (fun x : ((O : Set X.Q)ᶜ : Set X.Q) => (· ^ p ^ k x) ⁻¹' (V x ∩ {q | ‖(of fun a i => ActionLogarithm (u x a).1 (f x i) (x.1 ^ p ^ k x)).det‖ / 2 < ‖(of fun a i => ActionLogarithm (u x a).1 (f x i) q).det‖}))
    (fun x => ((cr x).1.inter (isOpen_lt continuous_const (continuous_log_matrix (St_of_Cr (cr x)) _ _ (h x)).matrix_det.norm)).preimage (continuous_pow _))
    fun x m => Set.mem_iUnion.2 ⟨⟨x, m⟩, mv _, half_lt_self (norm_pos_iff.2 (d ⟨x, m⟩))⟩
  obtain ⟨W, w1, w2, -⟩ := exists_irreducible_layer_le gl (O.toSubgroup ⊓ ⨅ x : t, V x) (by rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact O.isOpen.inter (isOpen_iInter_of_finite fun x => (cr x).1))
  obtain ⟨c₀, hc⟩ := ly p X W w2
  obtain ⟨c, c1, c2⟩ := ((eventually_ge_atTop c₀).and ((eventually_all_finset t).2 fun x _ => pow_dvd_index_of_log_det_bound (St_of_Cr (cr x)) (u x) (f x) (h x) (half_pos (norm_pos_iff.2 (d x))))).exists
  refine ⟨c, fun m _ => ?_⟩
  obtain ⟨N, n1, n2, n3, -⟩ := hc m
  have NW : N ≤ W := fun y a => ((n1 y).1 a).1
  refine ⟨N, NW.trans (w1.trans inf_le_left), n2, Ly_mono_right n3 (Nat.mul_le_mul_right _ c1), fun q hq => ?_⟩
  obtain ⟨x, m1, m2, m3⟩ := Set.mem_iUnion₂.1 (ht hq)
  have WV : W ≤ V x := w1.trans (inf_le_right.trans (iInf_le (fun x : t => V x) ⟨x, m1⟩))
  refine c2 x m1 m N (NW.trans WV) (St_of_Cr n2) (fun n a g b => ?_) q _ m2 (le_of_lt m3)
  rw [← Set.indicator_of_mem (s := W) (NW a) g]
  exact ((n1 n).1 a).2 _ ⟨IsClopen.continuous_indicator ⟨W.isClosed_of_isOpen w2.1, w2.1⟩ b.1, fun y e => Set.indicator_of_notMem e g, fun y e z e' => by
    simp [e, e', mul_mem e e', b.2.2 y (WV e) z (WV e')]⟩
end ProPGrothendieck.IR
