import Gln.GaussianModel.AllRanks.GeneratingSeries.ChartPullback
import Gln.GaussianModel.AllRanks.GeneratingSeries.RiemannSums
import Gln.GaussianModel.AllRanks.Zeros.LabelContinuity

noncomputable section

namespace Grand.Series

open Limit 𝔸 Matrix Tube Converse Label
open Test (slide)
open Zeta (theta)
open Zero (pullTest level_pullTest mapSlices nearMap near anchor HasSharp Mat adelic value)
open scoped SchwartzMap Classical

variable {n k M M' : ℕ} [HasField n] {P ι : Type} {Ψ : Test (Fin n × Fin k) ℂ}

theorem hasSum_tuples {α : Type} : ∀ {k} {f : Fin k → α → ℂ} {s : Fin k → ℂ}, (∀ i, HasSum (f i) (s i)) → HasSum (fun q : Fin k → α => ∏ i, f i (q i)) (∏ i, s i)
  | 0, _, _, _ => by simp
  | k + 1, f, s, h => by
    have t := hasSum_tuples fun i : Fin k => h i.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff]
    simpa [Function.comp_def, Fin.prod_univ_succ] using (h 0).mul t (summable_mul_of_summable_norm (h 0).summable.norm t.summable.norm :)

theorem spread_le (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (K : ℕ) :
    ∃ A ≥ 0, ∀ (Φ : 𝓢(X, ℂ)) x, (1 + ‖x‖) ^ K * ‖Jet.spread 2 Φ x‖ ≤ A * Schwartz.size (K + 2) Φ := by
  let b := (Jet.bump X).hasCompactSupport.toSchwartzMap (Jet.bump X).contDiff
  have p := Schwartz.size_nonneg 2 b
  refine ⟨2 ^ 2 * Schwartz.size 2 b * 3 ^ (K + 2), by positivity, fun Φ x => (le_div_iff₀' (by positivity)).1 (Jet.norm_le fun j l h => ?_)⟩
  have q := Schwartz.size_nonneg (K + 2) Φ
  rw [funext (Jet.spread_apply (r := 2) Φ x)]
  by_cases m : h ∈ tsupport (Jet.bump X)
  · rw [ContDiffBump.tsupport_eq, mem_closedBall_iff_norm] at m
    have : ‖h x - x‖ ≤ 2 / 3 * ‖x‖ := (h - 1).le_of_opNorm_le m x
    refine (((Schwartz.decays b 2).bound.smul ((Schwartz.Bound.of_le (Schwartz.decays Φ (K + 2)) (Nat.le_add_left 2 K)).comp (B := 1 + ‖x‖)
      (ContinuousLinearMap.apply ℝ X x) (by simp) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h =>
        (h.le_opNorm x).trans (by nlinarith [norm_nonneg h])))).le j l h).trans ?_
    grw [← show (1 + ‖x‖) / 3 ≤ 1 + ‖ContinuousLinearMap.apply ℝ X x h‖ by rw [ContinuousLinearMap.apply_apply]; linarith [norm_le_insert (h x) x]]
    rw [div_pow]
    exact le_of_eq (by field_simp; ring)
  · rw [Function.notMem_support.1 fun c => m (tsupport_smul_subset_left _ _ (support_iteratedFDeriv_subset j c)), norm_zero]; positivity

variable (n k) in
theorem near_le [NeZero n] (K : ℕ) : ∃ A ≥ 0, ∀ (b : Box n) (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) t,
    (1 + ‖t‖) ^ K * ‖near 2 (anchor b) Φ t‖ ≤ A * b.height ^ (K + 2) * Schwartz.size (K + 2) Φ := by
  obtain ⟨A, p, a⟩ := spread_le (Euc (Fin n × Fin k)) K
  obtain ⟨C, q, c⟩ : ∃ C ≥ 0, ∀ (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) x, ‖Zero.nearOne 2 Φ x‖ ≤ C * ‖Jet.spread 2 Φ x‖ :=
    ⟨_, norm_nonneg _, fun _ _ => (Jet.comp _).le_opNorm _⟩
  refine ⟨2 ^ (K + 2) * n ^ 2 * C * A, by positivity, fun b Φ t => ?_⟩
  have := b.one_le
  have := Schwartz.size_nonneg (K + 2) Φ
  by_cases s : HasSharp b
  · obtain ⟨y, m, u, v, e⟩ := s.spec
    obtain ⟨d, -, l⟩ := Zero.sharp_bounds (Box.heightLE m).toShapeLE u v
    have o : 1 ≤ 2 * b.height := by linarith
    have r := Zero.norm_mulRight_le (by positivity) (Zero.abs_le_of_gram o l)
    have i := (Zero.act k y.g⁻¹).le_of_opNorm_le (Zero.norm_act_le (R := 2 * b.height) (by positivity) fun t =>
      (l t).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o two_ne_zero) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))) (Zero.act k y.g t)
    rw [Zero.act_act, nonsing_inv_mul _ d.isUnit, map_one] at i
    rw [e, Zero.coe_near _ d]
    dsimp only
    grw [(Jet.comp _).le_opNorm, Jet.norm_comp_le, max_le (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 NeZero.one_le) o) r, c,
      show 1 + ‖t‖ ≤ 2 * b.height * (1 + ‖Zero.act k y.g t‖) by linarith [show ‖t‖ ≤ _ from i], mul_pow]
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (a Φ (Zero.act k y.g t))
      (by positivity : 0 ≤ 2 ^ (K + 2) * n ^ 2 * C * b.height ^ (K + 2))).trans_eq (by ring))
  · rw [Zero.near_anchor s, _root_.zero_apply, norm_zero, mul_zero]; positivity

def spreadTest (b : Box n) (Ψ : Test (Fin n × Fin k) ℂ) : Test (Fin n × Fin k) (Jet 2 (Mat n)) := mapSlices (nearMap 2 (anchor b)) Ψ

def Θ (b : Box n) (Ψ : Test (Fin n × Fin k) ℂ) : Jet 2 (Mat n) := theta (spreadTest b Ψ).mat 1

theorem theta_turn {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (F : Test (Fin n × Fin k) B) (γ δ) : theta (Test.turn δ F).mat γ = theta F.mat (γ * δ) := by
  simp [theta, Column.rmul_rmul]

theorem hasSum_theta {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (F : Test (Fin n × Fin k) B) :
    HasSum (fun t => F (rat t)) (theta F.mat 1) := by
  rw [theta, ← ((Equiv.curry _ _ _).trans of).tsum_eq]
  simpa only [Units.val_one, Column.rmul_one] using! (Test.summable_rat F).of_norm.hasSum

theorem hasSum_frac {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {F : Test (Fin n × Fin k) B} (m : M ≠ 0) (l : F.level ∣ M) :
    HasSum (fun t => F (rat (frac M t))) (theta F.mat 1) :=
  ((frac_injective m).hasSum_iff fun _ c => not_not.1 (mt (Test.hasLevel_iff.2 ⟨m, l⟩).support (mt ratToFinite_mem_iff_frac.1 c))).2 (hasSum_theta F)

theorem slide_spread (b : Box n) (Ψ : Test (Fin n × Fin k) ℂ) (γ) : slide 1 γ (spreadTest b Ψ) = spreadTest b (slide 1 γ Ψ) := by
  obtain ⟨c, e⟩ : ∃ c : Mat n → ℝ, ∀ (Ψ : Test (Fin n × Fin k) ℂ) X g, (spreadTest b Ψ).mat X g = c g • Ψ.mat (adelic g 1 * X) := by
    by_cases d : (anchor b).det = 0
    · exact ⟨0, by simp [spreadTest, Test.mat, Zero.mapSlices_apply, Zero.near_of_singular _ d]⟩
    · refine ⟨_, fun Ψ X g => (Zero.near_eq _ d _ _).trans (congrArg (_ • Ψ ·) (funext fun p => ?_))⟩
      simp [Zero.adelic_mul_apply, Zero.act_apply, Matrix.one_apply, apply_ite Subtype.val]
  exact ext_mat fun X => Jet.ext fun g => by simp [e, Matrix.mul_assoc]

theorem theta_slide_rationalGL (b : Box n) (Ψ : Test (Fin n × Fin k) ℂ) (δ) : Θ b (slide 1 (ratGL δ) Ψ) = Θ b Ψ := by
  rw [Θ, ← slide_spread, ← Test.turn_rat, theta_turn, one_mul, ← mul_one (RamanujanBound.Cusp.global _), Zeta.theta_global, Θ]

theorem spreadTest_vec {b : Box n} {x} (Ψ : Test (Fin n × Fin k) ℂ) (h : HasSharp b) (m : x ∈ b) (t y) :
    spreadTest b Ψ (𝔸.vec t y) (of.symm x.g) = Ψ (𝔸.vec (Zero.act k x.g t) y) := Zero.near_apply (Ψ.slice y) (h.isNear m) t

theorem spreadTest_rat (b : Box n) (Ψ : Test (Fin n × Fin k) ℂ) (t) : spreadTest b Ψ (rat t) = nearMap 2 (anchor b) (Ψ.slice (ratToFinite t)) (real (rat t)) := by
  rw [spreadTest, Zero.mapSlices_apply, finite_rat]

theorem hasSum_Θ (b : Box n) (Ψ : Test (Fin n × Fin k) ℂ) : HasSum (fun t => spreadTest b Ψ (rat t)) (Θ b Ψ) := by rw [Θ]; exact hasSum_theta (spreadTest b Ψ)

theorem linear_Θ (b : Box n) : IsLinearMap ℂ (Θ (k := k) b) := by
  refine ⟨fun Φ Ψ => (hasSum_Θ b (Φ + Ψ)).unique (((hasSum_Θ b Φ).add (hasSum_Θ b Ψ)).congr_fun fun t => ?_),
    fun c Ψ => (hasSum_Θ b (c • Ψ)).unique (((hasSum_Θ b Ψ).const_smul c).congr_fun fun t => ?_)⟩
  · simp only [spreadTest_rat, Test.slice_add, map_add, _root_.add_apply]
  · simp only [spreadTest_rat, Test.slice_smul, map_smul, _root_.smul_apply]

variable [NeZero n]

variable (n k) in
theorem norm_Θ_le : ∃ K : ℕ, ∃ A ≥ 0, ∀ (b : Box n) {M : ℕ} {Ψ : Test (Fin n × Fin k) ℂ}, M ≠ 0 → Ψ.level ∣ M →
    ‖Θ b Ψ‖ ≤ A * M ^ K * b.height ^ (K + 2) * Ψ.seminorm (K + 2) := by
  obtain ⟨K, S, s⟩ := exists_summable (Fin n × Fin k)
  obtain ⟨A, p, a⟩ := near_le n k K
  refine ⟨K, S * A, mul_nonneg (s.nonneg fun _ => by positivity) p, fun b M Ψ m l => ?_⟩
  have := b.height_pos
  rw [Θ]
  refine ((hasSum_frac (F := spreadTest b Ψ) m ((Zero.level_mapSlices _ Ψ).trans l)).norm_le_of_bounded (s.mul_right (M ^ K * (A * b.height ^ (K + 2) * Ψ.seminorm (K + 2))))
    fun t => (le_inv_mul_iff₀ (by positivity)).2 ?_).trans_eq (by ring)
  rw [spreadTest_rat, Zero.nearMap_apply]
  grw [← Test.seminorm_le_iff.1 (le_refl (Ψ.seminorm (K + 2))) (ratToFinite (frac M t)), ← a b _ (real (rat (frac M t))), ← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ K) (norm_nonneg _)
  rw [mul_add, mul_one, ← norm_smul_of_nonneg M.cast_nonneg, real_frac, ← WithLp.toLp_smul, smul_inv_smul₀ (by simpa)]
  exact add_le_add (Nat.one_le_cast.2 (by omega)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (WithLp.toLp 2 (zr t))))

variable [Setting n P] [NeZero M] [NeZero M'] {N : Window}

def lab (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) : P → ℂ := value U (Θ U.box (pullTest U.datum Ψ))

def sharpBallLabel (U : Chart n N) (W : AtomicBall n N → ℝ) (p : P) : ℂ := if HasSharp U.box then W (U.ball (chain p)) else 0

abbrev slopeOf (U : Chart n N) (φ : Test (Fin n) ℝ) : P → ℂ := sharpBallLabel U (·.mass φ)

theorem sharp_mem {b : Box n} (h : HasSharp b) {x : Coord n} (l : x ∈ b) : .mk x.g 0 0 ∈ b := by
  obtain ⟨y, m, u, v⟩ := h
  refine ⟨⟨by simpa using PosSemidef.zero, by simpa using PosSemidef.zero⟩, Coord.norm_le ((norm_nonneg _).trans m.2) (fun i j => ?_) (fun i j => ?_) fun i j => ?_⟩
  · simpa using (Coord.abs_g_le _ i j).trans l.2
  · simpa [u] using (Coord.abs_q_le _ i j).trans m.2
  · simpa [v] using (Coord.abs_q'_le _ i j).trans m.2

theorem point_mem {U : Chart n N} (h : HasSharp U.box) (c) : U.point c ∈ U.box := (U.exists_g c).elim fun _ e => by rw [Chart.point, e.2]; exact sharp_mem h e.1

theorem hasSharp_of {U : Chart n N} {c} (h : U.IsSharp c) : HasSharp U.box := ⟨_, h.point_mem, by simp [Chart.point]⟩

theorem sharpBallLabel_eq {U : Chart n N} {p : P} (h : U.IsSharp (chain p)) (W) : sharpBallLabel U W p = W (U.ball (chain p)) := ite_eq_left (hasSharp_of h)

theorem hasSum_mass {U : Chart n (.sym M)} {g} (h : .mk g 0 0 ∈ U.box) (φ : Test (Fin n) ℝ) : HasSum (fun m : Fin n → ℤ => ∑ a : U.datum.tors,
    φ ((Window.sym M).point (WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr m), U.datum.cell *ᵥ (fun i => m i) + a.1))) ((U.datum.ball (.mk g 0 0)).mass φ) := by
  have pr := Box.proper h
  have d := (Zero.sharp_bounds (Box.heightLE h).toShapeLE (by simp) (by simp)).1
  rw [Coord.g_mk] at d
  obtain ⟨K, s⟩ := exists_summable (Fin n)
  obtain ⟨C, p, l⟩ := ((M : ℝ) • g⁻¹.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap).toContinuousLinearMap.bound
  let f (t : (Fin n → ℤ) × U.datum.tors) := φ ((Window.sym M).point (WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr t.1), U.datum.cell *ᵥ (fun i => t.1 i) + t.2.1))
  have b (t) : (1 + ‖WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr t.1)‖) ^ K * ‖f t‖ ≤ φ.seminorm K := by
    simpa only [real_vec] using! φ.le_seminorm K (𝔸.vec (WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr t.1)) ((Window.sym M).lift (U.datum.cell *ᵥ (fun i => t.1 i) + t.2.1)))
  have t : Summable f := (s.mul_of_nonneg (Summable.of_finite (f := fun _ : U.datum.tors => (1 + C) ^ K * φ.seminorm K)) (fun _ => by positivity)
    fun _ => mul_nonneg (by positivity) (φ.seminorm_nonneg K)).of_norm_bounded fun t => (le_inv_mul_iff₀ (by positivity)).2 <| by
      grw [← b t]
      have : ‖zr t.1‖ ≤ _ := le_of_eq_of_le (congrArg _ (by simp [d, NeZero.ne M])) (l (WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr t.1)))
      rw [← mul_assoc, ← mul_pow]
      gcongr
      nlinarith [norm_nonneg (WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr t.1))]
  refine HasSum.prod_fiberwise (f := f) (t.hasSum_iff.2 (((AtomicBall.mass_ball (U.datum.frame (.mk g 0 0)) φ).trans (tsum_congr fun t => ?_)).symm)) fun _ => hasSum_fintype _
  have e : (U.datum.frame (.mk g 0 0)).coord t = (M : ℝ)⁻¹ • zr t.1 := funext fun _ => div_eq_inv_mul _ _
  simp only [BallForms.m, BallForms.quad, BallForms.pos_apply, Datum.frame_forms, pr.forms_g, pr.forms_q, pr.forms_q', e]
  simp [f]

theorem Θ_prodTest {U : Chart n (.sym M)} {g} (h : .mk g 0 0 ∈ U.box) (φ : Fin k → Test (Fin n) ℝ) :
    Θ U.box (pullTest U.datum (prodTest φ)) (of.symm g) = ∏ i, ((U.datum.ball (.mk g 0 0)).mass (φ i) : ℂ) := by
  refine (((Equiv.curry _ _ _).trans (Equiv.piComm _)).hasSum_iff.2 (hasSum_tuples fun i => Complex.hasSum_ofReal.2 (hasSum_mass h (φ i)))).unique
    (((Jet.eval (of.symm g)).hasSum (hasSum_frac (NeZero.ne M) ((Zero.level_mapSlices _ _).trans (level_pullTest _ _)))).congr_fun fun m => ?_) |>.symm
  have a := spreadTest_vec (pullTest U.datum (prodTest φ)) ⟨_, h, by simp⟩ h (real (rat (frac M m))) (ratToFinite (frac M m))
  rw [Coord.g_mk] at a
  refine Eq.trans ?_ (a.trans ((congrArg _ (funext fun i => ?_)).trans
    (pullTest_mat_pnt_eq_sum U.datum _ (of fun i c => (g *ᵥ (M : ℝ)⁻¹ • zr fun j => m (j, c)) i) (of fun i c => m (i, c))))).symm
  · simp only [Function.comp, Complex.ofReal_sum, Fintype.prod_sum, atCell, Test.slice_apply, prodTest_apply, Matrix.map, of_apply, map_intCast]; rfl
  · rw [real_frac]; simp [pnt, Zero.act_apply, mulVec, dotProduct, frac, Algebra.smul_def]

theorem Θ_blurred {b : Box n} (h : ¬HasSharp b) (Ψ : Test (Fin n × Fin k) ℂ) : Θ b Ψ = 0 :=
  (hasSum_Θ b Ψ).unique (hasSum_zero.congr_fun fun t => by rw [spreadTest_rat, Zero.nearMap_apply, Zero.near_anchor h, _root_.zero_apply])

theorem label_prodTest [NeZero k] (U : Chart n (.sym M)) (φ : Fin k → Test (Fin n) ℝ) : lab (P := P) U (prodTest φ) = ∏ i, slopeOf U (φ i) := funext fun p => by
  by_cases s : HasSharp U.box
  · simpa only [Finset.prod_apply, sharpBallLabel, s, ite_true] using! Θ_prodTest (point_mem s (chain p)) φ
  · simp [lab, Θ_blurred s, sharpBallLabel, s, NeZero.ne k, value]

theorem label_single (U : Chart n (.sym M)) (φ : Test (Fin n) ℝ) : lab (P := P) U (prodTest fun _ : Fin 1 => φ) = slopeOf U φ := by simp [label_prodTest]

theorem isLabel_slope (U : Chart n (.sym M)) (φ) : U.IsLabel (slopeOf (P := P) U φ) := label_single (P := P) U φ ▸ Zero.isLabel_value _ _

theorem seminorm_pull_le (d : Datum n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) (l) : (pullTest d Ψ).seminorm l ≤ ((M ^ 2) ^ n) ^ k * Ψ.seminorm l := by
  refine Test.seminorm_le_iff.2 fun y => ?_
  have := Ψ.seminorm_nonneg l
  rcases Zero.slice_pullTest_cases d Ψ y with e | ⟨t, e⟩ <;> rw [e]
  · rw [Schwartz.size_zero]; positivity
  refine (Schwartz.size_sum_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (Ψ.seminorm l) fun _ _ => Test.seminorm_le_iff.1 le_rfl _).trans ?_)
  rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left d.card_tors_le k) this

theorem lin_Θ {U : Chart n N} {D : P → ℂ} (s : U.Supports D) (M : ℕ) [NeZero M] : Lin M fun Ψ : Test (Fin n × Fin k) ℂ => cls (value U (Θ U.box Ψ) * D) := by
  obtain ⟨K, A, p, a⟩ := norm_Θ_le n k
  obtain ⟨C, c⟩ := (Zero.bounded_value (R := fun _ : {w : Jet 2 (Mat n) // ‖w‖ ≤ 1} => 0) U.isBounded (.of_le_const 1 (·.2)) s.bounded).tame.cls
  have := big_pos 0
  have := U.box.height_pos
  let L := (Zero.labelMap s).toLinearMap ∘ₗ (linear_Θ (k := k) U.box).mk'
  refine ⟨K + 2, big 0 ^ C * (A * M ^ K * U.box.height ^ (K + 2)) ^ (root P : ℝ)⁻¹, by positivity, fun _ _ => L.map_add _ _, fun _ _ _ => L.map_smul _ _,
    fun {Ψ} l => (Zero.norm_le_of_ball (Zero.labelMap s).toLinearMap (fun w l => c ⟨w, l⟩) (Θ U.box Ψ)).trans ?_⟩
  grw [a U.box (NeZero.ne M) l, Real.mul_rpow (by positivity) (Ψ.seminorm_nonneg _), ← mul_assoc]

theorem Lin.pull {f : Test (Fin n × Fin k) ℂ → Class P} (h : Lin M f) (d : Datum n (.sym M)) (M' : ℕ) : Lin M' fun Ψ => f (pullTest d Ψ) :=
  h.comp (linear_pull d) (fun _ => level_pullTest d _) fun l => ⟨_, by positivity, fun Ψ => seminorm_pull_le d Ψ l⟩

theorem lin_cls_label_mul {U : Chart n (.sym M)} {D : P → ℂ} (s : U.Supports D) : Lin M fun Ψ : Test (Fin n × Fin k) ℂ => cls (lab U Ψ * D) := (lin_Θ s M).pull _ _

theorem bounded_slope {R : ι → ℝ} {M : ι → ℕ} [∀ i, NeZero (M i)] {U : ∀ i, Chart n (.sym (M i))} (hM : Bounded R fun i => (M i : ℝ))
    (hU : Bounded R fun i => (U i).box.height) {φ : ι → Test (Fin n) ℝ} (b : ∀ l, Bounded R fun i => (φ i).seminorm l) :
    Bounded R fun i => Θ (U i).box (pullTest (U i).datum (prodTest fun _ : Fin 1 => φ i)) := by
  obtain ⟨K, A, p, a⟩ := norm_Θ_le n 1
  have := b (K + 2)
  refine Bounded.of_le (b := fun i => A * M i ^ K * (U i).box.height ^ (K + 2) * (((M i ^ 2) ^ n) ^ 1 * (2 ^ (K + 2) * (φ i).seminorm (K + 2)))) (by bounded) fun i => ?_
  have := (U i).box.height_pos
  grw [a _ (NeZero.ne (M i)) (level_pullTest _ _), seminorm_pull_le, prodTest, Test.toComplex, Test.seminorm_map_le, Test.seminorm_columns_le]
  simp

variable {U : Chart n (.sym M)} {U' : Chart n (.sym M')}

theorem label_of_mem_integralGL (l : Ψ.level ∣ M) {δ} (h : finiteGL (ratGL δ) ∈ integralGL _) : lab (P := P) U (slide 1 (ratGL δ) Ψ) = lab U Ψ := by
  rw [lab, pull_slide _ l h, theta_slide_rationalGL, lab]

theorem label_slide_of_clean (c : U.datum.Clean) (l : Ψ.level ∣ M) {δ} (l' : (slide 1 (ratGL δ) Ψ).level ∣ M) : lab (P := P) U (slide 1 (ratGL δ) Ψ) = lab U Ψ := by
  obtain ⟨g, e⟩ := exists_isLift c
  rw [lab, lab, e.pull l, e.pull l', ← theta_slide_rationalGL _ (slide (leftGL g) 1 Ψ) δ]; simp [slide_slide]

theorem label_eq_of_isSheet (s : U'.IsSheet U) (l : Ψ.level ∣ M) {p : P} (m : chain p ∈ U'.patch) : lab U' Ψ p = lab U Ψ p := by
  rw [lab, pull_sheet s l, value, s.g_eq m, s.box]; rfl

theorem slope_sheet (s : U'.IsSheet U) {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) {p : P} (m : chain p ∈ U'.patch) : slopeOf U' φ p = slopeOf U φ p := by
  rw [← label_single, ← label_single, label_eq_of_isSheet s (level_prodTest fun _ => l) m]

end Grand.Series
