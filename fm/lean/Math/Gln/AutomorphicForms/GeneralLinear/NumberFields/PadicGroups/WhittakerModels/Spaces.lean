import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.ZetaIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n m : ℕ} {t : kv v} {w w' : GLv v n → ℂ} {Φ : (Fin m → kv v) → ℂ}
set_option linter.unusedSectionVars false

theorem FewRoots.norm_le {d β} (h : FewRoots v d β) : ∀ z ∈ β, ‖z‖ ≤ 1 := fun z hz => by
  obtain ⟨r, -, e⟩ := h.2 z hz
  exact e ▸ Real.rpow_le_one_of_one_le_of_nonpos one_lt_q.le (by have := r.cast_nonneg (α := ℝ); linarith)
theorem FewRoots.small {d β} (h : FewRoots v d β) : SmallRoots v β := fun z hz => ⟨by
  obtain ⟨r, -, e⟩ := h.2 z hz
  exact norm_pos_iff.1 (e ▸ Real.rpow_pos_of_pos (one_pos.trans one_lt_q) _), (pow_le_one₀ (norm_nonneg _) (h.norm_le z hz)).trans_lt one_lt_q⟩
theorem exists_level (ht : t ≠ 0) {t' : kv v} (ht' : t' ≠ 0) : ∃ e : Level v, ‖e.1‖ ≤ ‖t‖ ∧ ‖e.1‖ ≤ ‖t'‖ := let ⟨s, a, b, c⟩ := exists_small ht ht'; ⟨⟨s, a, b⟩, c⟩
theorem left_star (h : Left L.ψ w) : Left L.ψ⁻¹ (star w) := fun u g hu => by
  rw [Pi.star_apply, h u g hu, star_mul', AddChar.inv_apply', inv_eq_conj (L.self.norm _)]; rfl
theorem left_star' (h : Left L.ψ⁻¹ w) : Left L.ψ (star w) := by simpa [Place.inv] using left_star (L := L.inv) h
theorem hasLevel_star (h : IsCongruenceRightInvariant v t w) : IsCongruenceRightInvariant v t (star w) := fun k a b g => congrArg star (h k a b g)
theorem whittaker_star (h : IsWhittaker L.ψ w) : IsWhittaker L.ψ⁻¹ (star w) := ⟨left_star h.1, h.2.imp fun _ a => ⟨a.1, hasLevel_star a.2⟩⟩
theorem tempered_star (h : L.Tempered w) : L.Tempered (star w) := by simpa only [Place.Tempered, Pi.star_apply, norm_star] using h
theorem norm_uni (h : Left L.ψ w) {u} (hu : Uni u) (g) : ‖w (u * g)‖ = ‖w g‖ := by rw [h u g hu, norm_mul, L.self.norm, one_mul]
theorem sharp_star (le : m ≤ n) (w : GLv v n → ℂ) : sharp m (star w) = star (sharp m w) := funext fun g => by simp only [Pi.star_apply, sharp_eq le]
theorem flip_flip (w : GLv v n → ℂ) : star (sharp n (star (sharp n w))) = w := by rw [sharp_star le_rfl, star_star, sharp_sharp le_rfl]
theorem hasLevel_star_sharp (h : IsCongruenceRightInvariant v t w) : IsCongruenceRightInvariant v t (star (sharp n w)) := hasLevel_star (smoothOfLevel_sharp le_rfl h)
theorem sharp_eq_move (le : m ≤ n) (w : GLv v n → ℂ) (g) : sharp m w g = sharp n w (g * weylUnit _ le) := by
  rw [sharp_eq le, sharp_eq le_rfl, weylUnit_self, mul_one, transposeInv_mul, transposeInv_weylUnit, mul_assoc]
theorem sharp_of_le (le : m ≤ n) (hn : n ≤ m + 1) (w : GLv v n → ℂ) : sharp m w = sharp n w := funext fun g => by
  rw [sharp_eq_move le, show weylUnit (kv v) le = 1 from Units.ext (Matrix.ext fun i k => ?_), mul_one]
  have := i.2; have := k.2
  simp only [weylUnit, partialLongWeylElement, of_apply, Units.val_one, one_apply, Fin.ext_iff]; congr 1; apply propext; omega
theorem test_ball {r : ℝ} (hr : 0 < r) : IsLocallyConstant (fun x : Fin m → kv v => if ‖x‖ ≤ r then (1 : ℂ) else 0) ∧ HasCompactSupport fun x : Fin m → kv v => if ‖x‖ ≤ r then (1 : ℂ) else 0 := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx => ite_eq_right (by simpa using hx)⟩
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  have h1 := IsUltrametricDist.norm_add_le_max (y - x) x
  have h2 := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h1 h2
  rw [mem_closedBall_iff_norm] at hy
  exact if_congr ⟨fun a => h2.trans (max_le (norm_sub_rev x y ▸ hy) a), fun a => h1.trans (max_le hy a)⟩ rfl rfl
theorem test_star (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) : IsLocallyConstant (star Φ) ∧ HasCompactSupport (star Φ) := ⟨h.comp star, h'.comp_left (star_zero _)⟩
theorem star_act (ν : GLv v n →₀ ℂ) (w : GLv v n → ℂ) : star (act ν w) = act (ν.mapRange star (star_zero _)) (star w) := funext fun g => by
  rw [act, Finsupp.sum_mapRange_index (by simp)]; simp [act, Finsupp.sum]
theorem diagPow_shift (ϖ : (kv v)ˣ) (j : ℤ) (l : Fin n → ℤ) : diagPow ϖ (fun i => j + l i) = blockScalarDiagonal n (ϖ ^ j) * diagPow ϖ l := by
  rw [scalarUnit_eq_diagonal_const, diagPow, diagPow, diag_mul_diag₂]; congr; funext i; exact _root_.zpow_add _ _ _
theorem shift_nonneg (l : Fin n → ℤ) (i) : 0 ≤ ∑ j, |l j| + l i := by
  have := Finset.single_le_sum (f := fun j => |l j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have := neg_abs_le (l i)
  omega
theorem norm_lastRow_diagPow_mul_le_one {l : Fin n → ℤ} (hl : ∀ i, 0 ≤ l i) {κ} (hκ : κ ∈ KO v n) : ‖lastRow₄ (diagPow L.ϖ l * κ)‖ ≤ 1 := by
  rcases n with _ | n
  · rw [Subsingleton.elim (lastRow₄ _) 0, norm_zero]; exact zero_le_one
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  simp only [lastRow_succ, diagPow, dg, Units.val_mul, diagonal_mul, norm_mul, Cell.norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (zpow_le_one_of_nonpos₀ one_lt_q.le (neg_nonpos.2 (hl _)))).trans ((mem_integralGL_iff_norm_det_eq_one.1 hκ).1 _ _)
theorem norm_le_of_ne_zero (h : Left L.ψ w) (t0 : t ≠ 0) (t1 : ‖t‖ < 1) (h' : IsCongruenceRightInvariant v t w) {a : Fin n → (kv v)ˣ} {o} (ho : o ∈ KO v n) (h0 : w (dg a * o) ≠ 0) {i p : Fin n} (hi : i.val + 1 = p.val) :
    ‖(a i).val‖ ≤ ‖L.δ.val‖ / ‖t‖ * ‖(a p).val‖ := by
  have := Series.root L (W := fun g => w (g * o)) (fun u g hu => by simp only [mul_assoc, h u _ hu]) t1 (smoothOfLevel_iff.2 fun k hk g => by
    rw [← smoothOfLevel_iff.1 h' _ (Kl_conj (inv_mem ho) hk) (g * o)]; congr 1; group) (g := dg a) (k := i) (a := a p) hi
    (fun r hr => diagonal_apply_ne _ (by rintro rfl; rw [Fin.le_def] at hr; omega)) (fun j => by simp [dg, diagonal_apply, eq_comm]) h0
  rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 t0)]
  simpa [dg] using this

theorem left_self (d : Datum v n n) (g) : d.left le_rfl g = d.W g * d.W' g * d.Φ (lastRow₄ g) := by simp [Datum.left, up_self]
theorem left_of_lt (lt : m < n) (d : Datum v n m) (g) : d.left lt.le g = d.W (up lt.le g) * d.W' g := by simp [Datum.left, lt.ne]
theorem left_norm_sq (w : GLv v n → ℂ) (φ : (Fin n → kv v) → ℝ) : Datum.left ⟨w, star w, fun x => φ x⟩ le_rfl = fun g => ((‖w g‖ ^ 2 * φ (lastRow₄ g) : ℝ) : ℂ) := funext fun g => by simp [left_self, mul_conj']
theorem left_ball (w : GLv v n → ℂ) (r : ℝ) : Datum.left ⟨w, star w, fun x => if ‖x‖ ≤ r then 1 else 0⟩ le_rfl = fun g => ((if ‖lastRow₄ g‖ ≤ r then ‖w g‖ ^ 2 else 0 : ℝ) : ℂ) := funext fun g => by
  rw [left_self]; dsimp only; split_ifs <;> simp [mul_conj']
theorem left_star_eq (le : m ≤ n) (d : Datum v n m) : star (d.left le) = Datum.left ⟨star d.W, star d.W', star d.Φ⟩ le := funext fun g => by
  simp only [Datum.left, Pi.star_apply, star_mul']; split_ifs <;> simp
def moved (le : m ≤ n) (d : Datum v n m) (y : GLv v m) : Datum v n m := ⟨fun g => d.W (g * up le y), fun g => d.W' (g * y), fun x => d.Φ (x ᵥ* y.val)⟩
theorem left_moved (le : m ≤ n) (d : Datum v n m) (y : GLv v m) : (moved le d y).left le = fun g => d.left le (g * y) := funext fun g => by simp only [Datum.left, moved, map_mul, lastRow_mul₂]
theorem zeta_centre (d : Datum v n n) {ω ω'} (h : Central ω d.W) (h' : Central ω' (star d.W')) {z : (kv v)ˣ} {j : ℤ} (hz : ‖z.val‖ = q v ^ (-j)) (s : ℂ) :
    ω z * conj (ω' z) * qs v s ^ (n * j) * zeta L.μ L.ϖ n (Datum.left ⟨d.W, d.W', fun x => d.Φ (z.val • x)⟩ le_rfl) s = zeta L.μ L.ϖ n (d.left le_rfl) s := by
  rw [← Zeta.centre (d.left le_rfl) hz, sub_self, zero_div, sub_zero, mul_comm (_ * conj _), mul_assoc, ← Zeta.smul]
  congr 2; funext g
  have e : lastRow₄ (blockScalarDiagonal n z * g) = z.val • lastRow₄ g := by rw [scalarUnit_commute, lastRow_mul₂]; ext i; simp [blockScalarDiagonal, vecMul_diagonal, mul_comm]
  have := congrArg conj (h' z g)
  simp only [Pi.star_apply, star_def, conj_conj, map_mul] at this
  simp only [left_self, h z g, this, e]; ring
variable (L) in
def flipped (d : Datum v n m) : Datum v n m := ⟨star (sharp n d.W), star (sharp m d.W'), star (hat L.μ L.ψ d.Φ)⟩
theorem right_eq_star (le : m ≤ n) (hn : n ≤ m + 1) (d : Datum v n m) : d.right L.μ L.ψ = star ((flipped L d).left le) := funext fun g => by
  rw [left_star_eq, Datum.right, rowIntegral_of_le _ le hn, sharp_of_le le hn]; simp only [Datum.left, flipped, star_star]
variable (L) in
theorem right_eq_star_act (le : m ≤ n) (ht : t ≠ 0) : ∃ ν : GLv v n →₀ ℂ, ∀ d : Datum v n m, Left L.ψ d.W → IsCongruenceRightInvariant v t d.W →
    d.right L.μ L.ψ = star (Datum.left ⟨act ν (flipped L d).W, (flipped L d).W', (flipped L d).Φ⟩ le) := by
  obtain ⟨ν, hν⟩ := Series.rowIntegral_act L.inv le ht
  refine ⟨(ν.mapRange star (star_zero _)).mapDomain (· * weylUnit _ le), fun d h h' => funext fun g => ?_⟩
  rw [left_star_eq, Datum.right, show rowIntegral L.μ _ g = _ from hν _ (h.sharp le) (smoothOfLevel_sharp le h') g]
  simp only [Datum.left, flipped, star_star, Pi.star_apply, act_mapDomain]
  rw [Finsupp.sum_mapRange_index (by simp)]
  simp only [act, Finsupp.sum, star_sum, star_mul', star_star, sharp_eq_move le, mul_assoc]
variable (L) in
theorem left_level (le : m ≤ n) (hm : 0 < m) (ht : t ≠ 0) (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) : ∃ t' ≠ (0 : kv v), ∃ C : ℕ, ∀ W W', Left L.ψ W → IsCongruenceRightInvariant v t W → IsCongruenceRightInvariant v t W' →
    IsCongruenceRightInvariant v t' (Datum.left ⟨W, W', Φ⟩ le) ∧ Zeta.Below L C (Datum.left ⟨W, W', Φ⟩ le) := by
  obtain ⟨r, hr, h5⟩ := levelInvariant_row h h'
  obtain ⟨s, s0, s1, s2, s3⟩ := exists_small ht hr
  obtain ⟨R, hR⟩ := h'.isCompact.isBounded.exists_norm_le
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (max 1 (max (‖L.δ.val‖ / ‖s‖) (m * R)) ^ n) (one_lt_q (v := v))
  refine ⟨s, s0, D, fun W W' h1 h2 h4 => ⟨smoothOfLevel_iff.2 fun κ hκ g => ?_, fun l o ho h0 i => ?_⟩⟩
  · simp only [Datum.left, map_mul, smoothOfLevel_iff.1 h2 _ (Kl_up le (Kl_mono s2 hκ)), smoothOfLevel_iff.1 h4 _ (Kl_mono s2 hκ), lastRow_mul₂, h5 _ (Kl_mono s3 hκ)]
  have h3 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  rw [map_mul, diagPow, embed_diagonal_eq_diagonal_dite] at h3
  have := (Series.chain (le_max_left 1 (max (‖L.δ.val‖ / ‖s‖) (m * R))) (fun i p hi => (norm_le_of_ne_zero h1 s0 s1 (smoothOfLevel_mono h2 s2) (up_mem_KO le ho) h3 hi).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))) (fun i hi => ?_) (i.castLE le)).trans_lt hD
  · simp only [Fin.val_castLE, Fin.is_lt, dite_true, Cell.norm_pow, ← zpow_natCast] at this
    have := (zpow_lt_zpow_iff_right₀ one_lt_q).1 this
    simp at this; omega
  split_ifs with h
  · have h2 := right_ne_zero_of_mul h0
    rw [ite_eq_left (by omega)] at h2
    rw [show (⟨i, h⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by simp; omega), Proofs₂.TestFunctionGauge.s_last hm 1 o (fun i => L.ϖ ^ l i) uni_one, one_mul]
    refine ((norm_sum_le _ _).trans ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine (Finset.sum_le_card_nsmul _ _ R fun j _ => ?_).trans_eq (by simp)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGL_iff_norm_det_eq_one.1 (inv_mem ho)).1 _ _)).trans ((norm_le_pi_norm _ j).trans (hR _ (subset_tsupport _ h2)))
  · simp
variable (L) in
theorem shells_left (le : m ≤ n) (hm : 0 < m) (ht : t ≠ 0) (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) : ∃ (C : ℕ) (ν : ℤ → GLv v n × GLv v m →₀ ℂ),
    (∀ k < -(C : ℤ), ν k = 0) ∧ ∀ W W', Left L.ψ W → IsCongruenceRightInvariant v t W → IsCongruenceRightInvariant v t W' → ∀ k, Zeta.coeff L n (Datum.left ⟨W, W', Φ⟩ le) k = (ν k).sum fun g c => c * (W g.1 * W' g.2) := by
  obtain ⟨s, s0, C, H⟩ := left_level L le hm ht h h'
  obtain ⟨ν, h0, hν⟩ := Zeta.coeff_act L n m s0 C
  refine ⟨m * C, fun k => (ν k).sum fun y c => Finsupp.single (up le y, y) (c * if m = n then Φ (lastRow₄ y) else 1), fun k hk => by simp only [h0 k hk, Finsupp.sum_zero_index], fun W W' a b c k => ?_⟩
  rw [hν _ (H W W' a b c).1 (H W W' a b c).2, Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun y _ => by rw [Finsupp.sum_single_index (by simp), Datum.left]; ring
variable (L) in
theorem shells (le : m ≤ n) (hm : 0 < m) (ht : t ≠ 0) (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) : ∃ (C : ℕ) (ν ν' : ℤ → GLv v n × GLv v m →₀ ℂ),
    (∀ k < -(C : ℤ), ν k = 0 ∧ ν' k = 0) ∧ ∀ W W', Left L.ψ W → IsCongruenceRightInvariant v t W → IsCongruenceRightInvariant v t W' → ∀ k,
      Zeta.coeff L n (Datum.left ⟨W, W', Φ⟩ le) k = ((ν k).sum fun g c => c * (W g.1 * W' g.2)) ∧
      Zeta.coeff L n (Datum.right L.μ L.ψ ⟨W, W', Φ⟩) k = (ν' k).sum fun g c => c * (W g.1 * W' g.2) := by
  obtain ⟨C, ν, h0, H⟩ := shells_left L le hm ht h h'
  obtain ⟨α, hα⟩ := Series.rowIntegral_act L.inv le ht
  obtain ⟨t₁, h₁, H₁⟩ := exists_smoothOfLevel_act α ht
  obtain ⟨s, s0, -, s1, s2⟩ := exists_small ht h₁
  obtain ⟨C', ν', h0', H'⟩ := shells_left L.inv le hm s0 (test_hat L h h').1 (test_hat L h h').2.1
  refine ⟨C + C', ν, fun k => (ν' k).sum fun g c => c • α.mapDomain fun y => (weylUnit _ n.zero_le * RankinSelbergDefinitions.transposeInverse₃ (g.1 * y) * weylUnit _ le, weylUnit _ m.zero_le * RankinSelbergDefinitions.transposeInverse₃ g.2 * weylUnit _ le_rfl),
    fun k hk => ⟨h0 k (by omega), by simp only [h0' k (by omega), Finsupp.sum_zero_index]⟩, fun W W' a b c k => ⟨H W W' a b c k, ?_⟩⟩
  have e : Datum.right L.μ L.ψ ⟨W, W', Φ⟩ = Datum.left ⟨act α (sharp m W), sharp m W', hat L.μ L.ψ Φ⟩ le := funext fun h => by
    rw [Datum.right, show rowIntegral L.μ _ h = _ from hα _ (a.sharp le) (smoothOfLevel_sharp le b) h]; rfl
  rw [e, Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  refine (H' _ _ ((a.sharp le).act α) (smoothOfLevel_mono (H₁ _ (smoothOfLevel_sharp le b)) s2) (smoothOfLevel_mono (smoothOfLevel_sharp le_rfl c) s1) k).trans (Finsupp.sum_congr fun g _ => ?_)
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul, mul_add]), act, Finsupp.sum_mul, Finsupp.mul_sum]
  simp only [sharp_eq le, sharp_eq le_rfl, mul_assoc]

namespace Space
variable {A : Space L n} {B : Space L m} {d : Datum v n m}
theorem left (h : w ∈ A.W) : Left L.ψ w := (A.whittaker w h).1.1
theorem level (h : w ∈ A.W) : ∃ e : Level v, IsCongruenceRightInvariant v e.1 w := let ⟨_, t0, ht⟩ := (A.whittaker w h).1.2; (exists_level t0 t0).imp fun _ e => smoothOfLevel_mono ht e.1
theorem exists_one (A : Space L n) : ∃ w ∈ A.W, w 1 = 1 := by
  obtain ⟨w, h, h0⟩ := A.W.ne_bot_iff.1 A.ne
  obtain ⟨_, ⟨ν, rfl⟩, e⟩ := Pairs.exists_one h0
  exact ⟨_, A.move w h ν, e⟩
theorem right_mem (h : w ∈ A.W) (y : GLv v n) : (fun g => w (g * y)) ∈ A.W := by
  convert A.move w h (Finsupp.single y 1) using 2; rw [act_single, one_mul]
theorem norm_centre (h : w ∈ A.W) (z g) : ‖w (blockScalarDiagonal n z * g)‖ = ‖w g‖ := by
  obtain ⟨ω, a, b⟩ := A.centre
  rw [b w h z g, norm_mul, a, one_mul]
theorem mk_mem {w' : GLv v m → ℂ} (h : w ∈ A.W) (h' : w' ∈ B.W) (k : IsLocallyConstant Φ) (k' : HasCompactSupport Φ) : (⟨w, star w', Φ⟩ : Datum v n m) ∈ A.pairData B := ⟨h, by simpa using h', k, k'⟩
theorem moved_mem (le : m ≤ n) (h : d ∈ A.pairData B) (y) : moved le d y ∈ A.pairData B := ⟨right_mem h.1 _, right_mem h.2.1 y, Injective.Test.move h.2.2 y⟩
theorem flipped_mem (h : d ∈ A.pairData B) : flipped L d ∈ A.pairData B := ⟨A.flip _ h.1, by simpa [flipped, sharp_star le_rfl] using B.flip _ h.2.1, test_star (test_hat L h.2.2.1 h.2.2.2).1 (test_hat L h.2.2.1 h.2.2.2).2.1⟩
theorem exists_right (le : m ≤ n) (h : d ∈ A.pairData B) : ∃ d' ∈ A.pairData B, d'.Φ = star (hat L.μ L.ψ d.Φ) ∧ d.right L.μ L.ψ = star (d'.left le) := by
  obtain ⟨e, he⟩ := level h.1
  obtain ⟨ν, H⟩ := right_eq_star_act L le e.2.1
  exact ⟨⟨act ν _, _, _⟩, ⟨A.move _ (flipped_mem h).1 ν, (flipped_mem h).2⟩, rfl, H d (left h.1) he⟩
theorem tempered_data (h : d ∈ A.pairData B) : d ∈ rankinSelbergData {W | IsWhittaker L.ψ W ∧ L.Tempered W} {W | IsWhittaker L.ψ⁻¹ W ∧ L.Tempered W} := ⟨A.whittaker _ h.1, star_star d.W' ▸ (B.whittaker _ h.2.1).imp whittaker_star tempered_star, h.2.2⟩
theorem converges_left (le : m ≤ n) (h : d ∈ A.pairData B) : SmN v (d.left le) ∧ Converges L.μ L.ϖ n (d.left le) := ((s_series K v L n m le B.pos).2 d (tempered_data h) _ (by simp)).imp_right And.left
theorem converges_right (le : m ≤ n) (h : d ∈ A.pairData B) : SmN v (d.right L.μ L.ψ) ∧ Converges L.μ L.ϖ n (d.right L.μ L.ψ) := ((s_series K v L n m le B.pos).2 d (tempered_data h) _ (by simp)).imp_right And.left
theorem monomials (A : Space L n) (B : Space L m) (le : m ≤ n) (k : ℤ) :
    (∃ d ∈ A.pairData B, ∀ s, zeta L.μ L.ϖ n (d.left le) s = qs v s ^ k) ∧ ∃ d ∈ A.pairData B, ∀ s, zeta L.μ L.ϖ n (d.right L.μ L.ψ) s = qs v s ^ k := by
  obtain ⟨w, h, h0⟩ := A.W.ne_bot_iff.1 A.ne
  obtain ⟨w', h', h0'⟩ := B.W.ne_bot_iff.1 B.ne
  have sub : rankinSelbergData (translates w) (translates (star w')) ⊆ A.pairData B := by
    rintro ⟨_, _, Φ⟩ ⟨⟨ν, rfl⟩, ⟨ν', rfl⟩, T⟩
    refine ⟨A.move w h ν, ?_, T⟩
    convert B.move w' h' (ν'.mapRange star (star_zero _)) using 1
    rw [Set.mem_ofPred, star_act, star_star]
  exact (Pairs.monomials K v L n m le w (star w') k B.pos (A.whittaker w h).1 (whittaker_star (B.whittaker _ h').1) h0 (by simpa using h0')).imp
    (fun ⟨d, a, b⟩ => ⟨d, sub a, b⟩) fun ⟨d, a, b⟩ => ⟨d, sub a, b⟩
theorem equation_iff (le : m ≤ n) {β c} {a : ℕ} : A.Equation B le β c a ↔ ‖c‖ = 1 ∧ FewRoots v (n * m) β ∧ ∀ d ∈ A.pairData B, ∀ s : ℂ, 0 < s.re → s.re < 1 →
    eulerFactorPolynomial (β.map conj) (qs v (1 - s)) * zeta L.μ L.ϖ n (d.right L.μ L.ψ) (1 - s) = c * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - s) * (eulerFactorPolynomial β (qs v s) * zeta L.μ L.ϖ n (d.left le) s) := by
  refine and_congr_right fun hc => and_congr_right fun hβ => ⟨fun H d hd s s0 s1 => ?_, fun H => ?_⟩
  · obtain ⟨F, F', h1, h2, e⟩ := H.equation d hd
    rw [← h1.2.2 s s0, ← e, h2.2.2 _ (by simpa using s1)]
  rw [funext (Zeta.eps_eq c a)]
  refine FactorsLeaf.has L le _ hβ.small (mul_ne_zero (norm_ne_zero_iff.1 (hc.trans_ne one_ne_zero)) (zpow_ne_zero _ (Equation.residueCardCpow_ne _))) _
    (fun d hd X hX => ((s_series K v L n m le B.pos).2 d (tempered_data hd) X hX).2) (fun d hd s s0 s1 => ?_) (monomials A B le)
  rw [← Zeta.eps_eq, mul_assoc _ (eulerFactorPolynomial _ _), ← H d hd s s0 s1, Laurent.qs_one_sub, EpsilonFactors₂.Loc.eul'_eq]
theorem Equation.mono {le : m ≤ n} {β c a} (h : A.Equation B le β c a) {A' : Space L n} {B' : Space L m} (hA : A'.W ≤ A.W) (hB : B'.W ≤ B.W) : A'.Equation B' le β c a := (equation_iff le).2 ⟨h.1, h.2.1, fun d hd => ((equation_iff le).1 h).2.2 d ⟨hA hd.1, hB hd.2.1, hd.2.2⟩⟩
def rep (A : Space L n) : Representation ℂ (GLv v n) A.W where
  toFun y := ⟨⟨fun w => ⟨fun g => w.1 (g * y), right_mem w.2 y⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := LinearMap.ext fun w => Subtype.ext (funext fun g => congrArg w.1 (mul_one g))
  map_mul' y y' := LinearMap.ext fun w => Subtype.ext (funext fun g => congrArg w.1 (mul_assoc g y y').symm)
theorem rep_apply (y g : GLv v n) (w : A.W) : (A.rep y w).1 g = w.1 (g * y) := rfl
theorem comb_rep (ν) (w : A.W) : (comb A.rep ν w).1 = act ν w.1 := funext fun g => by simp [comb, act, Finsupp.sum, rep_apply]
theorem fixed_rep (e : Level v) (w : A.W) : Fixed A.rep (e.grp n) w ↔ IsCongruenceRightInvariant v e.1 w.1 := by
  rw [smoothOfLevel_iff]; exact forall₂_congr fun k _ => Subtype.ext_iff.trans funext_iff
end Space
theorem form_self (w : GLv v n → ℂ) : form L w w = size L w ∧ size L w = ‖form L w w‖ := by
  have : form L w w = ‖form L w w‖ := by
    rw [form, left_ball, ← ofReal_one]; exact Zeta.nonneg (fun g => by positivity) 1
  rw [size, this]; simp
theorem size_nonneg (w : GLv v n → ℂ) : 0 ≤ size L w := (form_self w).2 ▸ norm_nonneg _
theorem size_smul (z : ℂ) (w : GLv v n → ℂ) : size L (z • w) = ‖z‖ ^ 2 * size L w := by
  rw [size, size, form, form, ← re_ofReal_mul, ← Zeta.smul]
  congr 2; funext g
  simp only [left_self, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', ofReal_pow, ← mul_conj', star_def]; ring
theorem Space.size_pos {A : Space L n} (h : w ∈ A.W) (h0 : w ≠ 0) : 0 < size L w := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨l, ⟨u, hu, κ, hκ, rfl⟩, -⟩ := iwasawa L g
  have c := Space.converges_left le_rfl (Space.mk_mem h h (test_ball one_pos).1 (test_ball one_pos).2)
  rw [(form_self w).2, form, norm_pos_iff, ← ofReal_one]
  rw [left_ball] at c
  simp only [ofReal_one, left_ball]
  refine Zeta.ne_zero (σ := 1) (fun g => by positivity) c.1 c.2 one_pos (g := diagPow L.ϖ (fun i => ∑ j, |l j| + l i) * κ) ?_
  rw [ite_eq_left (norm_lastRow_diagPow_mul_le_one (shift_nonneg l) hκ), diagPow_shift, mul_assoc, Space.norm_centre h, ← norm_uni (Space.left h) hu]
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hg)
theorem hasLevel_of_tendsto {ι : Type} {U : Filter ι} [U.NeBot] {x : ι → GLv v n → ℂ} (h : ∀ i, IsCongruenceRightInvariant v t (x i)) (hx : Tendsto x U (𝓝 w)) : IsCongruenceRightInvariant v t w := fun k a b g =>
  tendsto_nhds_unique (tendsto_pi_nhds.1 hx _) ((tendsto_pi_nhds.1 hx g).congr fun i => (h i k a b g).symm)

end GeneralLinearForms.LocalBijection
