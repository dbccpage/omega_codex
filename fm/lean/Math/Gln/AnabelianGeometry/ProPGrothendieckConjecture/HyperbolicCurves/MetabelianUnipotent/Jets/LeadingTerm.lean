import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.VanishingOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem det_ne_zero_and_norm_conj_entry_sub_le {K : Type} [NormedField K] [IsUltrametricDist K] {d η : Matrix (Fin 2) (Fin 2) K} {x y : K} {a N : ℝ} (a1 : a < 1) (hd : ∀ i j, ‖(d - 1) i j‖ ≤ a) :
    d.det ≠ 0 ∧ (‖x‖ ≤ N → ‖y‖ ≤ N → !![x, y; 0, 0] * d = d * η → ‖η 0 1 - y‖ ≤ a * N) := by
  have e0 : ‖d 0 0 - 1‖ ≤ a := by simpa using hd 0 0
  have e1 : ‖d 1 1 - 1‖ ≤ a := by simpa using hd 1 1
  have d0 := norm_eq_one_of_norm_sub_one_lt_one₇ (e0.trans_lt a1)
  have d1 := norm_eq_one_of_norm_sub_one_lt_one₇ (e1.trans_lt a1)
  have d2 : ‖d 0 1‖ ≤ a := by simpa using hd 0 1
  have d3 : ‖d 1 0‖ ≤ a := by simpa using hd 1 0
  have d4 := norm_mul_le_of_le_one_of_le₃ (d2.trans a1.le) d3
  have n : ‖d 0 0 * d 1 1 + -(d 0 1 * d 1 0)‖ = 1 := by
    have l : ‖-(d 0 1 * d 1 0)‖ < 1 := by rw [norm_neg]; exact d4.trans_lt a1
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_mul, d0, d1, mul_one]; exact l.ne'), norm_mul, d0, d1, mul_one, max_eq_left l.le]
  refine ⟨by rw [Matrix.det_fin_two, sub_eq_add_neg, ← norm_pos_iff, n]; exact one_pos, fun hx hy h => ?_⟩
  have u := congrFun (congrFun h 0) 1
  have v := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at u v
  have : (η 0 1 - y) * (d 0 0 * d 1 1 + -(d 0 1 * d 1 0)) = d 1 1 * d 0 1 * x + (d 1 1 * (d 1 1 - 1 + -(d 0 0 - 1)) + d 0 1 * d 1 0) * y := by
    linear_combination d 0 1 * v - d 1 1 * u
  have := congrArg norm this
  rw [norm_mul, n, mul_one] at this
  have m : ∀ {f g : K}, ‖f‖ ≤ a → ‖g‖ ≤ N → ‖f * g‖ ≤ a * N := fun f g => by rw [norm_mul]; exact mul_le_mul f g (norm_nonneg _) ((norm_nonneg _).trans f)
  exact this ▸ ultrametric_norm_add_le_of_le₁₃ (m (norm_mul_le_of_le_one_of_le₃ d1.le d2) hx) (m (ultrametric_norm_add_le_of_le₁₃ (norm_mul_le_of_le_one_of_le₃ d1.le (ultrametric_norm_add_le_of_le₁₃ e1 (by rwa [norm_neg]))) d4) hy)
theorem exists_leading_term_on_circle {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {k : AnnulusChart X} (M : CompletedChartRing k) (g : k.g = Polynomial.X) {T : k.Y → ℂ_[p]} (hT : ∀ W, T W = X.ev W.1 (k.τ 0) - 1) (t1 : ∀ W, ‖T W‖ ≤ 1)
    (pt : ∀ γ > (0 : ℝ), ∃ W, T W ≠ 0 ∧ ‖T W‖ ≤ γ) {N : ℝ} (j : ℕ) (a : M.A) (gf : ModelElementCondition k M a) (n : ‖a‖ ≤ N) (h : ∀ W, T W ≠ 0 → ‖M.e W a‖ ≤ N * ‖T W‖ ^ j) :
    ∃ L : ℂ_[p], ‖L‖ ≤ N ∧ ∀ W, ‖M.e W a - L * T W ^ j‖ ≤ N * ‖T W‖ ^ (j + 1) := by
  induction j generalizing a with
  | zero =>
    obtain ⟨w, a', -, n', e⟩ := exists_div_rem_by_parameter_sub_const padicSimpson_w0 p X hp k M g a gf 1 norm_one
    have v : ∀ W, M.e W a = w + T W * M.e W a' := fun W => by rw [e, map_add, map_mul, map_sub, M.ek, M.ek, M.ej _ tau_zero_mem_Rb, hT]
    have b := fun W => (norm_e_le_norm M W a').trans (n'.trans n)
    obtain ⟨W⟩ := nonempty_Y M
    refine ⟨w, ?_, fun W => ?_⟩
    · rw [← add_neg_eq_of_eq_add (v W)]
      exact ultrametric_norm_add_le_of_le₁₃ ((norm_e_le_norm M W a).trans n) (by rw [norm_neg]; exact norm_mul_le_of_le_one_of_le₃ (t1 W) (b W))
    · simpa [v, mul_comm N] using mul_le_mul_of_nonneg_left (b W) (norm_nonneg (T W))
  | succ j ih =>
    obtain ⟨w, a', gf', n', e⟩ := exists_div_rem_by_parameter_sub_const padicSimpson_w0 p X hp k M g a gf 1 norm_one
    have v : ∀ W, M.e W a = w + T W * M.e W a' := fun W => by rw [e, map_add, map_mul, map_sub, M.ek, M.ek, M.ej _ tau_zero_mem_Rb, hT]
    have b := fun W => (norm_e_le_norm M W a').trans (n'.trans n)
    have N0 := (norm_nonneg _).trans n
    obtain rfl : w = 0 := norm_le_zero_iff.1 (le_of_forall_pos_le_add fun γ γ0 => by
      obtain ⟨W, w1, w2⟩ := pt (γ / (N + 1)) (by positivity)
      have : ‖w‖ ≤ N * ‖T W‖ := by
        rw [← add_neg_eq_of_eq_add (v W)]
        refine ultrametric_norm_add_le_of_le₁₃ ((h W w1).trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) (t1 W) j.succ_ne_zero) N0)) ?_
        rw [norm_neg, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (b W) (norm_nonneg _)
      rw [le_div_iff₀ (by positivity)] at w2
      nlinarith [norm_nonneg (T W)])
    obtain ⟨L, l1, l2⟩ := ih a' gf' (n'.trans n) fun W o => by
      have := h W o
      rw [v, zero_add, norm_mul, pow_succ', mul_left_comm] at this
      exact le_of_mul_le_mul_left this (norm_pos_iff.2 o)
    refine ⟨L, l1, fun W => ?_⟩
    rw [v, zero_add, pow_succ', mul_left_comm, ← mul_sub, norm_mul, pow_succ' _ (j + 1), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (l2 W) (norm_nonneg _)
theorem leadingCoefficientEstimate_holds : LeadingCoefficientEstimate := by
  intro p _ X hp t B J V ρ b ψ f s j N sh hJ h hs bd ε ρ1 sm
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have r0 := norm_pos_iff.2 sh.1
  have N0 : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, 0 ≤ N * ‖s W‖ ^ j := fun W m => (norm_nonneg _).trans (bd W m).2
  have up : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ∀ x y : ℝ, x ≤ p ^ 12 * y → x * (N * ‖s W‖ ^ j) ≤ p ^ 12 * N * y * ‖s W‖ ^ j := fun W m x y l =>
    (mul_le_mul_of_nonneg_right l (N0 W m)).trans_eq (by ring)
  generalize hδ : max ε ‖ρ‖ = δ
  have δ1 : ε ≤ δ := hδ ▸ le_max_left _ _
  have δ2 : ‖ρ‖ ≤ δ := hδ ▸ le_max_right _ _
  have δ0 := r0.trans_le δ2
  rcases le_total 1 (δ * p ^ 12) with big | sml
  · refine ⟨0, fun W m => ?_⟩
    rw [zero_mul, sub_zero]
    refine ((bd W m).2.trans_eq (one_mul _).symm).trans (up W m _ _ (big.trans ?_))
    rw [mul_comm]; gcongr; exact le_max_left _ _
  have ck := circle_charts_with_derivation_of_base padicSimpson_w0
  obtain ⟨k, g, e⟩ := (ck p X hp t h.1).2.1 (X.ev V t - ρ) ρ sh.1
  obtain ⟨M⟩ := padicSimpson_w0.mo p X hp k
  obtain ⟨-, -, y, ge, -⟩ := (ck p X hp t h.1).2.2 k _ ρ g e
  have z : ‖X.ev V t - ρ - X.ev V t‖ ≤ ‖ρ‖ := by simp
  have ball : ∀ W : k.Y, X.ev W t ∈ Metric.closedBall (X.ev V t) ‖ρ‖ := fun W => mem_closedBall_iff_norm.2 (by
    have := ultrametric_norm_add_le_of_le₁₃ (le_of_eq (y.le W.2).2.2) z
    rwa [sub_add_sub_cancel] at this)
  have yb : k.Y ⊆ X.PP t Bᶜ := fun W m => ⟨m.1, (y.le m).2.1, (sh.2.2.2.1 _ (ball ⟨W, m⟩)).1⟩
  have ns : ∀ W, ‖s W‖ = ‖X.ev W t - X.ev V t‖ := fun W => by rw [hs, PadicComplex.norm_extends]
  have nr : ‖(ρ : ℂ_[p])‖ = ‖ρ‖ := PadicComplex.norm_extends _ _
  have inY : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖s W‖ < ‖ρ‖ → W ∈ k.Y := fun W m l => y.ge ⟨m.1.1, m.1.2.1, by
    rw [ns] at l
    rw [Set.mem_ofPred_eq, ← sub_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le]⟩
  let T : k.Y → ℂ_[p] := fun W => X.ev W.1 (k.τ 0) - 1
  have sT : ∀ W : k.Y, s W = ρ * T W := fun W => by
    rw [hs, (mem_and_eval_affine_parameter e W.2.1 W.2.2.1).2, coe_Qb_sub, coe_Qb_add, coe_Qb_sub, coe_Qb_mul]; simp only [T]; ring
  have nT : ∀ W : k.Y, ‖s W‖ = ‖ρ‖ * ‖T W‖ := fun W => by rw [sT, norm_mul, nr]
  have t1 : ∀ W, ‖T W‖ ≤ 1 := fun W => by
    have := mem_closedBall_iff_norm.1 (ball W)
    rwa [← ns, nT, mul_le_iff_le_one_right r0] at this
  have pt : ∀ γ > (0 : ℝ), ∃ W : k.Y, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ T W ≠ 0 ∧ ‖T W‖ ≤ γ := fun γ γ0 => by
    obtain ⟨x, x0, x1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min γ0 one_pos)
    have l : ‖X.ev V t + ρ * x - X.ev V t‖ < ‖ρ‖ := by
      rw [add_sub_cancel_left, norm_mul]; exact mul_lt_of_lt_one_right r0 (x1.trans_le (min_le_right _ _))
    obtain ⟨W, m, q⟩ := (sh.2.2.2.1 _ (mem_closedBall_iff_norm.2 l.le)).2.1
    lift W to k.Y using inY W m (by rwa [ns, q])
    have := nT W
    rw [ns, q, add_sub_cancel_left, norm_mul, mul_right_inj' r0.ne'] at this
    exact ⟨_, m, norm_pos_iff.1 (this ▸ x0), this ▸ (x1.trans_le (min_le_left _ _)).le⟩
  have N1 : 0 ≤ N := by
    obtain ⟨W, m, o, -⟩ := pt 1 one_pos
    exact nonneg_of_mul_nonneg_left (N0 W m) (by rw [nT]; positivity)
  obtain ⟨ι, i⟩ := (sg_holds₂ p X hp k M t B J V ρ b).1 ⟨sh, hJ, rankOneTrace_rc0 h, _, ρ, z, le_rfl, e⟩
  obtain ⟨-, εn, εf⟩ := chartRing_idempotent_contracting_fixed i
  have h' := rc_affine_linear_combination h h ρ 0
  obtain ⟨oj, cc⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J _ _ h' hJ).2 k M (Y0_subset_Y.trans yb) ⟨_, ρ, .inl e⟩
  obtain ⟨d, η, b1, b2⟩ := ((sg_holds₂ p X hp k M t B J V ρ b).2 ι i).2.2 2 _ δ δ0.le sml cc fun u a i j => (εn _).trans (by
    have c1 : ‖M.k (ψ u) - 1‖ ≤ δ := by rw [← map_one M.k, ← map_sub, norm_k_eq]; exact (sm u a).1.trans δ1
    have c2 : ‖M.k ρ * M.k (f u)‖ ≤ δ := by rw [← map_mul, norm_k_eq, mul_comm]; exact norm_mul_le_of_le_one_of_le₃ (sm u a).2 (nr ▸ δ2)
    fin_cases i <;> fin_cases j <;> simp [c1, c2, δ0.le])
  have r : (p : ℝ) ^ 6 * δ ≤ (p : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ sml
    rw [mul_right_comm, ← pow_succ, mul_comm]; gcongr; exacts [p1.le, by norm_num]
  have r1 := r.trans_lt (inv_lt_one_of_one_lt₀ p1)
  have key : ∀ W : k.Y, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖(ρ : ℂ_[p]) * (T W + 1) * (ρ * cr X t ψ f W)‖ ≤ ‖ρ‖ ^ 2 * (N * ‖s W‖ ^ j) ∧
      ‖M.e W (η 0 1) - ρ * (T W + 1) * (ρ * cr X t ψ f W)‖ ≤ p ^ 6 * δ * (‖ρ‖ ^ 2 * (N * ‖s W‖ ^ j)) := fun W m => by
    have eW := (i.2 W).1 m
    have u : ((X.ev W t - (X.ev V t - ρ) : Qb p) : ℂ_[p]) = ρ * (T W + 1) := by rw [← sub_add, coe_Qb_add, ← hs, sT]; ring
    have nu : ‖(ρ : ℂ_[p]) * (T W + 1)‖ = ‖ρ‖ := by rw [← u, PadicComplex.norm_extends]; exact (y.le W.2).2.2
    obtain ⟨c1, c2⟩ := det_ne_zero_and_norm_conj_entry_sub_le (d := d.map (M.e W)) (η := η.map (M.e W)) (x := ρ * (T W + 1) * th X t (fun g => !![ψ g]) W 0 0) (y := ρ * (T W + 1) * (ρ * cr X t ψ f W))
      (N := ‖ρ‖ ^ 2 * (N * ‖s W‖ ^ j)) r1 fun i j => le_trans (by rw [← Matrix.map_one _ (map_zero (M.e W)) (map_one _), ← Matrix.map_sub _ (map_sub _)]; exact norm_e_le_norm M _ _) (b1 i j).1
    have eD : (ι • d).map (M.e W) = d.map (M.e W) := by ext i j; simp [eW]
    obtain ⟨S, -, hS, sj⟩ := oj.2
    have := smul_higgsField_mul_eq_of_solution M hp ck hu_holds h' g e W (yb W.2) hS (d := ι • d) (η := η) (eD ▸ c1) fun u a => by
      have a' : u.1 ∈ J := sj ⟨u.2, a⟩
      refine ⟨Matrix.ext fun i j => (b1 i j).2.2 u (h.2.2.1 a'), fun i j => (norm_kummerCocycle_smul_le M _ _).trans ((b1 i j).2.1.trans r), ?_⟩
      rw [smul_mul_assoc, ← b2 u a', ← mul_smul_comm]
      congr 1
      ext i j; simp [εf u a']
    rw [Matrix.map_mul, eD, u, th_affine_eq fieldNaturality_holds hp (yb W.2) h', cr_linear_combination fieldNaturality_holds hp (yb W.2) h h] at this
    have ny : ‖(ρ : ℂ_[p]) * (T W + 1) * (ρ * cr X t ψ f W)‖ ≤ ‖ρ‖ ^ 2 * (N * ‖s W‖ ^ j) := by
      rw [norm_mul, nu, norm_mul, nr, ← mul_assoc, ← sq]; gcongr; exact (bd W m).2
    refine ⟨ny, c2 ?_ ny (by simpa using this)⟩
    rw [norm_mul, nu, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((bd W m).1.trans ?_) r0.le
    rw [pow_succ', mul_left_comm]
    exact mul_le_mul_of_nonneg_right (ns W ▸ mem_closedBall_iff_norm.1 (ball W)) (N0 W m)
  have all : ∀ W : k.Y, ‖M.e W (η 0 1)‖ ≤ ‖ρ‖ ^ (j + 2) * N * ‖T W‖ ^ j := fun W => by
    obtain ⟨U, m, q⟩ := (sh.2.2.2.1 _ (ball W)).2.1
    have mU : U ∈ k.Y := y.ge ⟨m.1.1, m.1.2.1, q ▸ (y.le W.2).2.2⟩
    obtain ⟨u, a, c⟩ := (((padicSimpson_w0.ev p X hp).2 t h.1).2.1 _).2 U ⟨m.1.1, m.1.2.1, q⟩ W ⟨W.2.1, (yb W.2).2.1, rfl⟩
    have a := ge.ge a
    rw [← (b1 0 1).2.2 ⟨u, a.1⟩ a.2, e_smul_eq_of_mem_fx_Cs M a.2 ⟨U, mU⟩ W c.symm]
    have := ultrametric_norm_add_le_of_le₁₃ ((key ⟨U, mU⟩ m).2.trans (mul_le_of_le_one_left (by positivity) r1.le)) (key ⟨U, mU⟩ m).1
    rw [sub_add_cancel, ns, q, ← ns, nT] at this
    exact this.trans_eq (by ring)
  obtain ⟨L, l1, l2⟩ := exists_leading_term_on_circle hp M g (T := T) (fun _ => rfl) t1 (fun γ γ0 => (pt γ γ0).imp fun _ a => a.2) j _ (b1 0 1).2.2
    ((M.nm _ _).2 fun W => (all W).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (t1 W)))) fun W _ => all W
  have c0 : (ρ : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (nr ▸ r0)
  obtain ⟨L, rfl⟩ : ∃ L', L = ρ ^ (j + 2) * L' := ⟨_, (mul_div_cancel₀ L (pow_ne_zero _ c0)).symm⟩
  rw [norm_mul, norm_pow, nr] at l1
  have l1 := le_of_mul_le_mul_left l1 (by positivity)
  have p12 : (1 : ℝ) ≤ p ^ 12 := one_le_pow₀ p1.le
  refine ⟨L, fun W m => ?_⟩
  have nl : ‖-(L * s W ^ j)‖ ≤ N * ‖s W‖ ^ j := by rw [norm_neg, norm_mul, norm_pow]; gcongr
  rcases lt_or_ge ‖s W‖ ‖ρ‖ with l | l
  swap
  · rw [sub_eq_add_neg]
    exact ((ultrametric_norm_add_le_of_le₁₃ (bd W m).2 nl).trans_eq (one_mul _).symm).trans (up W m _ _ (one_le_mul_of_one_le_of_one_le p12 (le_max_of_le_right ((one_le_div r0).2 l))))
  lift W to k.Y using inY W m l
  have q : ‖s W‖ / ‖ρ‖ = ‖T W‖ := by rw [nT, mul_div_cancel_left₀ _ r0.ne']
  have n1 : ‖T W + 1‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₇ (by rw [add_sub_cancel_right, ← q]; exact (div_lt_one r0).2 l)
  have id : (ρ : ℂ_[p]) ^ 2 * (T W + 1) * (cr X t ψ f W - L * s W ^ j) = -(M.e W (η 0 1) - ρ * (T W + 1) * (ρ * cr X t ψ f W)) +
      (M.e W (η 0 1) - ρ ^ (j + 2) * L * T W ^ j + ρ ^ 2 * (T W * -(L * s W ^ j))) := by rw [sT]; ring
  have m0 : 0 ≤ max δ ‖T W‖ := le_max_of_le_left δ0.le
  have u1 := mul_le_mul_of_nonneg_left (up W m (p ^ 6 * δ) (max δ ‖T W‖) (by gcongr; exacts [p1.le, by norm_num, le_max_left _ _])) (sq_nonneg ‖ρ‖)
  have u2 := mul_le_mul_of_nonneg_left (up W m ‖T W‖ (max δ ‖T W‖) ((le_max_right _ _).trans (le_mul_of_one_le_left m0 p12))) (sq_nonneg ‖ρ‖)
  have i2 := congrArg norm id
  rw [norm_mul, norm_mul, n1, norm_pow, nr, mul_one] at i2
  rw [q]
  refine le_of_mul_le_mul_left (i2.trans_le (ultrametric_norm_add_le_of_le₁₃ ?_ (ultrametric_norm_add_le_of_le₁₃ ?_ ?_))) (pow_pos r0 2)
  · rw [norm_neg]; exact ((key W m).2.trans_eq (by ring)).trans u1
  · exact ((l2 W).trans_eq (by rw [nT]; ring)).trans u2
  · refine le_trans ?_ u2
    rw [norm_mul, norm_mul, norm_pow, nr]; gcongr
end ProPGrothendieck.HyperbolicCurves
