import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SplitCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.CommonZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [hq : Fact p.Prime]
theorem padicComplex_norm_add_le_of_le₄ {x y : ℂ_[p]} {ε : ℝ} (a : ‖x‖ ≤ ε) (b : ‖y‖ ≤ ε) : ‖x + y‖ ≤ ε := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem padicComplex_norm_mul_le_mul {x y : ℂ_[p]} {a b : ℝ} (h : ‖x‖ ≤ a) (k : ‖y‖ ≤ b) : ‖x * y‖ ≤ a * b := (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))
theorem norm_natCast_mul_pow_pred_le {z : ℂ_[p]} {ρ : ℝ} (r : 0 < ρ) (h : ‖z‖ ≤ ρ) (j : ℕ) : ‖j * z ^ (j - 1)‖ ≤ ρ⁻¹ * ρ ^ j := by
  cases j with
  | zero => simp [r.le]
  | succ j =>
    refine (padicComplex_norm_mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ _) ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) h _))).trans_eq ?_
    rw [Nat.add_sub_cancel]; field_simp; ring
theorem norm_pow_sub_taylor_one_le {z w : ℂ_[p]} {ρ : ℝ} (r : 0 < ρ) (h : ‖z‖ ≤ ρ) (k : ‖w‖ ≤ ρ) (j : ℕ) : ‖w ^ j - z ^ j - j * z ^ (j - 1) * (w - z)‖ ≤ (‖w - z‖ / ρ) ^ 2 * ρ ^ j := by
  induction j with
  | zero => simp; positivity
  | succ j i =>
    have : w ^ (j + 1) - z ^ (j + 1) - (j + 1 : ℕ) * z ^ (j + 1 - 1) * (w - z) = w * (w ^ j - z ^ j - j * z ^ (j - 1) * (w - z)) + j * z ^ (j - 1) * (w - z) ^ 2 := by
      cases j
      · simp
      · simp; ring
    rw [this]
    exact padicComplex_norm_add_le_of_le₄ ((padicComplex_norm_mul_le_mul k i).trans_eq (by ring)) ((padicComplex_norm_mul_le_mul (norm_natCast_mul_pow_pred_le r h j) (norm_pow _ _).le).trans_eq (by field_simp; ring))
theorem summable_and_norm_tsum_mul_le {φ : ℕ → ℂ_[p]} {ρ : ℝ} (h : Bd φ ρ) {g : ℕ → ℂ_[p]} {C : ℝ} (k : ∀ j, ‖g j‖ ≤ C * ρ ^ j) : Summable (fun j => φ j * g j) ∧ ‖∑' j, φ j * g j‖ ≤ C * (p : ℝ)⁻¹ := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hq.out.one_lt
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (k 0)
  have b j : ‖φ j * g j‖ ≤ C * (p : ℝ)⁻¹ ^ j := (padicComplex_norm_mul_le_mul le_rfl (k j)).trans (by
    rw [mul_left_comm, inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 ((h.2 j).trans_eq' (by ring))) C0)
  refine ⟨.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).mul_left C) b, IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_⟩
  cases j with
  | zero => rw [h.1, zero_mul, norm_zero]; positivity
  | succ j => exact (b _).trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ p1.le) j.succ_ne_zero) C0)
theorem kummer_class_first_order_estimate (hp : p ≠ 2) {φ : ℕ → ℂ_[p]} {ρ η : ℝ} (r : 0 < ρ) (h : Bd φ ρ) {z w f f₀ α c : ℂ_[p]} {k : ℕ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (η1 : η < 1) (a1 : ‖(w - z) / z‖ ≤ η) (a2 : ‖w - z‖ / ρ ≤ η)
    (a3 : ‖(c / z + ∑' j, φ j * (j * z ^ (j - 1)) - α) * (w - z)‖ ≤ η * η) (a4 : ‖k - c‖ ≤ η) (a5 : ‖f - exp (ser φ w)‖ ≤ η * η) (a6 : ‖f₀ - exp (ser φ z)‖ ≤ η * η) :
    ‖f₀‖ = 1 ∧ ‖(1 + (w - z) / z) ^ k * f - f₀ * (1 + α * (w - z))‖ ≤ η * η := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hq.out.one_lt
  have pi := inv_lt_one_of_one_lt₀ p1
  have η0 := (norm_nonneg _).trans a1
  have η2 : η * η ≤ η := mul_le_of_le_one_left η0 η1.le
  have s (y : ℂ_[p]) (k : ‖y‖ ≤ ρ) := summable_and_norm_tsum_mul_le h (g := (y ^ ·)) (C := 1) fun j => by rw [one_mul, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) k _
  simp only [one_mul] at s
  have sd := summable_and_norm_tsum_mul_le h (norm_natCast_mul_pow_pred_le r hz)
  have st := (summable_and_norm_tsum_mul_le h (norm_pow_sub_taylor_one_le r hz hw)).2
  have e : ∑' j, φ j * (w ^ j - z ^ j - j * z ^ (j - 1) * (w - z)) = ser φ w - ser φ z - (∑' j, φ j * (j * z ^ (j - 1))) * (w - z) := by
    rw [ser, ser, ← tsum_mul_right, ← (s w hw).1.tsum_sub (s z hz).1, ← ((s w hw).1.sub (s z hz).1).tsum_sub (sd.1.mul_right _)]
    exact tsum_congr fun j => by ring
  rw [e] at st
  replace st := st.trans ((mul_le_of_le_one_right (by positivity) pi.le).trans ((pow_le_pow_left₀ (by positivity) a2 2).trans_eq (sq η)))
  replace sd := (padicComplex_norm_mul_le_mul (sd.2.trans (mul_le_of_le_one_right (by positivity) pi.le)) (le_refl ‖w - z‖)).trans ((inv_mul_eq_div _ _).trans_le a2)
  generalize ∑' j, φ j * (j * z ^ (j - 1)) = D at *
  have d1 : ‖ser φ w - ser φ z‖ ≤ (p : ℝ)⁻¹ := by rw [sub_eq_add_neg]; exact padicComplex_norm_add_le_of_le₄ (s w hw).2 ((norm_neg _).trans_le (s z hz).2)
  have d2 : ‖ser φ w - ser φ z‖ ≤ η := by simpa using padicComplex_norm_add_le_of_le₄ (st.trans η2) sd
  have ex := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  have x1 (y : ℂ_[p]) (k : ‖y‖ ≤ (p : ℝ)⁻¹) : ‖exp y - 1‖ = ‖y‖ := by simpa using (ex y 0 k (by simp)).2.1
  have x2 := (ex _ _ (s z hz).2 d1).2.2 (.all _ _)
  have x3 := (l1_q hp d1).trans ((pow_le_pow_left₀ (norm_nonneg _) d2 2).trans_eq (sq η))
  have x4 := (x1 _ d1).trans_le d2
  have u (y : ℂ_[p]) (k : ‖y - 1‖ ≤ η) : ‖y‖ ≤ 1 := by simpa using padicComplex_norm_add_le_of_le₄ (k.trans η1.le) norm_one.le
  have f1 : ‖f₀‖ = 1 := by
    have : ‖f₀ - 1‖ < 1 := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((a6.trans η2).trans_lt η1) ((x1 (ser φ z) (s z hz).2).trans_lt ((s z hz).2.trans_lt pi)))
    simpa [this.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := f₀ - 1) (y := 1) (by simpa using this.ne)
  refine ⟨f1, ?_⟩
  change exp (ser φ z + _) = exp (ser φ z) * _ at x2
  rw [add_sub_cancel] at x2
  rw [x2] at a5
  have t := norm_pow_sub_taylor_one_le one_pos norm_one.le (padicComplex_norm_add_le_of_le₄ norm_one.le (a1.trans η1.le)) k
  simp only [one_pow, mul_one, add_sub_cancel_left, div_one] at t
  replace t := t.trans ((pow_le_pow_left₀ (norm_nonneg _) a1 2).trans_eq (sq η))
  have t1 : ‖(1 + (w - z) / z) ^ k - 1‖ ≤ η := by simpa using padicComplex_norm_add_le_of_le₄ (t.trans η2) ((padicComplex_norm_mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ k) a1).trans_eq (one_mul η))
  have := padicComplex_norm_add_le_of_le₄ (padicComplex_norm_add_le_of_le₄ (padicComplex_norm_mul_le_mul (u _ t1) a5) (padicComplex_norm_mul_le_mul (show ‖-_‖ ≤ 1 from (norm_neg _).trans_le ((padicComplex_norm_mul_le_mul (u _ t1) (u _ x4)).trans_eq (one_mul _))) a6))
    (padicComplex_norm_mul_le_mul f1.le (padicComplex_norm_add_le_of_le₄ (padicComplex_norm_add_le_of_le₄ (padicComplex_norm_add_le_of_le₄ (padicComplex_norm_add_le_of_le₄ (padicComplex_norm_add_le_of_le₄ (padicComplex_norm_mul_le_mul t1 x4) t) x3) st) (padicComplex_norm_mul_le_mul a4 a1)) a3))
  rw [one_mul] at this
  convert this using 2
  ring
variable {X : ClosedCurveField p} {t b : X.Ω} {a ρ : Qb p} {V W : X.ValuationRings} {J : Subgroup X.Au} {B : Set (Qb p)}
theorem sub_const_mem_iff_and_ev_sub_const (v : IsPlaceTrivialOnConstants ℚ_[p] V) : (t - X.c a ∈ V ↔ t ∈ V) ∧ (t ∈ V → X.ev V (t - X.c a) = X.ev V t - a) :=
  ⟨⟨fun h => by simpa using add_mem h (c_mem_valuationSubring v a), fun h => sub_mem h (c_mem_valuationSubring v a)⟩, fun h => by rw [place_ev_sub v h (c_mem_valuationSubring v a), placeValue_const v]⟩
theorem mem_PP_sub_const_iff {Z : Set (Qb p)} : V ∈ X.PP (t - X.c a) Z ↔ V ∈ X.PP t ((· - a) ⁻¹' Z) :=
  and_congr_right fun v => by rw [(sub_const_mem_iff_and_ev_sub_const v).1]; exact and_congr_right fun h => by rw [(sub_const_mem_iff_and_ev_sub_const v).2 h]; rfl
theorem sheet_of_sheet_sub_const {J : Set X.Au} (h : IsSheetOverDisc X (t - X.c a) ∅ J V ρ b) : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V ρ b = PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ IsSheetOverDisc X t ∅ J V ρ b := by
  have v := (sub_const_mem_iff_and_ev_sub_const (a := a) h.2.1.1.1).2 (mem_PP_sub_const_iff.1 h.2.1.1).2.1
  have o z : z - a ∈ closedBall (X.ev V (t - X.c a)) ‖ρ‖ ↔ z ∈ closedBall (X.ev V t) ‖ρ‖ := by simp [v]
  have e : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V ρ b = PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := Set.ext fun W => and_congr_left' (mem_PP_sub_const_iff.trans (and_congr_right' (and_congr_right' (o _))))
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [e] at h2 h4 h5
  refine ⟨e, h1, h2, h3, fun z k => ⟨id, ?_, fun W w => (h4 _ ((o z).2 k)).2.2 W (mem_PP_sub_const_iff.2 ⟨w.1, w.2.1, congrArg (· - a) w.2.2⟩)⟩,
    fun s k => h5 s (mem_Fx_insert_Cs_iff.2 ⟨by rw [map_sub, (mem_Fx_insert_Cs_iff.1 k).1, (mem_Fx_insert_Cs_iff.1 k).2], (mem_Fx_insert_Cs_iff.1 k).2⟩)⟩
  obtain ⟨W, w, u⟩ := (h4 _ ((o z).2 k)).2.1
  exact ⟨W, w, sub_left_injective (((sub_const_mem_iff_and_ev_sub_const w.1.1).2 w.1.2.1).symm.trans u)⟩
section
variable (hp : p ≠ 2) (c : AnnulusChart X) {β R : Qb p} (g : c.g = Polynomial.X) (e : t = X.c β + X.c R * c.τ 0) (R0 : R ≠ 0)
include e R0
theorem root_mem_and_ev_pow_eq_sub_div (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) (k : ℕ) : c.τ k ∈ V ∧ X.ev V (c.τ k) ^ p ^ k = (X.ev V t - β) / R := by
  have o : c.τ k ^ p ^ k = X.c R⁻¹ * (t - X.c β) := by
    rw [e, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ R0, map_one, one_mul, ← tau_add_pow_prime_pow_eq_tau c 0 k, zero_add]
  have u : c.τ k ∈ V := mem_place_of_pow_mem (prime_pow_ne_zero₂ k) (o ▸ mul_mem (c_mem_valuationSubring v _) ((sub_const_mem_iff_and_ev_sub_const v).1.2 m))
  exact ⟨u, by rw [← place_ev_pow v u, o, place_ev_c_mul v _ ((sub_const_mem_iff_and_ev_sub_const v).1.2 m), (sub_const_mem_iff_and_ev_sub_const v).2 m, inv_mul_eq_div]⟩
theorem kummerCorner_G {s : X.Au} (h : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) : s ∈ c.G := mem_Fx_singleton_iff.2 (mul_left_cancel₀ ((map_ne_zero X.c).2 R0) (add_left_cancel (a := X.c β) (by
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 h
  rw [← e, ← a, e, map_add, map_mul, b, b])))
theorem kappa_eq_zero_of_smul_place_eq (m : V ∈ X.PP t {β}ᶜ) {s : X.Au} (h : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (f : s • V = V) : c.κ s = 0 := (kummerCocycle_eq_zero_iff c (kummerCorner_G c e R0 h)).2 fun k => by
  obtain ⟨u, w⟩ := root_mem_and_ev_pow_eq_sub_div c e R0 m.1 m.2.1 k
  have a := (Km_iff_apply_tau_eq_rootOfUnity_mul c).1 (kummerCocycle_spec c (kummerCorner_G c e R0 h)) k
  have := ev_smul_apply_of_fixes_c m.1 (mem_Fx_insert_Cs_iff.1 h).2 u
  rw [f, a, place_ev_c_mul m.1 _ u, mul_eq_right₀ fun z => div_ne_zero (sub_ne_zero.2 m.2.2) R0 (by rw [← w, z, zero_pow (prime_pow_ne_zero₂ k)])] at this
  rw [a, this, map_one, one_mul]
include hp g
theorem corner_of_kummerClass {n} {σ} (h : IsUnramifiedContinuousRep X t B J (n := n) σ) (Jt : J ≤ X.PointwiseFixingSubgroup {t}) (βB : β ∈ B) : IsUnramifiedContinuousRep X t B J (fun s => !![1, zC p (c.κ s); 0, 1]) ∧
    (W ∈ X.PP t Bᶜ → X.ev W t - β = R → R * cr X t 1 (fun s => zC p (c.κ s)) W = 1) := by
  have le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := Fx_insert_eq_inf t _ ▸ le_inf Jt h.2.2.1
  have k1 : c.κ 1 = 0 := (kummerCocycle_eq_zero_iff c (one_mem _)).2 fun _ => rfl
  have rc : IsUnramifiedContinuousRep X t B J (fun s => !![1, zC p (c.κ s); 0, 1]) := by
    refine rc_of_mul_tendsto_unramified h (fun s a s' a' => ?_) (by simp [k1, Matrix.one_fin_two]) (tendsto_germFilter_one_iff.2 fun ε ε0 => ?_) fun V m s a f => by
      simp [kappa_eq_zero_of_smul_place_eq c e R0 ⟨m.1, m.2.1, fun z => m.2.2 (z ▸ βB)⟩ a f, Matrix.one_fin_two]
    · simp [kummer_kappa_mul c (kummerCorner_G c e R0 (le a)) (kummerCorner_G c e R0 (le a')), chi_eq_one_of_mem_Fx_Cs (h.2.2.1 a), add_comm]
    · obtain ⟨x, -, hx⟩ := exists_norm_kummerCocycle_le_of_fixes ev_holds₂ hp c ε0
      refine ⟨{c.τ 0, x}, Set.toFinite _, fun s a i j => ?_⟩
      have := hx s (mem_Fx_singleton_iff.2 (mem_Fx_iff_forall_apply_eq.1 a _ (by simp))) (mem_Fx_iff_forall_apply_eq.1 a _ (by simp))
      fin_cases i <;> fin_cases j <;> simp [ε0.le, norm_zC₂]
      exact this
  refine ⟨rc, fun w z => ?_⟩
  obtain ⟨M⟩ := mo_holds₂ p X hp c
  obtain ⟨-, -, y, -, -⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t h.1).2.2 c β R g e
  obtain ⟨x, -, hx⟩ := exists_norm_kummerCocycle_le_of_fixes ev_holds₂ hp c (δ := (p : ℝ)⁻¹) (inv_pos.2 (by exact_mod_cast hq.out.pos))
  have hth := smul_higgsField_mul_eq_of_solution M hp (circle_charts_with_derivation_of_base padicSimpson_w0) hu_holds rc g e ⟨W, y.ge ⟨w.1, w.2.1, congrArg norm z⟩⟩ w (Set.finite_singleton x) (d := 1) (η := !![0, 1; 0, 0]) (by simp) fun s hs => by
    have nb : ‖(c.κ s : ℚ_[p]) • (1 : M.A)‖ ≤ (p : ℝ)⁻¹ :=
      (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (chartRing_norm_one_le M)).trans (hx s s.2 (mem_Fx_iff_forall_apply_eq.1 hs x (Or.inl rfl))))
    refine ⟨?_, fun i j => ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp [nb]
    · have E : (c.κ s : ℚ_[p]) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) M.A) = !![0, (c.κ s : ℚ_[p]) • 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [E, SurfaceActionWeightCriterion.exp_upper_nilpotent_fin_two p, padicInt_smul_eq_k_zC_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have := congrFun (congrFun hth 0) 1
  simp only [z] at this
  simpa [cr] using this
end
end ProPGrothendieck.CurvesOverTowers
