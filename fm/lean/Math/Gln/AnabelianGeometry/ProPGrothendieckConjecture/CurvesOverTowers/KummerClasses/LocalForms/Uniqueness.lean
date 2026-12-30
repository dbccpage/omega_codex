import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
open scoped Pointwise
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {X : ClosedCurveField p} {t b b' f : X.Ω} {J : Subgroup X.Au} {V W : X.ValuationRings} {ρ ρ' : Qb p} {A A₁ : CurveWithCusps X} {η : ℕ → Qb p} {B : Set (Qb p)} {φ φ' : ℕ → ℂ_[p]} {R : ℝ} {z : ℂ_[p]}
  {e e' : X.Au → ℤ_[p]} {c c' : ℤ_[p]}
theorem norm_coeff_mul_pow_le_of_bound (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) (k : ℕ) : ‖φ k * z ^ k‖ ≤ (p : ℝ)⁻¹ ^ k := by
  have : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_comm ‖z‖]
  exact (by gcongr : _ ≤ _).trans (h.2 k)
theorem l2_q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
theorem l2_t0 (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) : Tendsto (fun k => φ k * z ^ k) atTop (𝓝 0) := squeeze_zero_norm (norm_coeff_mul_pow_le_of_bound h n) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) l2_q1)
theorem summable_coeff_mul_pow_of_bound (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) : Summable fun k => φ k * z ^ k := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ l2_t0 h n)
theorem norm_ser_le_inv_of_bound (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) : ‖ser φ z‖ ≤ (p : ℝ)⁻¹ := IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by
  cases k with
  | zero => simp [h.1]
  | succ k => exact (norm_coeff_mul_pow_le_of_bound h n _).trans (pow_le_of_le_one (by positivity) l2_q1.le k.succ_ne_zero)
theorem l2_bd (h : CurvesOverTowers.Bd φ R) {S : ℝ} (s : 0 ≤ S) (l : S ≤ R) : CurvesOverTowers.Bd φ S := ⟨h.1, fun k => (by gcongr : _ ≤ _).trans (h.2 k)⟩
theorem norm_padicInt_to_padicComplex₂ (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := norm_algebraMap' ℂ_[p] (a : ℚ_[p])
theorem l2_lin (h : CurvesOverTowers.Bd φ R) (h' : CurvesOverTowers.Bd φ' R) (r : 0 ≤ R) {a : ℂ_[p]} (n : ‖a‖ ≤ 1) : CurvesOverTowers.Bd (φ + a • φ') R ∧ ∀ z, ‖z‖ ≤ R → ser (φ + a • φ') z = ser φ z + a * ser φ' z := by
  refine ⟨⟨by simp [h.1, h'.1], fun k => (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)).trans ?_⟩, fun z k => ?_⟩
  · rw [max_mul_of_nonneg _ _ (by positivity), Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact max_le (h.2 k) (mul_le_one₀ n (by positivity) (h'.2 k))
  · rw [ser, ser, ser, ← tsum_mul_left, ← (summable_coeff_mul_pow_of_bound h k).tsum_add ((summable_coeff_mul_pow_of_bound h' k).mul_left a)]
    exact tsum_congr fun k => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem l2_act (σ : padicAbsGaloisGroup p) (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) : σ • ser φ z = ser (fun k => σ • φ k) (σ • z) :=
  (((summable_coeff_mul_pow_of_bound h n).hasSum.map (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)).tsum_eq.symm).trans (tsum_congr fun k => (padicComplex_galois_smul_mul₂ σ _ _).trans (by rw [padicComplex_galois_smul_pow]))
theorem exists_ser_eq_mul_tendsto_coeff_one (h : CurvesOverTowers.Bd φ R) (r : 0 < R) : ∃ ψ : ℂ_[p] → ℂ_[p], Tendsto ψ (𝓝 0) (𝓝 (φ 1)) ∧ ∀ z, ‖z‖ ≤ R → ser φ z = z * ψ z := by
  have e z (n : ‖z‖ ≤ R) : ser φ z = z * (φ 1 + z * ∑' k, φ (k + 2) * z ^ k) := by
    rw [ser, ← (summable_coeff_mul_pow_of_bound h n).sum_add_tsum_nat_add 2, mul_add, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    · simp [Finset.sum_range_succ, h.1, mul_comm]
    · exact tsum_congr fun k => by ring
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨_, ?_, e⟩
  have : Tendsto (fun z : ℂ_[p] => z * ∑' k, φ (k + 2) * z ^ k) (𝓝 0) (𝓝 0) := squeeze_zero_norm' (a := fun z => ‖z‖ * (R ^ 2)⁻¹) (mem_of_superset (closedBall_mem_nhds 0 r) fun z m => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by
      have := mem_closedBall_zero_iff.1 m
      have : R ≤ p * R := le_mul_of_one_le_left r.le p1
      rw [← one_div, le_div_iff₀ (by positivity), norm_mul, norm_pow, mul_assoc]
      refine le_trans ?_ (h.2 (k + 2))
      rw [pow_add]; gcongr; linarith) (norm_nonneg _))) (by simpa using tendsto_norm_zero.mul_const (R ^ 2)⁻¹)
  simpa using this.const_add (φ 1)
theorem l2_inf {H H' : Subgroup X.Au} (h : A.IsCoveringGroup H) (k : A.IsCoveringGroup H') : A.IsCoveringGroup (H ⊓ H') := by
  obtain ⟨S, a, u⟩ := h.2.1
  obtain ⟨S', a', u'⟩ := k.2.1
  exact ⟨inf_le_left.trans h.1, ⟨S ∪ S', a.union a', fun s m => ⟨u s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m), u' s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) m)⟩⟩,
    fun V v n s j q => ⟨h.2.2 V v n s j q, k.2.2 V v n s j q⟩⟩
theorem curveWithCusps_le_self (A : CurveWithCusps X) : A.IsCoveringWithSameCusps A := ⟨⟨le_rfl, (l1_cs A).2, fun _ _ _ _ j _ => j⟩, rfl⟩
theorem hom_indicator_of_le {M : Type} [AddCommGroup M] {F : Filter M} {l : X.Au → M} (h : A.IsHomExtendedByZero F l) (k : A.IsCoveringWithSameCusps A₁) : A₁.IsHomExtendedByZero F (Set.indicator A₁.J l) := by
  refine ⟨fun s a g c => by rw [Set.indicator_of_mem a, Set.indicator_of_mem c, Set.indicator_of_mem (mul_mem a c), h.1 s (k.1.1 a) g (k.1.1 c)], fun s a => Set.indicator_of_notMem a _, fun W m => ?_⟩
  obtain ⟨H, o, u⟩ := h.2.2 W m
  have := l2_inf o k.1
  exact ⟨_, ⟨inf_le_right, this.2.1, fun V v n s j => this.2.2 V v (k.2 ▸ n) s (k.1.1 j)⟩, fun s a => by rw [Set.indicator_of_mem (Subgroup.mem_inf.1 a).2]; exact u s a.1⟩
theorem l2_sub (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {J J' : Set X.Au} (h : IsSheetOverDisc X t B J V ρ b) (k : IsSheetOverDisc X t B J' V ρ b') (l : J' ⊆ J) : PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := fun _ w =>
  ((mem_sheet_mul_iff k h).1 (s0_sub hp ht k (Set.inter_eq_left.2 l ▸ s0_int hp ht k h :) w)).2
theorem l2_lr (hp : p ≠ 2) {l : X.Au → ℤ_[r]} {c R} (h : A.IsKummerClassOnSheet t V ρ b η l c R) (k : A.IsCoveringWithSameCusps A₁) (n : ‖ρ'‖ ≤ ‖ρ‖) (s : A₁.IsDiscSheet₂ t V ρ' b') : A₁.IsKummerClassOnSheet t V ρ' b' η (Set.indicator A₁.J l) c R := ⟨s, hom_indicator_of_le h.2.1 k, fun m => by
  obtain ⟨y, f, e, o, ei, u⟩ := h.2.2 m
  have := Sh_and_Sp_subset_of_norm_le h.1.2.2.2.1 s.2.2.2.1.1 n
  exact ⟨y, f, e, o, fun g j => by rw [Set.indicator_of_mem j, ei g (k.1.1 j)], fun W w => u W (this.2 (l2_sub hp s.1 this.1 s.2.2.2.1 k.1.1 w))⟩⟩
theorem l2_lr' (hp : p ≠ 2) {l : X.Au → ℤ_[r]} {c R} (h : A.IsKummerClassOnSheet t V ρ b η l c R) (n : ‖ρ'‖ ≤ ‖ρ‖) (s : A.IsDiscSheet₂ t V ρ' b') : A.IsKummerClassOnSheet t V ρ' b' η l c R :=
  Set.indicator_eq_self.2 (fun g m => by_contra fun j => m (h.2.1.2.1 g j) : l.support ⊆ A.J) ▸ l2_lr hp h (curveWithCusps_le_self A) n s
theorem norm_ev_le_of_mem_sheet (h : A.IsDiscSheet₂ t V ρ b) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ‖(X.ev W t : ℂ_[p])‖ ≤ ‖ρ‖ := (norm_algebraMap' ℂ_[p] (X.ev W t)).trans_le (by simpa [h.2.2.1] using w.1.2.2)
theorem l2_ne (hp : p ≠ 2) {w x : ℂ_[p]} {m : ℕ} (n : ‖x‖ ≤ (p : ℝ)⁻¹) (h : ‖w - exp x‖ * p ^ (m + 1) ≤ 1) : ‖w - exp x‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) ∧ ‖w‖ = 1 ∧ ‖exp x‖ = 1 := by
  have a : ‖w - exp x‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by rwa [inv_pow, ← one_div, le_div_iff₀ (pow_pos (Nat.cast_pos.2 (NeZero.pos p)) _)]
  have u {x y : ℂ_[p]} (k : ‖y‖ = 1) (l : ‖x - y‖ < 1) : ‖x‖ = 1 := by
    rw [← sub_add_cancel x y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (k ▸ l.ne), k, max_eq_right l.le]
  have := u norm_one (((exp_norm ex_holds₂ hp norm_one.le n).trans_le n).trans_lt l2_q1)
  exact ⟨a, u this (a.trans_lt (pow_lt_one₀ (by positivity) l2_q1 m.succ_ne_zero)), this⟩
theorem l2_cmp (hp : p ≠ 2) {t' : X.Ω} (h : A.Lo t V ρ b e c φ) (h' : A.Lo t' V ρ' b' e c φ') (tt : t = t' ∨ c = 0) (i : PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t' V ρ' b') (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (n : ‖X.ev W t‖ ≤ (p : ℝ)⁻¹ * ‖ρ‖) :
    ser φ (X.ev W t) = ser φ' (X.ev W t') := by
  have E := ex_holds₂ p ℂ_[p] hp norm_one.le
  have s W w := norm_ser_le_inv_of_bound h.1 (norm_ev_le_of_mem_sheet (W := W) h.2.1 w)
  have s' W w := norm_ser_le_inv_of_bound h'.1 (norm_ev_le_of_mem_sheet (W := W) h'.2.1 (i w))
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (l2_q1 (p := p)))) fun m => ?_))
  obtain ⟨y, f, q, o, ei, u⟩ := h.2.2.2 m
  obtain ⟨y', f', q', o', ei', u'⟩ := h'.2.2.2 m
  have ⟨ht, hJ, v0, sh, _⟩ := h.2.1
  have a W w := l2_ne hp (s W w) (u W w).2
  have a' W w := l2_ne hp (s' W w) (u' W (i w)).2
  have n0 W w : X.ev W f ≠ 0 := fun z => by simpa [z] using (a W w).2.1
  have n1 W w : X.ev W f' ≠ 0 := fun z => by simpa [z] using (a' W w).2.1
  have d : (y / y') ^ p ^ m = f / f' := by
    rw [div_pow, q, q']; rcases tt with rfl | rfl
    · exact mul_div_mul_left _ _ (pow_ne_zero _ fun z => ht (z ▸ isAlgebraic_zero))
    · simp [l1_ap]
  obtain ⟨-, k⟩ := l1_cmp hp ht (l1_le hJ) (l1_cs A).2 sh (NeZero.ne (p ^ m)) (w := y / y') (fun s j => by
    rw [map_div₀, ei s j, ei' s j, mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero _).2 ((X.ep m).1.ne_zero (NeZero.ne _))))]) fun W w => by
    rw [d, map_div₀, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨(u W w).1, n0 W w⟩, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨(u' W (i w)).1, n1 W w⟩, div_one]
  have pw W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := (place_ev_pow w.1.1 (k W w).1 _).symm.trans ((congrArg _ d).trans (div_mem_and_ev_div w.1.1 (u W w).1 (u' W (i w)).1 (n1 W w)).2)
  obtain ⟨x, xn, xe⟩ := E.2 ((X.ev W (y / y') / X.ev V (y / y') : Qb p) : ℂ_[p]) (by
    have := (k W w).2.2
    rw [← norm_algebraMap' ℂ_[p], map_sub, map_one, v0, sub_zero, norm_div] at this
    exact this.trans ((div_le_iff₀ (norm_pos_iff.2 sh.1)).2 n))
  have g := exp_norm ex_holds₂ hp norm_one.le ((IsUltrametricDist.norm_nsmul_le x (p ^ m)).trans xn)
  rw [← padicComplex_exp_pow_eq_exp_nsmul hp xn, xe, PadicComplex.coe_eq, ← map_pow, div_pow, pw W w, pw V sh.2.1, o, o', div_one, div_one, map_div₀, div_sub_one ((map_ne_zero _).2 (n1 W w)), norm_div, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, (a' W w).2.1, div_one,
    nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, padicComplex_norm_prime₄] at g
  rw [← (E.1 _ _ (s W w) (s' W w)).2.1, ← sub_add_sub_cancel _ (X.ev W f : ℂ_[p]), ← sub_add_sub_cancel (X.ev W f : ℂ_[p]) (X.ev W f' : ℂ_[p])]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_sub_rev _ _).trans_le (a W w).1) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (g.trans_le ((mul_le_mul_of_nonneg_left xn (by positivity)).trans_eq (pow_succ _ m).symm)) (a' W w).1)))
theorem localForm_unique (hp : p ≠ 2) (h : A.Lo t V ρ b e c φ) (h' : A.Lo t V ρ' b' e c' φ') : c = c' ∧ φ = φ' := by
  wlog l : ‖ρ‖ ≤ ‖ρ'‖ generalizing ρ ρ' b b' c c' φ φ'
  · exact (this h' h (not_le.1 l).le).imp Eq.symm Eq.symm
  have ⟨ht, hJ, v0, sh, _⟩ := h.2.1
  obtain rfl : c = c' := PadicInt.ext_of_toZModPow.1 fun m => by
    obtain ⟨τ, q⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ m))
    obtain ⟨s, g, a, d⟩ := l1_gen ht ⟨sh.2.1.1.1, sh.2.1.1.2.1, v0⟩ (NeZero.ne _) q (X.ep m).1.pow_eq_one
    have j := sh.2.2.2.2 s g V sh.2.1 (a.symm ▸ sh.2.1)
    have k {ρ b c φ} (h : A.Lo t V ρ b e c φ) : X.ζ m ^ (e s).appr m = X.ζ m ^ c.appr m := (h.2.2.2 m).elim fun y ⟨f, e, o, ei, u⟩ =>
      multiplier_eq_pow_of_ev_eq_one (NeZero.ne _) (fun z : t = 0 => ht (z ▸ isAlgebraic_zero)) sh.2.1.1.1 e q (u V h.2.1.2.2.2.1.2.1).1 o ((l1_cs A).1 j) a (map_pow X.c _ _ ▸ ei s j) d
    exact (compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep m).1 ((k h).symm.trans (k h'))
  have h2 : A.Lo t V ρ b e c φ' := ⟨l2_bd h'.1 (norm_nonneg _) l, l2_lr' hp h'.2 l h.2.1⟩
  have n1 : ‖p * ρ‖ = (p : ℝ)⁻¹ * ‖ρ‖ := by rw [norm_mul, norm_prime_padicAlgClosure]
  have n2 := n1.trans_le (mul_le_of_le_one_left (norm_nonneg _) l2_q1.le)
  obtain ⟨s1, i1⟩ := Sh_and_Sp_subset_of_norm_le sh (mul_ne_zero (NeZero.ne _) sh.1) n2
  have n3 := (norm_algebraMap' ℂ_[p] _).trans_le n2
  have r0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 s1.1
  refine ⟨rfl, funext fun k => mul_right_cancel₀ (pow_ne_zero k r0) (sub_eq_zero.1 (norm_le_zero_iff.1 (norm_coeff_sub_le_of_ser_sub_le (l2_t0 h.1 n3) (l2_t0 h2.1 n3) (fun z n => ?_) k)))⟩
  obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq s1 n
  have e (φ : ℕ → ℂ_[p]) : ser (fun k => φ k * algebraMap (Qb p) ℂ_[p] (p * ρ) ^ k) ((X.ev W t - X.ev V t) / (p * ρ) : Qb p) = ser φ (X.ev W t) :=
    tsum_congr fun k => by rw [v0, sub_zero, PadicComplex.coe_eq, map_div₀, mul_assoc, ← mul_pow, mul_div_cancel₀ _ r0]; rfl
  rw [e, e, l2_cmp hp h h2 (.inl rfl) le_rfl (i1 w) (by simpa [v0, norm_prime_padicAlgClosure] using w.1.2.2), sub_self, norm_zero]
end ProPGrothendieck.CurvesOverTowers
