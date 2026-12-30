import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.LatticeOrders

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Sheaf GaussianFoundations.Places MeasureTheory Set Filter Plane.Band
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P)

theorem dist_le_one (X Y : T.B.J) : dist X Y ≤ 1 := by linarith [dist_eq_rk X Y, Jets.rk_le_one (X ⊔ Y), rk_nonneg (X ⊓ Y)]

theorem dist_val_le (X Y : T.B.J) : dist X.1 Y.1 ≤ dist X Y :=
  (Jets.corank_mul_dist X Y).ge.trans (mul_le_of_le_one_left dist_nonneg ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)))

variable [P.HasInfinity]

theorem sum_le : ∃ C > 0, ∀ (ι : Type) (f : Z → ι) (x n d : ℝ) (g : P.Gates) (s : Finset T.B.J) (w : T.B.J → ℝ), Fine 2 x f → 1 ≤ n → 0 ≤ d →
    g.1.FactorsThrough f → (∀ X, 0 ≤ w X) → (∀ X ∈ s, Bdl X.1) →
    (∀ γ ∈ T.H, ∃ h : P.Gates, h.1.FactorsThrough f ∧ ∑ X ∈ s, w X * dist (h • X) (g • X) ≤ d ∧
      ∀ u, volume (cellChangeSet T h.1 (γ * P.ι u * γ⁻¹)) ≤ .ofReal (2 ^ x * (2 / n))) →
    ∑ X ∈ s, w X * (ht (g • X).1 - ht X.1) ≤ C * (∑ X ∈ s, w X * dist X (g • X) + Real.log (4 * n) * (d + (∑ X ∈ s, w X) * (2 ^ x * (2 / n)))) := by
  obtain ⟨C₁, p₁, h₁⟩ := integral_depth P
  obtain ⟨C₂, p₂, h₂⟩ := integral_beyond T
  obtain ⟨C₃, p₃, h₃⟩ := P.lintegral_min_le 2
  obtain ⟨i₀, l₀, f₀⟩ := measure_local (Z.measurable_pos (.singleton 0)) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal (Plane.HasInfinity.finite (P := P))).ge
  obtain ⟨C, c₀, c₁, c₂⟩ := ((eventually_ge_atTop ((P.c.κTotal (Z.pos ⁻¹' {0})).toReal * 6)).and
    ((eventually_ge_atTop C₁).and (eventually_ge_atTop (3 * C₃ + C₂)))).exists
  refine ⟨C, p₁.trans_le c₁, fun ι f x n d g s w F one pd factors pw bdl H => ?_⟩
  have t := tame T F
  have log : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
  obtain ⟨i₁, l₁⟩ := h₁ n one
  obtain ⟨i₂, l₂⟩ := h₂ ι f x F n one
  have band : MeasurableSet {z | |Z.pos z| ≤ 2} := measurableSet_le (by fun_prop) measurable_const
  let φ := {z | |Z.pos z| ≤ 2}.indicator fun z => ENNReal.ofReal (min 1 (n * dist z 1))
  obtain ⟨i₃, l₃, f₃⟩ := integral_local (P := P) (φ := φ) (.indicator (by fun_prop) band) (mul_nonneg p₃.le log)
    (by grw [lintegral_indicator band, h₃ n one]; gcongr; norm_num)
  set e := 2 ^ x * (2 / n)
  have pe : 0 ≤ e := by positivity
  set W := ∑ X ∈ s, w X
  set D := ∑ X ∈ s, w X * dist X (g • X)
  have pW : 0 ≤ W := Finset.sum_nonneg fun X _ => pw X
  have pD : 0 ≤ D := Finset.sum_nonneg fun X _ => mul_nonneg (pw X) dist_nonneg
  let δ (v) := ∑ X ∈ s, w X * (locLen (sheaf (g • X).1 ⊔ lattice T.B F.1) v - locLen (sheaf X.1 ⊔ lattice T.B F.1) v)
  let Bound (τ : Z → Set Z) (d : ℝ) (v) := ∫⁻ u, volume (τ u) ∂P.c.κ v ≤ .ofReal e * ∫⁻ u, φ u ∂P.c.κ v →
    δ v ≤ W * (3 * e * (∫⁻ u, φ u ∂P.c.κ v).toReal + beyond (lattice T.B F.1) v (depth P n v)) + d * depth P n v
  have each (h : P.Gates) (k : h.1.FactorsThrough f) {d} (l : ∑ X ∈ s, w X * dist (h • X) (g • X) ≤ d) : ∀ᵐ v, Bound (cellChangeSet T h.1) d v := by
    have t' := t.of_factors k
    filter_upwards [ae_integrable t.sat_lattice, locLen_lattice T t', f₃, s.eventually_all.2 fun X m =>
      (t.carries k).locLen_le t.sat_lattice (t.sheaf_iff k (bdl X m)) (t'.carries .rfl) t'.sat_lattice] with v i a fin b c
    grw [c, ENNReal.ofReal_le_iff_le_toReal (by finiteness)] at a
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal pe, ENNReal.toReal_ofNat] at a
    grw [← mul_le_mul_of_nonneg_right l (depth_nonneg n v), Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X m => ?_
    rw [mul_assoc (w X), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      grw [← mul_le_mul_of_nonneg_right (dist_val_le T _ _) (depth_nonneg n v)]
      linarith [b X m, locLen_sup_le t.sat_lattice i (t.bundle_smul₂ factors (bdl X m)) (t.bundle_smul₂ k (bdl X m)) (depth_nonneg (P := P) n v)]) (pw X)
  have finite : ((cellChangeSet T ·.1) '' {h : P.Gates | h.1.FactorsThrough f ∧ ∑ X ∈ s, w X * dist (h • X) (g • X) ≤ d}).Finite := by
    have := F.1.finite.to_subtype
    refine (finite_range fun (r : range f → range f → Prop) (u : Z) =>
      {z | T.B.ψ z ≠ 0 ∧ T.B.ψ (z * u) ≠ 0 ∧ r (rangeFactorization f z) (rangeFactorization f (z * u))}).subset ?_
    rintro _ ⟨h, k, rfl⟩
    exact ⟨fun a b => h.1 (rangeSplitting f a) ≠ h.1 (rangeSplitting f b), by simp only [fun z => k.1 (apply_rangeSplitting f (rangeFactorization f z))]; rfl⟩
  have key : ∀ᵐ v, δ v ≤ W * (3 * e * (∫⁻ u, φ u ∂P.c.κ v).toReal + beyond (lattice T.B F.1) v (depth P n v)) + d * depth P n v +
      D * ((P.c.κ v).real (Z.pos ⁻¹' {0}) * 6) := by
    filter_upwards [each 1 (fun _ _ _ => rfl) (d := D) (by simp [D]), f₀, Curve.isLocal (c := P.c),
      (finite.eventually_all (p := (Bound · d))).2 (forall_mem_image.2 fun h k => each h k.1 k.2)] with v a fin loc b
    have stab : ∀ᵐ u ∂P.c.κ v, u ∈ P.c.stab v := mem_of_superset Measure.support_mem_ae fun u m =>
      (eq_or_ne u 1).elim (· ▸ one_mem (P.c.stab v)) fun n => (loc.support n).1 m
    obtain k | ⟨γ, m, k⟩ := P.periods_gauss T.toGauss v
    · have : depth P n v ≤ (P.c.κ v).real (Z.pos ⁻¹' {0}) * 6 := mul_le_mul_of_nonneg_right (ENNReal.toReal_mono fin.ne (measure_mono_ae
        (stab.mono fun u m i => k u m (lt_trans i.1 (by linarith [Real.log_two_gt_d9]))))) (by norm_num)
      linarith [a (by simp [cellChangeSet]), mul_le_mul_of_nonneg_left this pD, mul_nonneg pd (depth_nonneg (P := P) n v)]
    obtain ⟨h, p, q, r⟩ := H γ m
    refine le_add_of_le_of_nonneg (b _ ⟨h, ⟨p, q⟩, rfl⟩ ?_) (by positivity)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (stab.mono fun u m => ?_)
    obtain z | ⟨z, y, y', -⟩ := (cellChangeSet T h.1 u).eq_empty_or_nonempty
    · simp [z]
    rw [show φ u = _ from indicator_of_mem (by have := abs_pos_le T y; have := abs_pos_le T y'; grind [Z.pos_mul]) _, ← ENNReal.ofReal_mul pe,
      mul_min_of_nonneg _ _ pe, ENNReal.ofReal_min, mul_one]
    refine le_min ?_ ((measure_mono fun z m => by exact ⟨m.1, m.2.1, mt (@p _ _) m.2.2⟩).trans ((volume_cellChangeSet T F u).trans_eq ?_))
    · obtain ⟨u, -, rfl⟩ := k u m ((mul_mem_cancel_left (targetProfileOn_ne_zero.1 y).1).1 (targetProfileOn_ne_zero.1 y').1)
      exact r u
    · congr 1; simp only [e]; field_simp
  have i (X : T.B.J) : Integrable fun v => w X * (locLen (sheaf (g • X).1 ⊔ lattice T.B F.1) v - locLen (sheaf X.1 ⊔ lattice T.B F.1) v) :=
    ((integrable_locLen _).sub (integrable_locLen _)).const_mul _
  have j₁ := ((i₃.const_mul (3 * e)).fun_add i₂).const_mul W
  have j₂ := j₁.fun_add (i₁.const_mul d)
  have j₃ := (i₀.mul_const 6).const_mul D
  have := integral_mono_ae (integrable_finsetSum s fun X _ => i X) (j₂.fun_add j₃) key
  rw [integral_add j₂ j₃, integral_add j₁ (i₁.const_mul d), integral_finsetSum s fun X _ => i X] at this
  simp only [integral_const_mul, integral_mul_const, integral_add (i₃.const_mul (3 * e)) i₂] at this
  rw [Finset.sum_congr rfl fun X m => by rw [(t.carries factors).ht_sub t.sat_lattice (t.sheaf_iff factors (bdl X m)) (hid_lattice_nonpos T F) (bdl X m)
    (t.bundle_smul₂ factors (bdl X m))]]
  grw [this, l₀, l₁, l₂, l₃]
  linarith [mul_le_mul_of_nonneg_left c₀ pD, mul_le_mul_of_nonneg_left c₁ (mul_nonneg pd log), mul_le_mul_of_nonneg_left c₂ (mul_nonneg (mul_nonneg pW pe) log)]

theorem step_le : ∃ C > 0, ∀ x ≥ 1, ∀ (g : P.Gates) (X : T.B.J), Fine 2 x g.1 → Bdl X.1 → ∀ η > 0,
    ht (g • X).1 - ht X.1 ≤ C * x * ((if dist X (g • X) ≤ η ^ 12 then 0 else dist X (g • X) / η ^ 3) + η * dist X (g • X) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, p, h⟩ := sum_le T
  refine ⟨25 * C, by positivity, fun x one g X F b η q => ?_⟩
  obtain e | e := eq_or_ne (g • X) X
  · rw [e, sub_self]; positivity
  obtain ⟨r, pos, e⟩ : ∃ r > 0, r ^ 12 = dist X (g • X) := ⟨_, Real.rpow_pos_of_pos (dist_pos.2 e.symm) _, Real.rpow_inv_natCast_pow dist_nonneg (by simp)⟩
  have l : r ≤ 1 := (pow_le_one_iff_of_nonneg pos.le (by simp)).1 (e.trans_le (dist_le_one ..))
  have k := h _ g.1 x (2 ^ x * 2 / r ^ 12) (r ^ 12) g {X} (fun _ => 1) F
    ((one_le_div (by positivity)).2 (by linarith [dist_le_one T X (g • X), Real.one_le_rpow one_le_two (zero_le_one.trans one)])) (by positivity) .rfl
    (by simp) (by simpa) fun _ _ => ⟨1, fun _ _ _ => rfl, by simp [e], by simp [cellChangeSet]⟩
  have log : Real.log (4 * (2 ^ x * 2 / r ^ 12)) ≤ 7 + x + 4 / r ^ 3 := by
    rw [show 4 * (2 ^ x * 2 / r ^ 12) = 8 * 2 ^ x * (r ^ 3)⁻¹ ^ 4 by ring, Real.log_mul, Real.log_mul, Real.log_pow, Real.log_rpow] <;> try positivity
    grw [Real.log_le_self (x := (r ^ 3)⁻¹) (by positivity), Real.log_le_sub_one_of_pos two_pos, Real.log_le_sub_one_of_pos (x := 8) (by norm_num)]
    exact le_of_eq (by push_cast; ring)
  simp only [Finset.sum_singleton, one_mul, ← e, show 2 ^ x * (2 / (2 ^ x * 2 / r ^ 12)) = r ^ 12 by field_simp] at k ⊢
  have split : r ^ 9 ≤ (if r ^ 12 ≤ η ^ 12 then 0 else r ^ 12 / η ^ 3) + η * (r ^ 12) ^ (2 / 3 : ℝ) := by
    rw [show (r ^ 12) ^ (2 / 3 : ℝ) = r ^ 8 by rw [← Real.rpow_natCast_mul pos.le]; norm_num]
    simp only [pow_le_pow_iff_left₀ pos.le q.le (n := 12) (by simp)]
    split_ifs with c
    · grw [← c]; linarith
    · exact le_add_of_le_of_nonneg ((le_div_iff₀ (by positivity)).2 (by grw [(not_le.1 c).le]; linarith)) (by positivity)
  grw [k, log, ← split, mul_comm 25, mul_assoc, mul_assoc]; gcongr
  rw [show r ^ 12 + (7 + x + 4 / r ^ 3) * (r ^ 12 + r ^ 12) = ((15 + 2 * x) * r ^ 3 + 8) * r ^ 9 by field_simp; ring, ← mul_assoc]
  gcongr; grw [l]; linarith

end FiniteCoverTheory.Cost.Locality
