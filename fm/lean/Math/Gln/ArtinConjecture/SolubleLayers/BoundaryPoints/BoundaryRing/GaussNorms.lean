import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P P.Disc IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime] {C σ A ι : Type} [NormedField C] [CommRing A]

theorem norm_le_of_mem_span [IsUltrametricDist C] (j : A →+* C) (hj : ∀ a, ‖j a‖ ≤ 1) {S : Set A} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ S, ‖j a‖ ≤ r) {a : A} (ha : a ∈ Ideal.span S) : ‖j a‖ ≤ r := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simpa
  | add _ _ _ _ a b => rw [map_add]; exact (norm_add_le_max _ _).trans (max_le a b)
  | smul c _ _ a => simpa using norm_mul_le_of_le (hj c) a

variable (C) in
theorem exists_finset [IsUltrametricDist C] [IsNoetherianRing A] [Nonempty ι] (a : ι → A) :
    ∃ s : Finset ι, ∀ j : A →+* C, (∀ a, ‖j a‖ ≤ 1) → ∃ i ∈ s, ∀ k, ‖j (a k)‖ ≤ ‖j (a i)‖ := by
  classical
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (a '' .univ)).1 (IsNoetherian.noetherian _)
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 hs
  obtain ⟨o⟩ := ‹Nonempty ι›
  refine ⟨insert o s, fun j hj => ?_⟩
  obtain ⟨i, hi, h⟩ := (insert o s).exists_max_image (fun i => ‖j (a i)‖) (by simp)
  exact ⟨i, hi, fun k => norm_le_of_mem_span j hj (norm_nonneg _)
    (Finset.forall_mem_image.2 fun k hk => h k (Finset.mem_insert_of_mem hk)) (e.le (Submodule.subset_span ⟨k, trivial, rfl⟩))⟩

theorem exists_max [IsUltrametricDist C] [IsNoetherianRing A] [Nonempty ι] (j : A →+* C) (hj : ∀ a, ‖j a‖ ≤ 1) (a : ι → A) :
    ∃ i, ∀ k, ‖j (a k)‖ ≤ ‖j (a i)‖ := let ⟨_, h⟩ := exists_finset C a; (h j hj).imp fun _ h => h.2

theorem isPrimitiveRoot_ζ (z : Roots p) (n : ℕ) : IsPrimitiveRoot (z.ζ n) (p ^ n) := by
  have h (l : ℕ) : z.ζ n ^ l = 1 ↔ p ^ n ∣ l := by
    rw [Roots.ζ, ← Units.val_pow_eq_pow_val, Units.val_eq_one, ← map_pow, ← ofAdd_nsmul, z.ker, nsmul_eq_mul, mul_one_div, norm_div,
      div_le_one (norm_pos_iff.2 (by simp [hp.out.ne_zero])), Padic.norm_p_pow, ← Int.cast_natCast l, Padic.norm_int_le_pow_iff_dvd]
    norm_cast
  exact ⟨(h _).2 dvd_rfl, fun l => (h l).1⟩

theorem norm_ζ_pow (z : Roots p) (n : ℕ) : ‖z.ζ (n + 1) - 1‖ ^ (p ^ n * (p - 1)) = (p : ℝ)⁻¹ := by
  have hζ := isPrimitiveRoot_ζ z (n + 1)
  have le {a b : PadicAlgCl p} (ha : IsPrimitiveRoot a (p ^ (n + 1))) (hb : IsPrimitiveRoot b (p ^ (n + 1))) : ‖b - 1‖ ≤ ‖a - 1‖ := by
    obtain ⟨k, -, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_sum_le_of_forall_le_of_nonneg zero_le_one (by
      simp [(ha.isOfFinOrder (NeZero.ne _)).norm_eq_one]))
  rw [← norm_p, ← Polynomial.eval_one_cyclotomic_prime_pow (R := PadicAlgCl p) (p := p) n,
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod, norm_prod,
    ← Nat.totient_prime_pow_succ hp.out, ← hζ.card_primitiveRoots]
  refine (Finset.prod_eq_pow_card fun a ha => ?_).symm
  have ha := isPrimitiveRoot_of_mem_primitiveRoots ha
  simpa [norm_sub_rev 1 a] using (le hζ ha).antisymm (le ha hζ)

variable [Fintype σ] {ξ : ℕ → Chars p σ}

theorem coord_θ (z : Roots p) (k : σ → ℕ) (s) : coord (z.θ (fun s => 1 / (p : ℚ_[p]) ^ k s) 0) s = z.ζ (k s) - 1 := by
  classical
  refine congrArg (fun a : ℚ_[p] => (z.e (.ofAdd a)).1 - 1) (?_ : (∑ t, _) / _ = _)
  rw [Fintype.sum_eq_single s (by simp +contextual)]
  simp

theorem isSteep_of (z : Roots p) {k : σ → ℕ} (hk : Function.Injective k) (d : ℕ)
    (hξ : ∀ i s, coord (ξ i) s = z.ζ (i * (k s + 1) + d) - 1) : IsSteep ξ := by
  classical
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p2 : (p : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ n, ‖z.ζ (n + 1) - 1‖ = Real.exp (c * (p : ℝ)⁻¹ ^ n) := by
    refine ⟨-Real.log p / (p - 1), div_ne_zero (neg_ne_zero.2 (Real.log_pos p1).ne') p2, fun n => ?_⟩
    rw [← pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le (n := p ^ n * (p - 1))
      (mul_ne_zero (NeZero.ne _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)), norm_ζ_pow, ← Real.exp_nat_mul]
    refine (Real.exp_log (by positivity)).symm.trans (congrArg _ ?_)
    rw [Real.log_inv, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pred hp.out.pos]
    field_simp
  have q1 := inv_lt_one_of_one_lt₀ p1
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ᶠ i in atTop, ∀ s, ‖coord (ξ i) s‖ = Real.exp (c * ((p : ℝ)⁻¹ ^ i) ^ (k s + 1)) := by
    refine ⟨c * p * (p : ℝ)⁻¹ ^ d, by positivity, (eventually_gt_atTop 0).mono fun i hi s => ?_⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (n := i * (k s + 1) + d) (by positivity)
    rw [hξ, mul_assoc, ← pow_mul, ← pow_add, add_comm d, hn, hc, pow_succ', mul_assoc, mul_inv_cancel_left₀ (by positivity)]
  refine ⟨fun s => .congr' (hc.mono fun _ h => (h s).symm) ?_, fun m m' h => ?_⟩
  · simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) q1).pow (k s + 1)).const_mul c).rexp
  have hP : ∑ s, Polynomial.monomial (k s + 1) ((m s - m' s) * c) ≠ 0 := fun e => h (funext fun s => by
    simpa [Polynomial.coeff_monomial, hk.eq_iff, c0, sub_eq_zero] using congrArg (·.coeff (k s + 1)) e)
  rw [← Nat.cofinite_eq_atTop] at hc ⊢
  filter_upwards [(pow_right_injective₀ (by positivity) q1.ne).tendsto_cofinite.eventually
    (Polynomial.finite_setOf_isRoot hP).eventually_cofinite_notMem, hc] with i hi hc
  simpa [hc, ← Real.exp_nat_mul, ← Real.exp_sum, Polynomial.eval_finsetSum, sub_mul, sub_eq_zero, mul_assoc] using hi

theorem coord_xi (z : Roots p) (k : σ → ℕ) (i s) : coord (xi z k i) s = z.ζ (i * (k s + 1) + 1) - 1 := coord_θ z _ s

theorem isSteep_xi (z : Roots p) {k : σ → ℕ} (hk : Function.Injective k) : IsSteep (xi z k) := isSteep_of z hk 1 (coord_xi z k)

theorem IsSteep.mul (h : IsSteep ξ) (χ : Chars p σ) : IsSteep fun i => χ * ξ i := by
  have e (s) : ∀ᶠ i in atTop, ‖coord (ξ i) s‖ = ‖coord (χ * ξ i) s‖ :=
    ((h.tendsto s).eventually_const_lt (coord_lt χ s)).mono fun i hi => by
      rw [coord_mul, add_comm, norm_add_of_lt] <;> simp [norm_one_add_coord, hi]
  exact ⟨fun s => (h.tendsto s).congr' (e s), fun m m' hm => ((h.ne m m' hm).and (eventually_all.2 e)).mono
    fun i hi => by simpa only [hi.2] using hi.1⟩

variable [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C]

theorem IsSteep.tendsto_ev (h : IsSteep ξ) {K : Type} [NormedField K] [IsUltrametricDist K] [IsNoetherianRing A] (j : A →+* K)
    (hj : ∀ a, ‖j a‖ ≤ 1) {a : MvPowerSeries σ C} (ha : ∀ m, ∃ b, ‖j b‖ = ‖a.coeff m‖) :
    ∃ m, (∀ m', ‖a.coeff m'‖ ≤ ‖a.coeff m‖) ∧ Tendsto (fun i => ‖ev a (ξ i)‖) atTop (𝓝 ‖a.coeff m‖) := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  choose b hb using ha
  obtain ⟨o, hM⟩ := exists_max j hj b
  simp only [hb] at hM
  refine ⟨o, hM, ?_⟩
  generalize ho : ‖a.coeff o‖ = r at hM
  rcases (ho ▸ norm_nonneg _ : 0 ≤ r).eq_or_lt with rfl | r0
  · exact tendsto_const_nhds.congr fun i => (norm_nonneg _).antisymm (norm_ev_le hM _)
  obtain ⟨r', hr, gap⟩ : ∃ r' < r, ∀ m, ‖a.coeff m‖ < r → ‖a.coeff m‖ ≤ r' := by
    obtain ⟨m, h⟩ := exists_max j hj fun m => if ‖a.coeff m‖ < r then b m else 0
    refine ⟨_, ?_, fun k hk => le_trans (by rw [if_pos hk, hb]) (h k)⟩
    split_ifs with e <;> simp [hb, e, r0]
  let S := {m | Minimal (fun m => ‖a.coeff m‖ = r) m}
  have fin : S.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)
  have min (m) (h : ‖a.coeff m‖ = r) : ∃ k ≤ m, k ∈ S := exists_minimal_le_of_wellFoundedLT (fun m => ‖a.coeff m‖ = r) m h
  have lim (m) : Tendsto (fun i => r * wt (ξ i) m) atTop (𝓝 r) := by
    simpa [wt] using (tendsto_finsetProd .univ fun s _ => (h.tendsto s).pow (m s)).const_mul r
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => .of_forall fun i => (norm_ev_le hM _).trans_lt hc⟩
  filter_upwards [fin.eventually_all.2 fun m _ => (lim m).eventually_const_lt (max_lt hc (max_lt hr r0)),
    fin.eventually_all.2 fun m _ => fin.eventually_all.2 fun k _ => eventually_imp_distrib_left.2 (h.ne m k),
    eventually_all.2 fun s => (h.tendsto s).eventually_const_lt one_pos] with i h1 h2 h3
  obtain ⟨m, hm, mx⟩ := S.exists_max_image (wt (ξ i) ·) fin ((min o ho).imp fun _ h => h.2)
  have h1 := h1 m hm
  have H := norm_hasSum_eq (hasSum_ev ⟨r, hM⟩ (ξ i)) m
  simp only [max_lt_iff, norm_mul, norm_mon, show ‖a.coeff m‖ = r from hm.1] at h1 H
  refine h1.1.trans_eq (H h1.2.2 fun k hk => ?_).symm
  rcases (hM k).lt_or_eq with e | e
  · exact ((mul_le_of_le_one_right (norm_nonneg _) (wt_le_one _ _)).trans (gap k e)).trans_lt h1.2.1
  obtain ⟨n, le, hn⟩ := min k e
  rw [e]
  refine mul_lt_mul_of_pos_left ?_ r0
  rcases eq_or_ne n m with rfl | ne
  · obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 hk
    exact Finset.prod_lt_prod₀ (fun s _ => pow_pos (h3 s) _) (fun s _ => pow_le_pow_of_le_one (h3 s).le (coord_lt _ s).le (le s))
      ⟨s, by simp, pow_lt_pow_right_of_lt_one₀ (h3 s) (coord_lt _ s) ((le s).lt_of_ne' hs)⟩
  · exact (wt_anti _ le).trans_lt ((mx n hn).lt_of_ne (h2 n hn m hm (DFunLike.coe_injective.ne ne)))

theorem IsSteep.tendsto_map (h : IsSteep ξ) [IsNoetherianRing A] (j : A →+* C) (hj : ∀ a, ‖j a‖ ≤ 1) (a : MvPowerSeries σ A) :
    ∃ m, (∀ m', ‖j (a.coeff m')‖ ≤ ‖j (a.coeff m)‖) ∧ Tendsto (fun i => ‖ev (a.map j) (ξ i)‖) atTop (𝓝 ‖j (a.coeff m)‖) :=
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  h.tendsto_ev j hj (a := a.map j) fun _ => ⟨_, rfl⟩

theorem gauss_ev {a : MvPowerSeries σ C} {m} (h : ∀ m', ‖a.coeff m'‖ ≤ ‖a.coeff m‖) : gauss (ev a : Chars p σ → C) = ‖a.coeff m‖ :=
  (ciSup_le (norm_ev_le h)).antisymm (norm_coeff_le ⟨_, h⟩ (le_ciSup ⟨_, Set.forall_mem_range.2 (norm_ev_le h)⟩) m)

theorem mahler_eq (m : σ →₀ ℕ) (g : Multiplicative (σ → ℤ_[p])) :
    mahler m g = ∏ s, algebraMap ℚ_[p] _ ((Ring.choose (g.toAdd s) (m s) : ℤ_[p]) : ℚ_[p]) := by
  rw [mahler, Finsupp.prod_fintype _ _ (by simp)]
  exact map_prod ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom) _ _

theorem continuous_mahler (m : σ →₀ ℕ) : Continuous (mahler (p := p) m) := by
  rw [funext (mahler_eq m)]
  exact continuous_finsetProd _ fun s _ => (continuous_algebraMap _ _).comp (continuous_subtype_val.comp
    ((PadicInt.continuous_choose _).comp ((continuous_apply s).comp continuous_toAdd)))

theorem norm_mahler (m : σ →₀ ℕ) (g) : ‖mahler (p := p) m g‖ ≤ 1 := (norm_algebraMap' _ _).trans_le (PadicInt.norm_le_one _)

theorem norm_char (χ : Chars p σ) (g) : ‖(χ g).1‖ = 1 :=
  dense_ofNat.induction_on g (isClosed_eq (by fun_prop) continuous_const) (by simp [apply_ofNat, norm_one_add_coord])

variable {μ : (Multiplicative (σ → ℤ_[p]) → PadicAlgCl p) →ₗ[PadicAlgCl p] C}

variable (μ) in
noncomputable def series : MvPowerSeries σ C := fun m => μ (mahler m)

theorem IsMeasure.norm_coeff (h : IsMeasure μ) (m) : ‖(series μ).coeff m‖ ≤ 1 := h _ (continuous_mahler m) 1 (norm_mahler m)

variable (C) in
theorem hasSum_mahler (χ : Chars p σ) (n : σ → ℕ) :
    HasSum (fun m => algebraMap _ C (mahler m (ofNat (p := p) n)) * mon C χ m) (algebraMap _ C (χ (ofNat n)).1) := by
  obtain ⟨a, ha⟩ : ∃ a : MvPowerSeries σ C, ∀ m, a.coeff m = algebraMap _ C (mahler m (ofNat (p := p) n)) :=
    ⟨fun m => algebraMap _ C (mahler m (ofNat (p := p) n)), fun _ => rfl⟩
  have := hasSum_ev (a := a) ⟨1, fun m => by rw [ha, norm_algebraMap']; exact norm_mahler m _⟩ χ
  rw [ev_binom n 1 1 fun m => by simp [ha, mahler_eq, ofNat, Ring.choose_natCast]] at this
  simpa [apply_ofNat, ha] using this

omit [CompleteSpace C] in
theorem norm_tail_le [IsUltrametricDist C] {f : ι → C} {x : C} (h : HasSum f x) (u : Finset ι) {r : ℝ} (h0 : 0 ≤ r)
    (hr : ∀ i ∉ u, ‖f i‖ ≤ r) : ‖x - ∑ i ∈ u, f i‖ ≤ r := by
  have := (Finset.hasSum_iff_compl (f := f) (a := x) u).1 h
  exact norm_hasSum_le this h0 fun i => hr i.1 i.2

theorem IsMeasure.ev_series (h : IsMeasure μ) (χ : Chars p σ) : ev (series μ) χ = μ fun g => χ g := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  refine (hasSum_ev ⟨1, h.norm_coeff⟩ χ).unique (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_)
  have fin := eventually_cofinite.1 ((summable_wt χ).tendsto_cofinite_zero.eventually_le_const hε)
  refine (eventually_ge_atTop fin.toFinset).mono fun u hu => ?_
  have hm (m) : algebraMap _ C (mon (PadicAlgCl p) χ m) = mon C χ m := by simp [mon]
  have hc : Continuous ((fun g => (χ g).1) - ∑ m ∈ u, mon (PadicAlgCl p) χ m • mahler (p := p) m) := by
    rw [Finset.sum_fn]
    exact .sub (by fun_prop) (continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_mahler m))
  have := h _ hc ε fun g => by
    refine isClosed_property dense_ofNat (isClosed_le hc.norm (continuous_const (y := ε))) (fun n => ?_) g
    have := norm_tail_le (hasSum_mahler C χ n) u hε.le fun m hm => by
      rw [norm_mul, norm_algebraMap', norm_mon]
      exact (mul_le_of_le_one_left (wt_nonneg _ _) (norm_mahler _ _)).trans (not_not.1 fun h => hm (hu (fin.mem_toFinset.2 h)))
    rw [← norm_algebraMap' C]
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul, hm,
      mul_comm (mon C χ _)] using this
  simp only [map_sub, map_sum, map_smul] at this
  simp only [Algebra.smul_def, hm, mul_comm (mon C χ _)] at this
  exact mem_closedBall_iff_norm'.2 this

theorem IsMeasure.mul (h : IsMeasure μ) {φ} (hc : Continuous φ) (h1 : ∀ g, ‖φ g‖ ≤ 1) :
    IsMeasure (μ ∘ₗ LinearMap.mulLeft (PadicAlgCl p) φ) :=
  fun _ hψ r hr => h _ (hc.mul hψ) r fun g => (norm_mul_le_of_le (h1 g) (hr g)).trans (one_mul r).le

theorem IsMeasure.norm_le (h : IsMeasure μ) {r : ℝ} (hr : ∀ χ : Chars p σ, ‖μ fun g => χ g‖ ≤ r) (χ : Chars p σ) (m) :
    ‖μ fun g => χ g * mahler m g‖ ≤ r :=
  have h' := h.mul (φ := fun g => χ g) (by fun_prop) fun g => (norm_char χ g).le
  norm_coeff_le ⟨1, h'.norm_coeff⟩ (fun ξ => by rw [h'.ev_series]; exact hr (χ * ξ)) m

end ArtinSoluble.D.BoundaryPointRing
