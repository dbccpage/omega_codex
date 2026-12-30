import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.PrimeWeights
import Gln.GaussianModel.Foundations.Motives.Crossings.Strips

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver primesIn eventually_primesIn weight_pos prime_pos log_prime_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : FullCurve D Z)

def Splits (p : ℕ) : Prop := ∃ h : p.Prime, ⟨p, h⟩ ∈ C.good ∧ ∀ᵐ v ∂placesOver D ⟨p, h⟩, Z.phase (C.frob (⟨p, h⟩, v)) = 1

def Lies (S : Finset ℕ) (Y X : L.Sub Unit) (d : ℝ) : Prop := ∃ (s : Finset Nat.Primes) (Δ : Z → ℝ), Continuous Δ ∧ HasCompactSupport Δ ∧ 0 ≤ Δ ∧
  d ≤ ∑ p ∈ s, ∫ v, Δ (C.frob (p, v)) ∂placesOver D p ∧ ∀ p ∈ s, p ∈ C.good ∧ p.1 ∉ S ∧
    ∀ᵐ v ∂placesOver D p, 0 < Δ (C.frob (p, v)) → ReductionLE v (Δ (C.frob (p, v)) * D.ord p v) Y X

open Classical in
theorem share [Finite Z.ker] : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c * (window x).card ≤ {p ∈ window x | Splits C p}.card := by
  have o : IsOpen (Z.phase.ker : Set Z) := (FullCurveStrips.isClopen_phase 1).2
  have n := one_le_index o
  refine ⟨1 / 4 / Z.phase.ker.index / 2 ^ 8, by positivity, ?_⟩
  filter_upwards [le_weight C.equidistributed C.pos_frob C.measurable_frob o (ι := 1 / 2) (c := 1 / 4 / Z.phase.ker.index) (by norm_num)
    (by gcongr; norm_num), weight_le_share, eventually_primesIn C.eventually_good (1 / 2)] with x big ⟨_, le⟩ good
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (big.trans ?_) (by positivity)) (le _ le_rfl _)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p m => ?_
  split_ifs with h
  · exact mul_le_of_le_one_right (weight_pos p).le measureReal_le_one
  obtain ⟨g, k⟩ := C.one_class p (good p m)
  replace k := k.mono fun _ => Z.phase.map_isConj
  have : ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∉ Z.phase.ker := k.mono fun v c e =>
    h ⟨p.2, good p m, k.mono fun v' c' => isConj_one_right.1 (MonoidHom.mem_ker.1 e ▸ c.symm.trans c')⟩
  simp only [ae_iff, not_not] at this
  simp only [Measure.real, this, ENNReal.toReal_zero, mul_zero, le_rfl]

theorem eventually_notMem (S : Finset ℕ) : ∀ᶠ p in cofinite, p ∈ C.good ∧ p.1 ∉ S :=
  C.eventually_good.and (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually S.eventually_cofinite_notMem)

theorem generate (S : Finset ℕ) {Q : Nat.Primes → L.Place → Prop} (ae : ∀ p ∈ C.good, p.1 ∉ S → ∀ᵐ v ∂placesOver D p, Q p v) {f : Z → ℝ}
    (c : Continuous f) (h : ∀ p ∈ C.good, p.1 ∉ S → ∀ v, Q p v → ∀ z, f (z * C.frob (p, v)) = f z) (z) : f z = f 1 := by
  have most : ∀ᶠ ω in Integers.most D, ∀ z, f (z * C.frob ω) = f z := Integers.most_le_likely <| Integers.likely_of_ae <|
    (eventually_notMem C S).mono fun p k => (ae p k.1 k.2).mono (h p k.1 k.2)
  refine (isClosed_eq c continuous_const).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  have near (u : Z) := Arms.exists_near C.pos_frob C.equidistributed most Metric.isOpen_ball (Metric.mem_ball_self (x := u) (half_pos e))
  obtain ⟨t, ⟨ω, a, b⟩, ω', a', b'⟩ := ((near 1).and (near z)).exists
  refine ⟨(C.frob ω)⁻¹ * C.frob ω', (a' _).trans (by simpa using (a (C.frob ω)⁻¹).symm), ?_⟩
  have := Z.dist_mul_mul_le 1⁻¹ z (Z.real (-t) * C.frob ω)⁻¹ (Z.real (-t) * C.frob ω')
  rw [dist_inv_inv, inv_one, one_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  linarith [Metric.mem_ball'.1 b, Metric.mem_ball'.1 b']

theorem far [Finite Z.ker] (S : Finset ℕ) {ψ : Z → ℝ} (o : IsOpenProfile ψ) (m : mass ψ < 1) {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ (h ξ ι : ℝ) (g), 0 ≤ h → h ≤ δ → ι ≤ δ → δ⁻¹ ≤ ξ →
      Lies C S (C.K 1 ψ) (C.K 1 (stripOf h ξ ι g)) ((mass ψ - ε) * Real.exp ξ) := by
  obtain ⟨φ, w, big, -⟩ := o.exists_within e
  have c := w.2
  have k := w.isOpen.compact
  have fits : ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ z ∈ tsupport φ, x.2 + φ z ≤ ψ (Z.real x.1 * z) := by
    refine k.eventually_forall_of_forall_eventually fun z m => ?_
    obtain ⟨a, l, l'⟩ := exists_between (w.3 z m)
    have s : Tendsto (fun x : (ℝ × ℝ) × Z => Z.real x.1.1 * x.2) (𝓝 (0, z)) (𝓝 z) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have t : Tendsto (fun x : (ℝ × ℝ) × Z => x.1.2 + φ x.2) (𝓝 (0, z)) (𝓝 (φ z)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [s.eventually (o.2 z a l'), t.eventually_le_const l] with x s t using t.trans s.le
  obtain ⟨δ, d, fits⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 fits
  obtain ⟨R, bound⟩ := k.isCompact.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  have sum (g : Z.ker) := (tendsto_sum C.equidistributed C.pos_frob (f := fun y => φ (g * y⁻¹)) (a := -R) (ι := 2 * R + 1) (by fun_prop) fun y n => by
    have := abs_le.1 (bound _ (subset_tsupport _ n))
    rw [Z.pos_mul, Z.pos_inv, Z.mem_ker.1 g.2] at this
    grind).eventually_const_le (big.trans_eq (by rw [integral_inv_eq_self fun y => φ (g * y), integral_mul_left_eq_self, mass]))
  obtain ⟨ξ₀, large⟩ := eventually_atTop.1 ((eventually_all.2 sum).and
    ((tendsto_atTop_add_const_right _ (-R) tendsto_id).eventually (eventually_primesIn (eventually_notMem C S) (2 * R + 1))))
  refine ⟨min δ (max ξ₀ 1)⁻¹, by positivity, fun h ξ ι g n thin short high => ?_⟩
  obtain ⟨sum, good⟩ := large ξ ((le_max_left _ 1).trans ((le_inv_of_le_inv₀ (by positivity) (min_le_right δ _)).trans high))
  let Δ y := Real.exp ξ * φ (g * (Z.real (-ξ) * y)⁻¹) * |Z.pos y| * (Z.exp y)⁻¹
  have eq (p v) : Δ (C.frob (p, v)) = Real.exp ξ * φ (g * (Z.real (-ξ) * C.frob (p, v))⁻¹) * Real.log p / p := by
    simp only [Δ, Flow.exp, C.pos_frob, abs_of_pos (log_prime_pos p), Real.exp_log (prime_pos p), div_eq_mul_inv]
  refine ⟨primesIn (2 * R + 1) (ξ + -R), Δ, .mul (by fun_prop) (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne'),
    (k.comp_homeomorph (((Homeomorph.mulLeft (Z.real (-ξ))).trans (.inv Z)).trans (.mulLeft g.1))).mul_left.mul_right.mul_right,
    fun y => mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (w.isOpen.1 _)) (abs_nonneg _)) (inv_pos.2 (Z.exp_pos y)).le, ?_,
    fun p mem => ⟨(good p mem).1, (good p mem).2, (C.crossing_all p (good p mem).1).mono fun v cross deep => ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_right (sum g) (Real.exp_nonneg ξ)).trans_eq ?_
    simp only [eq, integral_div, integral_mul_const, integral_const_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq] at deep ⊢
  set y := g * (Z.real (-ξ) * C.frob (p, v))⁻¹ with hy
  have pos : 0 < φ y := (w.isOpen.1 y).lt_of_ne' fun e => by simp [e] at deep
  refine cross 1 _ _ o (FullCurveStrips.isOpen_strip n) (by simpa) _ (by positivity) fun z s => ?_
  obtain ⟨⟨a, b⟩, ph⟩ := FullCurveStrips.strip_pos s
  have : z * (C.frob (p, v))⁻¹ = Z.real (Z.pos z - ξ) * y := by
    rw [hy, mul_inv_rev, ← Z.real_neg, neg_neg, ← mul_assoc g.1, ← Z.real_comm ξ, ← mul_assoc, ← Z.real_add, sub_add_cancel, ← mul_assoc, ← ph,
      Z.real_mul_phase]
  rw [this]
  refine le_trans (add_le_add (indicator_le_self' (fun _ _ => n) z) ?_) (@fits (Z.pos z - ξ, h) ?_ y (subset_tsupport _ pos.ne'))
  · rw [div_le_iff₀' (Z.exp_pos z), Flow.exp]; gcongr
  · simp only [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs, abs_le, le_min_iff] at thin short ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [thin.1, short.1]

end FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
