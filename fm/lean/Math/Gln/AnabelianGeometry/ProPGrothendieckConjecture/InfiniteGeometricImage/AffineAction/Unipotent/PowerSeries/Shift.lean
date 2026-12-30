import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.TopologicalNilpotence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.PolynomialFunctionOperators

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Finset ProPGrothendieck.SO.P Filter Topology Matrix
open scoped Classical PowerSeries.WithPiTopology
attribute [local instance 2000] tR
theorem dvd_sum_range_sub_sum_range {R : Type} [CommRing R] {a : ℕ → R} {v : R} {i j : ℕ} (l : i ≤ j) (h : ∀ m ≥ i, v ∣ a m) : v ∣ ∑ m ∈ range j, a m - ∑ m ∈ range i, a m := sum_Ico_eq_sub a l ▸ dvd_sum fun m o => h m (mem_Ico.1 o).1
theorem gc_z {S : Type} [CommRing S] {f g : S⟦X⟧} (h : ∀ j, X ^ j ∣ f - g) : f = g := sub_eq_zero.1 (PowerSeries.ext fun j => X_pow_dvd_iff.1 (h (j + 1)) j j.lt_succ_self)
section
variable {k : Type} [Field k]
theorem gc_x {f : PolynomialPowerSeries k⟦X⟧} {m} : X ^ m ∣ f ↔ ∀ i n, ∀ j < m, cf i n j f = 0 := X_pow_dvd_iff.trans ⟨fun h i n j l => by simp [cf, h j l], fun h j l => Polynomial.ext fun n => PowerSeries.ext fun i => h i n j l⟩
theorem X_pow_succ_dvd_of_X_pow_dvd {f : PolynomialPowerSeries k⟦X⟧} {m} (h : X ^ m ∣ f) : X ^ (m + 1) ∣ aw f := gc_x.2 fun i n j l => by
  cases j; exacts [(cf_aw i n 0).2, (cf_aw ..).1.trans (mul_eq_zero_of_right _ (gc_x.1 h _ _ _ (by omega)))]
theorem gc_w : aw (X : PolynomialPowerSeries k⟦X⟧) = 0 := polynomialPowerSeries_ext_cf fun i n e => by
  cases e
  · rw [(cf_aw i n 0).2]; simp [cf]
  · rw [(cf_aw ..).1]; simp only [cf, coeff_X]; split_ifs <;> simp [Polynomial.coeff_one, apply_ite (coeff _), coeff_one]
def IsVariableShift (s : k) (σ : PolynomialPowerSeries k⟦X⟧ →+* PolynomialPowerSeries k⟦X⟧) : Prop := ∀ j f, X ^ j ∣ σ f - ∑ m ∈ range j, (s ^ m / m.factorial) • (aw ^ m) f
theorem exists_isVariableShift [CharZero k] (s : k) : ∃ σ, IsVariableShift s σ := by
  have d (m) (f : PolynomialPowerSeries k⟦X⟧) : X ^ m ∣ (s ^ m / m.factorial) • (aw ^ m) f := Algebra.smul_def (s ^ m / m.factorial) ((aw ^ m) f) ▸ .mul_left (show X ^ m ∣ (aw ^ m) f from m.rec (by simp) fun m I => by rw [pow_succ' aw]; exact X_pow_succ_dvd_of_X_pow_dvd I) _
  have t {i j} (l : i ≤ j) (f) := dvd_sum_range_sub_sum_range l fun m o => (pow_dvd_pow X o).trans (d m f)
  obtain ⟨σ, h⟩ : ∃ σ : PolynomialPowerSeries k⟦X⟧ → PolynomialPowerSeries k⟦X⟧, ∀ j f, X ^ j ∣ σ f - ∑ m ∈ range j, (s ^ m / m.factorial) • (aw ^ m) f := ⟨fun f => mk fun j => coeff j (∑ m ∈ range (j + 1), (s ^ m / m.factorial) • (aw ^ m) f), fun j f => X_pow_dvd_iff.2 fun i l => by
    rw [map_sub, coeff_mk, ← map_sub]; exact X_pow_dvd_iff.1 (dvd_sub_comm.1 (t l f)) i i.lt_succ_self⟩
  have lb (f g : PolynomialPowerSeries k⟦X⟧) (m) : (aw ^ m) (f * g) = ∑ i ∈ HasAntidiagonal.antidiagonal m, m.choose i.1 • ((aw ^ i.1) f * (aw ^ i.2) g) := m.rec (by simp) fun m I => by
    rw [pow_succ', Module.End.mul_apply, I, sum_antidiagonal_choose_succ_nsmul (fun i j => (aw ^ i) f * (aw ^ j) g), map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i o => by rw [map_nsmul, aw_mul, Nat.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 o).symm, pow_succ', pow_succ', smul_add, add_comm]; rfl
  refine ⟨.mk' ⟨⟨σ, gc_z fun j => (pow_dvd_pow X j.le_succ).trans (by simpa [sum_range_succ', pow_succ aw, show aw (1 : PolynomialPowerSeries k⟦X⟧) = 0 by simpa using aw_mul (1 : PolynomialPowerSeries k⟦X⟧) 1] using h (j + 1) 1)⟩, fun f g => gc_z fun j => ?_⟩ fun f g => gc_z fun j => by
    convert ((h j (f + g)).sub (h j f)).sub (h j g) using 1; simp [sum_add_distrib]; ring, h⟩
  have e : ∑ m ∈ range j, (s ^ m / m.factorial) • (aw ^ m) (f * g) = ∑ a ∈ range j, ∑ b ∈ range (j - a), (s ^ a / a.factorial) • (aw ^ a) f * (s ^ b / b.factorial) • (aw ^ b) g := by
    rw [← sum_range_diag_flip]
    refine sum_congr rfl fun m _ => ?_
    rw [lb, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
    refine sum_congr rfl fun i o => ?_
    rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.cast_choose k (mem_range_succ_iff.1 o), ← pow_mul_pow_sub s (mem_range_succ_iff.1 o)]
    have : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    congr 1; field_simp
  have := dvd_sum fun a (o : a ∈ range j) => (pow_mul_pow_sub X (mem_range.1 o).le).symm.dvd.trans (mul_dvd_mul (d a f) (t (j.sub_le a) g))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_sum (range (j - _)), ← e] at this
  convert (((h j (f * g)).sub this).sub ((h j f).mul_right (σ g))).sub ((h j g).mul_left (∑ m ∈ range j, (s ^ m / m.factorial) • (aw ^ m) f)) using 1
  change σ _ - σ f * σ g = _; ring
variable {Y : Type} {s : k} {σ} (h : IsVariableShift s σ)
include h
theorem shift_comp_mem_of_isAdicallyClosed {W : Submodule k (Y → PolynomialPowerSeries k⟦X⟧)} (c : IsAdicallyClosed (W : Set (Y → PolynomialPowerSeries k⟦X⟧))) (a : ∀ x ∈ W, aw ∘ x ∈ W) {x} (m : x ∈ W) : σ ∘ x ∈ W := c _ fun n => ⟨∑ m ∈ range n, (s ^ m / m.factorial) • (aw ^ m) ∘ x,
  sum_mem fun i _ => W.smul_mem _ (show ⇑(aw ^ i) ∘ x ∈ W from i.rec m fun i I => by rw [pow_succ']; exact a _ I), fun y => by simpa using h n (x y)⟩
theorem gc_s1 (f) : X ∣ σ f - f := by simpa using h 1 f
theorem shift_commute_and_fix_X (f) : σ (aw f) = aw (σ f) ∧ σ X = X := ⟨gc_z fun j => by
  convert (h j (aw f)).sub ((pow_dvd_pow X j.le_succ).trans (X_pow_succ_dvd_of_X_pow_dvd (h j f))) using 1
  simp only [map_sub, map_sum, map_smul, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']; ring, gc_z fun j => (pow_dvd_pow X j.le_succ).trans (by simpa [sum_range_succ', pow_succ aw, gc_w] using h (j + 1) X)⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {Y : Type} (t : Y → Y)
abbrev cc {k : Type} [Field k] : k⟦X⟧ →+* PolynomialPowerSeries k⟦X⟧ := C.comp Polynomial.C
abbrev tu : Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧) := LinearMap.funLeft _ _ t
abbrev nn (l : ℂ_[p]⟦X⟧) : Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧) := tu t - cc l • 1
def IsLogarithmLimitOn (c c' : Y → PolynomialPowerSeries ℂ_[p]⟦X⟧) : Prop := ∀ y, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • ((tu t ^ p ^ i) c y - c y)) atTop (𝓝 (c' y))
variable {t}
theorem tendsto_inv_prime_pow_mul_choose (n i : ℕ) : Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * (n * p ^ j).choose (i + 1)) atTop (nhds (n * ((-1) ^ i / (i + 1)))) := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  induction i with
  | zero => exact tendsto_const_nhds.congr fun j => by simp; field_simp
  | succ i ih =>
    have a := Nat.cast_add_one_ne_zero (R := ℂ_[p]) i
    have b := Nat.cast_add_one_ne_zero (R := ℂ_[p]) (i + 1)
    have := (ih.mul (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1)).const_mul (n : ℂ_[p])).sub_const (i + 1))).div_const ((i + 1 : ℕ) + 1)
    convert this using 2 with j
    · rw [eq_div_iff b, mul_assoc, mul_assoc, ← Nat.cast_add_one, ← Nat.cast_mul, Nat.choose_succ_right_eq]
      rcases le_or_gt (i + 1) (n * p ^ j) with l | l
      · push_cast [l]; rfl
      · simp [Nat.choose_eq_zero_of_lt l]
    · field_simp; ring
theorem gc_L {l : ℂ_[p]⟦X⟧} (o : ∃ c ≠ 0, ∃ c', IsLogarithmLimitOn t c c' ∧ ∀ n, ∀ᶠ K : ℕ in atTop, ∀ y, X ^ n ∣ (nn t l ^ K) c y) : ∃ L, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (l ^ p ^ i - 1)) atTop (𝓝 L) := by
    obtain ⟨c, c0, c', h, g⟩ := o
    obtain ⟨j, n, y, o⟩ : ∃ j n y, (coeff j (c y)).coeff n ≠ 0 := by_contra fun u => c0 (funext fun y => PowerSeries.ext fun j => Polynomial.ext fun n => by_contra fun w => u ⟨j, n, y, w⟩)
    replace g := (g (j + 1)).exists
    obtain ⟨K, g⟩ := g
    clear c0
    replace g : ∀ y, (coeff j (((nn t l) ^ K) c y)).coeff n = 0 := fun y => by rw [X_pow_dvd_iff.1 (g y) j j.lt_succ_self]; rfl
    induction K generalizing c c' y with
    | zero => exact (o (g y)).elim
    | succ K I =>
      by_cases u : ∃ y, (coeff j ((nn t l) c y)).coeff n ≠ 0
      · refine u.elim fun y u => I _ ((nn t l) c') (fun y => ((h (t y)).sub ((h y).const_mul (cc l))).congr fun i => ?_) y u (by rwa [pow_succ] at g)
        rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← pow_succ, pow_succ']
        simp only [Algebra.smul_def (_ : ℂ_[p]), Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply, Module.End.one_apply, LinearMap.funLeft_apply]; ring
      have e (m : ℕ) : ∀ y, (coeff j ((tu t ^ m) c y)).coeff n = l ^ m * (coeff j (c y)).coeff n := m.rec (by simp) fun m I y => by
        rw [pow_succ', pow_succ, mul_assoc]
        exact (I (t y)).trans (congrArg _ (by simpa [sub_eq_zero] using not_exists.1 u y))
      obtain ⟨w, hw⟩ := isUnit_divided_by_X_pow_order o
      have : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (l ^ p ^ i - 1) * (coeff j (c y)).coeff n) atTop (𝓝 ((coeff j (c' y)).coeff n)) := (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun a => (tendsto_iff_tendsto_cf.1 (h y) a n j).congr fun i => by
        rw [polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, cf, e, smul_mul_assoc, sub_mul, one_mul]; rfl
      refine ⟨mk fun a => coeff (a + ((coeff j (c y)).coeff n).order.toNat) ((coeff j (c' y)).coeff n * w⁻¹.1), (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun a => ?_⟩
      rw [coeff_mk]
      refine ((WithPiTopology.tendsto_iff_coeff_tendsto ..).1 (this.mul_const w⁻¹.1) (a + ((coeff j (c y)).coeff n).order.toNat)).congr fun i => ?_
      rw [← coeff_mul_X_pow _ ((coeff j (c y)).coeff n).order.toNat a, mul_assoc, (Units.mul_inv_eq_iff_eq_mul w).2 (hw ▸ X_pow_order_mul_divXPowOrder.symm)]
theorem continuous_constant_embedding : Continuous (cc (k := ℂ_[p])) := continuous_iff_continuous_cf.2 fun i n j => by
    by_cases u : j = 0 <;> by_cases w : n = 0 <;> simp [Function.comp_def, cf, coeff_C, Polynomial.coeff_C, u, w, continuous_const, WithPiTopology.continuous_coeff]
theorem smul_eq_constant_embedding_mul {k : Type} [Field k] (a : k) (f : PolynomialPowerSeries k⟦X⟧) : a • f = cc (C a) * f := polynomialPowerSeries_coeff_ext fun i n j => by rw [polynomialPowerSeries_coeff_smul]; simp [cf]
theorem gc_e {R M : Type} [CommRing R] {τ N : Module.End R (M → R)} {l ι v : R} (h : ι * l = 1) (hN : τ - l • 1 = N) {c y K} (g : ∀ m ≥ K, v ∣ (N ^ m) c y) (n : ℕ) :
    v ∣ (τ ^ n) c y - l ^ n * (c y + ∑ m ∈ range K, n.choose (m + 1) * (ι ^ (m + 1) * (N ^ (m + 1)) c y)) := by
  have e : (τ ^ n) c y = l ^ n * ∑ m ∈ range (n + 1 + K), n.choose m * (ι ^ m * (N ^ m) c y) := by
    rw [show τ = l • (ι • N + 1) by rw [smul_add, smul_smul, mul_comm, h, one_smul, ← hN, sub_add_cancel], smul_pow, (Commute.one_right _).add_pow, sum_range_add _ _ K,
      sum_eq_zero (s := range K) fun m _ => by simp [Nat.choose_eq_zero_of_lt (show n < n + 1 + m by omega)]]
    simp [smul_pow, mul_left_comm, ← nsmul_eq_mul]
  simpa [e, sum_range_succ' _ K, mul_sub, add_comm (c y)] using (dvd_sum_range_sub_sum_range (a := fun m => n.choose m * (ι ^ m * (N ^ m) c y)) (show K + 1 ≤ n + 1 + K by omega) fun m o => ((g m (by omega)).mul_left _).mul_left _).mul_left (l ^ n)
theorem X_pow_dvd_sub_log_series (l : ℂ_[p]⟦X⟧) : ∃ L ι : ℂ_[p]⟦X⟧, (ι = 0 ∨ ι * l = 1) ∧ ∀ c c', IsLogarithmLimitOn t c c' → (∀ n, ∀ᶠ K : ℕ in atTop, ∀ y, X ^ n ∣ ((nn t l) ^ K) c y) → ∀ n, ∃ K, ∀ y,
    X ^ n ∣ c' y + cc L * c y - (∑ i ∈ range K, cc (C ((-1) ^ i / (i + 1) : ℂ_[p]) * ι ^ (i + 1)) • (nn t l) ^ (i + 1)) c y := by
  have p0 (i : ℕ) : (p : ℂ_[p]) ^ i ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  by_cases o : ∃ c ≠ 0, ∃ c', IsLogarithmLimitOn t c c' ∧ ∀ n, ∀ᶠ K : ℕ in atTop, ∀ y, X ^ n ∣ ((nn t l) ^ K) c y
  swap
  · refine ⟨0, 0, .inl rfl, fun c c' h g n => ⟨0, fun y => ?_⟩⟩
    obtain rfl : c = 0 := by_contra fun u => o ⟨c, u, c', h, g⟩
    simp [show c' y = 0 from tendsto_nhds_unique (h y) (by simp)]
  obtain ⟨L, hL⟩ := gc_L o
  have l1 : Tendsto (fun i : ℕ => l ^ p ^ i) atTop (𝓝 1) := (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun a => by
    simpa [p0] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(p : ℂ_[p])‖ < 1 by rw [← map_natCast (zC p), SenTheoryCharts.norm_zC₂]; exact (PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)).mul ((WithPiTopology.tendsto_iff_coeff_tendsto ..).1 hL a)).add_const (coeff a 1)
  obtain ⟨ι, hι⟩ := (isUnit_iff_constantCoeff.2 (Ne.isUnit fun z : constantCoeff l = 0 => by simpa [z, hp.1.ne_zero] using (WithPiTopology.tendsto_iff_coeff_tendsto ..).1 l1 0)).exists_left_inv
  have ct := continuous_constant_embedding (p := p)
  refine ⟨-L, ι, .inr hι, fun c c' h g n => (eventually_atTop.1 (g n)).imp fun K g y => gc_x.2 fun a b j u => ?_⟩
  generalize hN : nn t l = N at g
  have T := ((h y).sub (((ct.tendsto _).comp hL).mul_const (c y))).sub (((ct.tendsto _).comp l1).mul (tendsto_finsetSum (range K) fun i _ => (((ct.comp WithPiTopology.continuous_C).tendsto _).comp (tendsto_inv_prime_pow_mul_choose 1 i)).mul_const (cc ι ^ (i + 1) * (N ^ (i + 1)) c y)))
  refine (congrArg (cf a b j) ?_).trans (tendsto_nhds_unique (tendsto_iff_tendsto_cf.1 T a b j) (tendsto_const_nhds.congr fun i => (gc_x.1 ?_ a b j u).symm))
  · simp only [Function.comp, map_neg, map_one, one_mul, Nat.cast_one, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul cc, map_pow cc, mul_assoc, neg_mul, sub_eq_add_neg]
  clear T
  refine ((gc_e ((map_mul cc ι l).symm.trans ((congrArg cc hι).trans (map_one _))) hN (fun m o => g m o y) (p ^ i)).mul_left (cc (C ((p : ℂ_[p]) ^ i)⁻¹))).trans (Eq.dvd ?_)
  simp only [Function.comp, smul_eq_constant_embedding_mul, smul_eq_C_mul, map_mul, map_sub, map_pow cc, map_one, map_natCast, one_mul, mul_assoc, ← mul_sum]; ring
end ProPGrothendieck.SO.A.U
