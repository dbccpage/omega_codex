import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.CharacterInversion

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime]
def l1_S (L : AddSubgroup ℂ_[p]) {R : ℝ} (hR : 0 ≤ R) : Subring ℂ_[p]⟦X⟧ where
  carrier := {g | ∃ (ι : Type) (_ : Fintype ι) (a : ι → L) (f : ι → ℂ_[p]⟦X⟧), (∀ k, ∃ M, Bd R M (f k)) ∧ g = ∑ k, ex (a k).1 * f k}
  one_mem' := ⟨Unit, inferInstance, 0, 1, fun _ => ⟨1, series_bounded_one⟩, by simp [expSeries_zero₃]⟩
  zero_mem' := ⟨Empty, inferInstance, 0, 0, fun k => k.elim, by simp⟩
  add_mem' := by
    rintro _ _ ⟨ι, _, a, f, h, rfl⟩ ⟨ι', _, a', f', h', rfl⟩
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim a a', Sum.elim f f', fun k => k.rec h h', by simp [Fintype.sum_sum_type]⟩
  neg_mem' := by
    rintro _ ⟨ι, _, a, f, h, rfl⟩
    exact ⟨ι, inferInstance, a, -f, fun k => (h k).imp fun _ => series_bounded_neg, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨ι, _, a, f, h, rfl⟩ ⟨ι', _, a', f', h', rfl⟩
    refine ⟨ι × ι', inferInstance, fun k => a k.1 + a' k.2, fun k => f k.1 * f' k.2, fun k => ?_, ?_⟩
    · obtain ⟨_, u⟩ := h k.1
      obtain ⟨_, v⟩ := h' k.2
      exact ⟨_, series_bounded_mul hR u v⟩
    · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [AddSubgroup.coe_add, expSeries_add₂]; ring
theorem l1_le (L : AddSubgroup ℂ_[p]) {R : ℝ} (hR : 0 ≤ R) : ExponentialSumRing (L : Set ℂ_[p]) ≤ l1_S L hR := Subring.closure_le.2 fun _ h =>
  let ⟨s, a, f, M, u, v⟩ := h R
  ⟨Fin s, inferInstance, a, f, fun k => ⟨M, u k⟩, v⟩
open Classical in
theorem sum_near_exp_mul_eq_zero_of_sum_eq_zero (ei : ExponentialRelationSplits) {ι : Type} [Fintype ι] (n : ℕ) (a : ι → ℂ_[p]) (f : ι → ℂ_[p]⟦X⟧) {R : ℝ} (hR : p ^ n < R) (h : ∀ k, ∃ M, Bd R M (f k)) (z : ∑ k, ex (a k) * f k = 0) (b) :
    ∑ k with ‖a k - b‖ * p ^ n ≤ 1, ex (a k) * f k = 0 := by
  choose M h using h
  have e := (Fintype.equivFin ι).symm
  have := ei p _ n (a ∘ e) (f ∘ e) R (∑ k, M k) hR (fun k j => (h _ j).trans (Finset.single_le_sum (fun i _ => nonneg_of_series_bounded (h i)) (Finset.mem_univ _)))
    ((e.sum_comp fun k => ex (a k) * f k).trans z) b
  rw [Finset.sum_filter] at this ⊢
  exact (e.sum_comp fun k => if ‖a k - b‖ * p ^ n ≤ 1 then ex (a k) * f k else 0).symm.trans this
theorem l1_mem (ei : ExponentialRelationSplits) (L : AddSubgroup ℂ_[p]) (hL : IsClosed (L : Set ℂ_[p])) {f g : ℂ_[p]⟦X⟧} (hf : f ∈ ExponentialSumRing (L : Set ℂ_[p])) (hg : g ∈ ExponentialSumRing (L : Set ℂ_[p])) (f0 : f ≠ 0) {u c : ℂ_[p]}
    (e : f = u • ex c * g) : c ∈ L := by
  classical
  by_contra hc
  obtain ⟨ε, e0, hε⟩ := Metric.isOpen_iff.1 hL.isOpen_compl c hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ε⁻¹ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have pn : (0 : ℝ) < p ^ n := (inv_pos.2 e0).trans hn
  have far : ∀ x ∈ L, ¬ ‖c - x‖ * p ^ n ≤ 1 := fun x hx h => hε (a := x) (by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact ((le_div_iff₀ pn).2 h).trans_lt (by rw [one_div]; exact inv_lt_of_inv_lt₀ e0 hn)) hx
  have R0 : (0 : ℝ) ≤ p ^ n + 1 := by positivity
  obtain ⟨ι, _, a, F, h, rfl⟩ := l1_le L R0 hf
  obtain ⟨ι', _, a', G, h', rfl⟩ := l1_le L R0 hg
  have key := sum_near_exp_mul_eq_zero_of_sum_eq_zero ei n (Sum.elim (fun k => (a k).1) fun k => c + a' k) (Sum.elim F fun k => (-u) • G k) (lt_add_one _)
    (fun k => k.rec h fun k => (h' k).elim fun _ v => ⟨_, series_bounded_smul _ v⟩) (by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [expSeries_add₂, smul_eq_C_mul, smul_eq_C_mul, map_neg]; ring)
  let B : AddSubgroup ℂ_[p] := { carrier := {x | ‖x‖ * p ^ n ≤ 1}, zero_mem' := by simp, add_mem' := norm_add_mul_le_ultrametric pn.le, neg_mem' := fun h => by simpa using h }
  refine f0 ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (QuotientAddGroup.mk (a k).1 : _ ⧸ B)) (fun k hk => Finset.mem_image_of_mem (fun k => (QuotientAddGroup.mk (a k).1 : _ ⧸ B)) hk)]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
  have := key (a j)
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset ι')) fun k _ => if_neg (by
    have := far _ (a j - a' k).2
    simpa [sub_sub_eq_add_sub] using this), add_zero] at this
  rw [Finset.sum_filter]
  exact (Finset.sum_congr rfl fun k _ => if_congr QuotientAddGroup.eq_iff_sub_mem rfl rfl).trans this
def galoisPowerSeriesRingHom (σ : padicAbsGaloisGroup p) : ℂ_[p]⟦X⟧ →+* ℂ_[p]⟦X⟧ := (rescale (zC p (padicCyclotomicChar σ : ℤ_[p]ˣ))).comp (PowerSeries.map (MulSemiringAction.toRingHom _ _ σ))
theorem l1_co (σ : padicAbsGaloisGroup p) (f : ℂ_[p]⟦X⟧) (k : ℕ) : coeff k (galoisPowerSeriesRingHom σ f) = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ k * σ • coeff k f := by
  rw [galoisPowerSeriesRingHom, RingHom.comp_apply, coeff_rescale, coeff_map]; rfl
theorem l1_eq (σ : padicAbsGaloisGroup p) (f : ℂ_[p]⟦X⟧) : ga σ f = galoisPowerSeriesRingHom σ f := by
  ext k; rw [l1_co]; simp [ga, coeff_rescale]
theorem l1_X (σ : padicAbsGaloisGroup p) : galoisPowerSeriesRingHom σ X = C (zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) * X := by simp [galoisPowerSeriesRingHom, rescale_X]
theorem l1_d (σ : padicAbsGaloisGroup p) (f : ℂ_[p]⟦X⟧) : PowerSeries.derivative (R := _) (galoisPowerSeriesRingHom σ f) = C (zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) * galoisPowerSeriesRingHom σ (PowerSeries.derivative (R := _) f) := by
  ext k
  have : ∀ x : ℂ_[p], σ • (x * (k + 1)) = σ • x * (k + 1) := fun x => by
    show MulSemiringAction.toRingHom _ ℂ_[p] σ _ = _
    rw [map_mul, map_add, map_natCast, map_one]; rfl
  rw [coeff_derivative, coeff_C_mul, l1_co, l1_co, coeff_derivative, this]; ring
theorem derivative_exponential_series_padicComplex (u : ℂ_[p]) : PowerSeries.derivative (R := _) (ex u) = C u * ex u := by
  ext k
  have : ((k : ℂ_[p]) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have : ((k.factorial : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [coeff_derivative, coeff_C_mul, coeff_expSeries₂, coeff_expSeries₂, Nat.factorial_succ]; push_cast; field_simp; ring
theorem l1_c0 (u : ℂ_[p]) : constantCoeff (ex u) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_expSeries₂]; simp
theorem l1_ne (σ : padicAbsGaloisGroup p) : zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ≠ 0 := ((Units.isUnit _).map (zC p)).ne_zero
theorem l1_unit (tt : TT) (hp : p ≠ 2) (U : OpenSubgroup (padicAbsGaloisGroup p)) (k : padicAbsGaloisGroup p → ℂ_[p]) {h : ℂ_[p]⟦X⟧} (h0 : constantCoeff h ≠ 0) (H : ∀ σ ∈ U, galoisPowerSeriesRingHom σ h = ex (k σ) * h) :
    ∃ u c : ℂ_[p], h = u • ex c ∧ ∀ σ ∈ U, k σ = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) * σ • c - c := by
  obtain ⟨D, hD⟩ : ∃ D, PowerSeries.derivative (R := _) h = D * h := ⟨PowerSeries.derivative (R := _) h * h⁻¹, by rw [mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]⟩
  have E : ∀ σ ∈ U, C (zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) * galoisPowerSeriesRingHom σ D = C (k σ) + D := fun σ hσ => by
    have := congrArg (PowerSeries.derivative (R := ℂ_[p])) (H σ hσ)
    rw [l1_d, hD, map_mul, H σ hσ, Derivation.leibniz, hD, derivative_exponential_series_padicComplex, smul_eq_mul, smul_eq_mul] at this
    refine mul_right_cancel₀ (b := ex (k σ) * h) (fun z => h0 (by simpa [l1_c0] using congrArg constantCoeff z)) ?_
    linear_combination this
  have DC : D = C (coeff 0 D) := by
    ext (_ | i)
    · simp
    · rw [coeff_C, if_neg i.succ_ne_zero]
      refine (tt p U _ hp).1 (-(i + 2 : ℕ)) (fun σ hσ => ?_) (by omega)
      have := congrArg (coeff (i + 1)) (E σ hσ)
      rw [coeff_C_mul, l1_co, map_add, coeff_C, if_neg i.succ_ne_zero, zero_add] at this
      rw [zpow_neg, zpow_natCast, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (l1_ne σ))]
      linear_combination this
  refine ⟨constantCoeff h, coeff 0 D, ?_, fun σ hσ => ?_⟩
  · have : h * ex (-coeff 0 D) = C (constantCoeff h) := derivative.ext (by
      rw [Derivation.leibniz, derivative_exponential_series_padicComplex, hD, derivative_C, map_neg, ← DC, smul_eq_mul, smul_eq_mul]; ring) (by simp [l1_c0])
    rw [smul_eq_C_mul, ← this, mul_assoc, ← expSeries_add₂, neg_add_cancel, expSeries_zero₃, mul_one]
  · have := congrArg (coeff 0) (E σ hσ)
    rw [coeff_C_mul, l1_co, map_add, coeff_C, if_pos rfl] at this
    linear_combination -this
theorem l1_of (tt : TT) (ei : ExponentialRelationSplits) : L1 := by
  intro p _ U L f g k hp hL hf hg f0 g0 H
  obtain ⟨a, F, F0, rfl⟩ : ∃ (a : ℕ) (F : ℂ_[p]⟦X⟧), constantCoeff F ≠ 0 ∧ f = X ^ a * F := ⟨_, _, constantCoeff_divXPowOrder_eq_zero_iff.not.2 f0, X_pow_order_mul_divXPowOrder.symm⟩
  obtain ⟨b, G, G0, rfl⟩ : ∃ (a : ℕ) (F : ℂ_[p]⟦X⟧), constantCoeff F ≠ 0 ∧ g = X ^ a * F := ⟨_, _, constantCoeff_divXPowOrder_eq_zero_iff.not.2 g0, X_pow_order_mul_divXPowOrder.symm⟩
  obtain ⟨h, rfl⟩ : ∃ h, F = h * G := ⟨F * G⁻¹, by rw [mul_assoc, PowerSeries.inv_mul_cancel _ G0, mul_one]⟩
  have h0 : constantCoeff h ≠ 0 := fun z => F0 (by rw [map_mul, z, zero_mul])
  have uG : IsUnit G := .of_mul_eq_one _ (PowerSeries.mul_inv_cancel _ G0)
  have E : ∀ σ ∈ U, C (zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) ^ a * galoisPowerSeriesRingHom σ h = C (zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) ^ b * (ex (k σ) * h) := fun σ hσ => by
    have := H σ hσ
    simp only [l1_eq, map_mul, map_pow, l1_X] at this
    refine mul_right_cancel₀ (b := X ^ (a + b) * G * galoisPowerSeriesRingHom σ G) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) uG.ne_zero) (uG.map _).ne_zero) ?_
    linear_combination this
  obtain rfl : a = b := by
    by_contra n
    refine h0 ((tt p U _ hp).1 (b - a) (fun σ hσ => ?_) (by omega))
    have := congrArg (coeff 0) (E σ hσ)
    rw [← map_pow C, ← map_pow C, coeff_C_mul, coeff_C_mul, l1_co, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, l1_c0] at this
    rw [zpow_sub₀ (l1_ne σ), zpow_natCast, zpow_natCast, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (l1_ne σ))]
    linear_combination this
  obtain ⟨u, c, e, hc⟩ := l1_unit tt hp U k h0 fun σ hσ => mul_left_cancel₀ (pow_ne_zero a (((l1_ne σ).isUnit.map C).ne_zero)) (E σ hσ)
  exact ⟨c, l1_mem ei L hL.isClosed hf hg f0 (u := u) (by rw [← e]; ring), hc⟩
end ProPGrothendieck.HyperbolicCurves
