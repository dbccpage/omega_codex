import Gln.GaussianModel.FiniteCovers.CostFunction.Defs
import Gln.GaussianModel.FiniteCovers.Cells.Energy

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {h ξ ℓ : ℝ}

def stripOn (H : OpenSubgroup Z) (h ξ ℓ : ℝ) : Z → ℝ := constIndicatorProfile h (H ∩ Z.pos ⁻¹' Ioo ξ (ξ + ℓ))

def onGroup (H : OpenSubgroup Z) (a : ℝ → ℝ) : Z → ℝ := (H : Set Z).indicator fun z => a (Z.pos z)

section
variable (H : OpenSubgroup Z)

open Classical in
theorem stripOn_apply (z) : stripOn H h ξ ℓ z = if z ∈ H ∧ Z.pos z ∈ Ioo ξ (ξ + ℓ) then h else 0 := by simp [stripOn, constIndicatorProfile, indicator_apply]

open Classical in
theorem onGroup_apply (a z) : onGroup H a z = if z ∈ H then a (Z.pos z) else 0 := by simp [onGroup, indicator_apply]

theorem stripOn_eq : stripOn H h ξ ℓ = onGroup H ((Ioo ξ (ξ + ℓ)).indicator fun _ => h) := by
  ext z; by_cases m : z ∈ H <;> simp [stripOn_apply, onGroup_apply, m, indicator_apply]

theorem stripOn_eq_mul : stripOn H h ξ ℓ = onGroup H 1 * constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ)) := by
  ext z; by_cases m : z ∈ H <;> simp [stripOn_apply, onGroup_apply, m, constIndicatorProfile, indicator]

variable {H} in
theorem stripOn_ne_zero {z} : stripOn H h ξ ℓ z ≠ 0 ↔ (z ∈ H ∧ Z.pos z ∈ Ioo ξ (ξ + ℓ)) ∧ h ≠ 0 := by simp [stripOn_apply, and_assoc]

theorem isOpenProfile_stripOn (p : 0 ≤ h) : IsOpenProfile (stripOn H h ξ ℓ) :=
  Motives.Local.isOpenProfile_constIndicatorProfile_Icc p (H.isOpen.inter (isOpen_Ioo.preimage Z.continuous_pos)) fun _ m => Ioo_subset_Icc_self m.2

theorem exists_lipschitz_onGroup : ∃ K ≥ 1, ∀ x y, |onGroup H 1 x - onGroup H 1 y| ≤ K * dist x y := by
  obtain ⟨r, p, s⟩ := Metric.isOpen_iff.1 H.isOpen 1 (one_mem H)
  refine ⟨max 1 r⁻¹, le_max_left .., fun x y => ?_⟩
  rcases lt_or_ge (dist x y) r with l | l
  · have m : y⁻¹ * x ∈ H := s (by rwa [Metric.mem_ball, ← dist_mul_left y, mul_inv_cancel_left, mul_one])
    have e : x ∈ H ↔ y ∈ H := by simpa using mul_mem_cancel_right (y := y) m
    rw [show onGroup H 1 x = onGroup H 1 y by by_cases k : y ∈ H <;> simp [onGroup_apply, e, k], sub_self, abs_zero]; positivity
  · refine le_trans (b := r⁻¹ * r) ?_ (by gcongr; exact le_max_right ..)
    simp only [onGroup_apply, inv_mul_cancel₀ p.ne']; split_ifs <;> simp

theorem lipschitz_onGroup : ∃ K ≥ 1, ∀ (a : ℝ → ℝ) (Q), 1 ≤ Q → (∀ t, a t ∈ Icc 0 1) → (∀ s t, |a s - a t| ≤ Q * |s - t|) →
    ∀ x y, |onGroup H a x - onGroup H a y| ≤ K * Q * dist x y := by
  obtain ⟨K, k, l⟩ := exists_lipschitz_onGroup H
  refine ⟨K + 1, by linarith, fun a Q q m lip x y => ?_⟩
  have e z : onGroup H a z = onGroup H 1 z * a (Z.pos z) := by simp [onGroup_apply]
  have b : |onGroup H 1 y| ≤ 1 := by rw [onGroup_apply]; split <;> simp
  have d : |a (Z.pos x)| ≤ Q := by rw [abs_of_nonneg (m _).1]; exact (m _).2.trans q
  rw [e, e, show ∀ a b c d : ℝ, a * b - c * d = (a - c) * b + c * (b - d) by intros; ring]
  grw [abs_add_le, abs_mul, abs_mul, l, b, d, lip, Z.abs_pos_sub_le]; linarith

end

theorem exists_lipschitz_const_hump : ∃ Q ≥ 1, ∀ s t, |halfIntervalBump s - halfIntervalBump t| ≤ Q * |s - t| := by
  obtain ⟨K, k⟩ := (halfIntervalBump.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport halfIntervalBump.hasCompactSupport (by simp)
  exact ⟨max K 1, le_max_right .., fun s t => by grw [← le_max_left]; exact k.dist_le_mul s t⟩

theorem integral_comp_pos {a : ℝ → ℝ} (i : Integrable a) : Integrable (fun z => a (Z.pos z)) ∧ ∫ z, a (Z.pos z) = ∫ t, a t :=
  ⟨Z.measurePreserving_pos.integrable_comp_of_integrable i, by
    rw [← integral_map Z.measurePreserving_pos.aemeasurable (Z.measurePreserving_pos.map_eq ▸ i.1), Z.measurePreserving_pos.map_eq]⟩

theorem finite_log_le (c : ℝ) : {p : Nat.Primes | Real.log p ≤ c}.Finite :=
  ((finite_le_nat ⌊Real.exp c⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset fun p m =>
    Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.2 p.2.pos)).1 m)

theorem exists_trapezium {l r η : ℝ} (p : 0 < η) (k : l + 2 * η ≤ r) : ∃ a : ℝ → ℝ, Integrable a ∧ (∀ t, a t ∈ Icc 0 1) ∧ (∀ t, a t ≠ 0 → t ∈ Ioo l r) ∧
    (∀ t ∈ Icc (l + η) (r - η), a t = 1) ∧ (∀ s t, |a s - a t| ≤ η⁻¹ * |s - t|) ∧ ∫ t, a t ∈ Icc (r - l - 2 * η) (r - l) := by
  let a (t : ℝ) := max (min (η⁻¹ * min (t - l) (r - t)) 1) 0
  have m t : a t ∈ Icc 0 1 := by simp [a]
  have z t (n : a t ≠ 0) : t ∈ Ioo l r := by simpa [a, p] using (m t).1.lt_of_ne' n
  have o : ∀ t ∈ Icc (l + η) (r - η), a t = 1 := fun t ⟨x, y⟩ => by
    simp only [a]; rw [min_eq_right ((one_le_inv_mul₀ p).2 (le_min (by linarith) (by linarith)))]; simp
  have i : Integrable a := Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (.of_support_subset_isCompact isCompact_Icc fun t n => Ioo_subset_Icc_self (z t n))
  have j (x y : ℝ) : Integrable ((Icc x y).indicator (1 : ℝ → ℝ)) := continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨a, i, m, z, o, fun s t => (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans (max_le ?_ (by simp; positivity))), ?_, ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 p)]; gcongr ?_ * ?_
    exact (abs_min_sub_min_le_max ..).trans (by simp [abs_sub_comm])
  · refine le_trans ?_ (integral_mono (j (l + η) (r - η)) i (indicator_le' (fun t k => (o t k).ge) fun t _ => (m t).1))
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le] <;> linarith
  · refine (integral_mono i (j l r) (le_indicator (fun t _ => (m t).2) fun t n => (not_not.1 fun k => n (Ioo_subset_Icc_self (z t k))).le)).trans ?_
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le]; linarith

namespace Target
variable (T : Target P)

theorem real_mem (t) : Z.real t ∈ T.H := not_not.1 fun n => by simpa [T.real] using T.zero n

theorem integral_onGroup {a : ℝ → ℝ} (i : Integrable a) : mass (onGroup T.H a) = (∫ t, a t) / 2 := by
  obtain ⟨j, n, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.1 T.index
  have m : Z.phase j ∉ T.H := fun m => n ((mul_mem_cancel_left (T.real_mem _)).1 m)
  obtain ⟨k, e⟩ := integral_comp_pos (Z := Z) i
  have l : Integrable (onGroup T.H a) := k.indicator T.H.isOpen.measurableSet
  rw [← e, eq_div_iff two_ne_zero, mul_two, mass]; nth_rw 1 [← integral_mul_right_eq_self _ (Z.phase j)]
  rw [← integral_add (l.comp_mul_right _) l]; congr with z
  have : z * Z.phase j ∈ T.H ↔ (z ∈ T.H ↔ Z.phase j ∈ T.H) := Subgroup.mul_mem_iff_of_index_two T.index
  by_cases h : z ∈ T.H <;> simp [onGroup_apply, this, h, m, Z.pos_mul]

theorem mass_stripOn (p : 0 ≤ ℓ) : mass (stripOn T.H h ξ ℓ) = h * ℓ / 2 := by
  rw [stripOn_eq, T.integral_onGroup ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo), integral_indicator measurableSet_Ioo]
  simp [p, mul_comm]

theorem comass_stripOn (p : 0 ≤ h) (q : 0 ≤ ℓ) : comass (stripOn T.H h ξ ℓ) ∈ Icc (Real.exp ξ * (h * ℓ / 2)) (Real.exp (ξ + ℓ) * (h * ℓ / 2)) := by
  have i := (isOpenProfile_stripOn T.H p (ξ := ξ) (ℓ := ℓ)).profile.integrable
  have a z : Real.exp ξ * stripOn T.H h ξ ℓ z ≤ Z.exp z * stripOn T.H h ξ ℓ z := by
    rw [stripOn_apply, Flow.exp]; split_ifs with m; exacts [by grw [m.2.1.le], by simp]
  have b z : Z.exp z * stripOn T.H h ξ ℓ z ≤ Real.exp (ξ + ℓ) * stripOn T.H h ξ ℓ z := by
    rw [stripOn_apply, Flow.exp]; split_ifs with m; exacts [by grw [m.2.2.le], by simp]
  have j := integrable_of_le_of_le (Z.continuous_exp.aestronglyMeasurable.mul i.1) (.of_forall a) (.of_forall b) (i.const_mul _) (i.const_mul _)
  simp only [← T.mass_stripOn q (ξ := ξ), mass, ← integral_const_mul]
  exact ⟨integral_mono (i.const_mul _) j a, integral_mono j (i.const_mul _) b⟩

theorem energy_stripOn [Linear Z] : ∃ C > 0, ∀ h > 0, ∀ ξ, ∀ ℓ ∈ Ioc (0 : ℝ) 1,
    P.energy (stripOn T.H h ξ ℓ) ≤ .ofReal (C * h ^ 2 * Real.exp ξ * ℓ * (1 + Real.log ℓ⁻¹)) := by
  obtain ⟨C, c, e⟩ := T.noDiffusion.strip_le
  obtain ⟨K, k, l⟩ := exists_lipschitz_onGroup T.H
  refine ⟨C * (2 * K), by positivity, fun h p ξ ℓ m => stripOn_eq_mul T.H ▸ (e _ h ξ ℓ K p m k (fun z => ?_) l).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [onGroup_apply]; split <;> simp
  · have q := m.1
    have : Real.log (2 * K / ℓ) ≤ 2 * K * (1 + Real.log ℓ⁻¹) := by
      rw [div_eq_mul_inv, Real.log_mul (by positivity) (by positivity)]
      nlinarith [Real.log_le_self (by positivity : 0 ≤ 2 * K), Real.log_nonneg ((one_le_inv₀ q).2 m.2)]
    grw [this]; linarith

theorem fin_target [Linear Z] : P.Fin T.B.ψ := by
  obtain ⟨C, c, e⟩ := T.noDiffusion.lipschitz_le 1
  obtain ⟨K, k, l⟩ := lipschitz_onGroup T.H
  obtain ⟨Q, q, h⟩ := exists_lipschitz_const_hump
  refine P.energy_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e T.B.ψ 1 0 _ (K * Q) one_pos (by positivity) T.B.profile.nonneg
    ((targetProfileOn_le_slab T.H).trans (indicator_le_indicator_of_subset (fun z m => ⟨by linarith [m.1], by linarith [m.2]⟩) fun _ => zero_le_one)) le_rfl ?_))
  rw [one_mul]; exact l _ Q q (fun _ => ⟨halfIntervalBump.nonneg, halfIntervalBump.le_one⟩) h

structure Large (p : Nat.Primes) : Prop where
  good : p ∈ P.good
  ae : ∀ᵐ v ∂placesOver P.D p, (P.θ (p, v) ∈ T.H ↔ p.1 % 4 = 1) ∧ ∃ π : GaussianInt, T.χ (P.θ (p, v)) = π

theorem exists_large : ∃ u : ℝ, ∀ p : Nat.Primes, u < Real.log p → T.Large p := by
  have : ∀ᶠ p in cofinite, T.Large p := by
    filter_upwards [P.eventually_good, T.frobenius] with p g f using ⟨g, (P.isConj p g).mono fun _ => f _⟩
  obtain ⟨u, h⟩ := ((eventually_cofinite.1 this).image fun p : Nat.Primes => Real.log p).bddAbove
  exact ⟨u, fun p l => not_not.1 fun n => (h ⟨p, n, rfl⟩).not_gt l⟩

include T in
theorem sum_lipschitz : ∃ c > 0, ∃ C > 0, ∃ u₀, ∀ u ≥ u₀, ∀ (a : ℝ → ℝ) (Q), 1 ≤ Q → Integrable a → (∀ t, a t ∈ Icc 0 1) → (∀ t, a t ≠ 0 → |t| ≤ 1) →
    (∀ s t, |a s - a t| ≤ Q * |s - t|) →
      |∑ p ∈ (finite_log_le (u + 1)).toFinset with p.1 % 4 = 1, Real.log p / p * a (Real.log p - u) - (∫ t, a t) / 2| ≤ C * Q * Real.exp (-c * u) := by
  obtain ⟨c, c0, r⟩ := T.rate
  obtain ⟨C, r⟩ := r 1
  obtain ⟨K, k, l⟩ := lipschitz_onGroup T.H
  obtain ⟨u₀, large⟩ := T.exists_large
  refine ⟨c, c0, max C 1 * K, by positivity, u₀ + 2, fun u hu a Q q i m s lip => ?_⟩
  have := r (onGroup T.H a) (K * Q) (fun z n => s _ fun e => n (by simp [onGroup_apply, e])) (l a Q q m lip) (Z.real u)
  rw [← mass, T.integral_onGroup i, Z.pos_real] at this
  refine le_trans (le_of_eq ?_) (this.trans (by rw [← mul_assoc]; gcongr; exact le_max_left ..))
  have t (p : Nat.Primes) : ∫ v, onGroup T.H a (P.θ (p, v) * (Z.real u)⁻¹) ∂placesOver P.D p = if p.1 % 4 = 1 then a (Real.log p - u) else 0 := by
    simp only [onGroup_apply, mul_mem_cancel_right (inv_mem (T.real_mem u)), Z.pos_mul, Z.pos_inv, Z.pos_real, P.pos_θ, ← sub_eq_add_neg]
    by_cases z : a (Real.log p - u) = 0
    · simp [z]
    · exact integral_eq_const ((large p (by linarith [(abs_le.1 (s _ z)).1])).ae.mono fun v h => by
        have : P.θ (p, v) * (Z.real u)⁻¹ ∈ T.H ↔ p.1 % 4 = 1 := (mul_mem_cancel_right (inv_mem (T.real_mem u))).trans h.1
        split_ifs <;> tauto)
  simp only [t, Finset.sum_filter, mul_ite, mul_zero]; rw [tsum_eq_sum]
  intro p n; simp [not_not.1 fun z => n ((Finite.mem_toFinset _).2 (show Real.log p ≤ _ by linarith [(abs_le.1 (s (Real.log p - u) z)).2]))]

include T in
theorem sum_short : ∃ A : ℝ, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ u ≥ A * (1 + Real.log δ⁻¹), ∃ s : Finset Nat.Primes,
    (∀ p, p ∈ s ↔ p.1 % 4 = 1 ∧ Real.log p ∈ Ioo u (u + δ)) ∧ |∑ p ∈ s, Real.log p / p - δ / 2| ≤ δ ^ 2 := by
  classical
  obtain ⟨c, c0, C, C0, u₀, h⟩ := T.sum_lipschitz
  refine ⟨|u₀| + (|Real.log (4 * C)| + 4) / c, fun δ ⟨p, l⟩ u hu => ?_⟩
  have lg : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ p).2 (by linarith))
  have u1 : u₀ ≤ u := by nlinarith [le_abs_self u₀, abs_nonneg u₀, (by positivity : 0 ≤ (|Real.log (4 * C)| + 4) / c)]
  have u2 : (|Real.log (4 * C)| + 4) * (1 + Real.log δ⁻¹) ≤ c * u := by
    rw [← div_le_iff₀' c0, mul_div_right_comm]; nlinarith [abs_nonneg u₀]
  have err : C * (δ ^ 2 / 2)⁻¹ * Real.exp (-c * u) ≤ δ ^ 2 / 2 := by
    have : Real.exp (-c * u) ≤ δ ^ 4 / (4 * C) := by
      rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
      rw [Real.log_inv] at lg u2; push_cast; nlinarith [le_abs_self (Real.log (4 * C)), abs_nonneg (Real.log (4 * C))]
    grw [this]; apply le_of_eq; field_simp; ring
  have η : 0 < δ ^ 2 / 2 := by positivity
  have sq : δ ^ 2 ≤ δ / 2 := by nlinarith
  have q : 1 ≤ (δ ^ 2 / 2)⁻¹ := (one_le_inv₀ η).2 (by linarith)
  obtain ⟨a, i, m, z, -, lip, e, -⟩ := exists_trapezium (l := 0) (r := δ) η (by linarith)
  obtain ⟨b, i', m', z', o, lip', -, e'⟩ := exists_trapezium (l := -(δ ^ 2 / 2)) (r := δ + δ ^ 2 / 2) η (by linarith)
  have A := (abs_le.1 ((h u u1 a _ q i m (fun t n => abs_le.2 ⟨by linarith [(z t n).1], by linarith [(z t n).2]⟩) lip).trans err)).1
  have B := (abs_le.1 ((h u u1 b _ q i' m' (fun t n => abs_le.2 ⟨by linarith [(z' t n).1], by linarith [(z' t n).2]⟩) lip').trans err)).2
  set s := {p ∈ (finite_log_le (u + 1)).toFinset | p.1 % 4 = 1}
  refine ⟨s.filter fun p : Nat.Primes => Real.log p ∈ Ioo u (u + δ), fun p => ?_, ?_⟩
  · simp only [s, Finset.mem_filter, Finite.mem_toFinset, and_assoc]
    exact and_iff_right_of_imp fun h => show Real.log p ≤ _ by linarith [h.2.2]
  have w (p : Nat.Primes) : 0 ≤ Real.log p / p := by positivity
  have A' : ∑ p ∈ s, Real.log p / p * a (Real.log p - u) ≤ ∑ p ∈ s, if Real.log p ∈ Ioo u (u + δ) then Real.log p / p else 0 :=
    Finset.sum_le_sum fun p _ => by
      split_ifs with k
      · exact mul_le_of_le_one_right (w p) (m _).2
      · simp [not_not.1 fun n => k ⟨by linarith [(z (Real.log p - u) n).1], by linarith [(z _ n).2]⟩]
  have B' : (∑ p ∈ s, if Real.log p ∈ Ioo u (u + δ) then Real.log p / p else 0) ≤ ∑ p ∈ s, Real.log p / p * b (Real.log p - u) :=
    Finset.sum_le_sum fun p _ => by
      split_ifs with k
      · rw [o _ ⟨by linarith [k.1], by linarith [k.2]⟩, mul_one]
      · exact mul_nonneg (w p) (m' _).1
  rw [Finset.sum_filter, abs_le]; constructor <;> linarith

end Target
end FiniteCoverTheory.Cost
