import Gln.GaussianModel.FiniteCovers.IsolatedValues.IsolatedPrimes
import Mathlib.Analysis.PSeries

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Entropy Probes Set Real MeasureTheory Filter Topology
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z}

theorem exists_harmonic {x ε : ℝ} (p : 0 < x) (q : 0 < ε) : ∃ (J : ℕ) (h : Fin J → ℝ), (∀ i, 0 < h i) ∧ (∀ i, h i * ((i : ℕ) + 1) ≤ ε) ∧ ∑ i, h i = x := by
  obtain ⟨J, l⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (x / ε)).exists
  have H := (div_pos p q).trans_le l
  refine ⟨J, fun i => x / (∑ i ∈ Finset.range J, 1 / ((i : ℝ) + 1)) * (1 / ((i : ℕ) + 1)), fun i => by positivity, fun i => ?_, ?_⟩
  · rw [mul_assoc, one_div_mul_cancel (by positivity), mul_one]; exact (div_le_comm₀ H q).2 l
  · rw [← Finset.mul_sum, ← Finset.sum_range fun i => 1 / ((i : ℝ) + 1), div_mul_cancel₀ _ H.ne']

theorem eventually_inv_le' {x : ℝ} (p : 0 < x) : ∀ᶠ Q : ℝ in atTop, Q⁻¹ ≤ x := tendsto_inv_atTop_zero.eventually_le_const p

theorem Comb.eventually_bounded' (c : Comb) : ∀ᶠ Q in atTop, c.Bounded Q := by
  filter_upwards [eventually_ge_atTop (2 * c.b + 2 : ℝ), eventually_ge_atTop (c.J : ℝ), eventually_inv_le' c.ℓ_pos,
    eventually_all.2 fun i => (eventually_inv_le' (c.h_pos i)).and (eventually_ge_atTop (c.h i)),
    eventually_all.2 fun i => eventually_ge_atTop (exp |c.ξ i|)] with Q using .mk

namespace Scene
variable (S : Scene P)

theorem exists_comb {p} (good : p ∈ P.good) (C₀ : ℕ) {C₁ : ℕ} (passes : ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃h ε ξ ℓ Q R : ℝ⦄, (w : ℝ) ∈ Icc (mass M.ψ + 2) Q →
      ℓ ∈ Icc Q⁻¹ (1 / 2) → ε ∈ Icc Q⁻¹ (1 / 2) → Q⁻¹ ≤ h → h * log p ≤ 1 / 2 → 1 ≤ R → M.Free w (strip h ξ (log p)) → NearBoundedHeightSubbundle R (Q⁻¹ ^ 10) (M.poly w) →
      (placesOver P.D p).real {v | ¬∀ r > (0 : ℕ), ∀ (m : Z → L.SubspaceFlag) (σ : ℝ), ∀ b > 0, CellIn P.ConstW m → (∀ z, ‖m z‖ ^ 2 ≤ σ) →
        M.Passes w (strip h ξ ℓ) (strip ((1 - ε) * h) (ξ + r * log p) ℓ) (P.θ (p, v) ^ r) m 0 (C₁ * (w * σ / b + b * (log p / ℓ) * (h * log p + w * ε)))} ≤
          R * Q ^ C₁ / exp ξ)
    {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (η0 : 0 < η) : ∃ (c : Comb) (h : Fin c.J → ℝ) (Q : ℝ), c.b = b ∧ c.ℓ = toleranceBound b ∧ ∀ i, 0 ≤ c.ξ i ∧ 0 < h i ∧ h i * ((i : ℕ) + 1) ≤ η ∧
      ∀ (m : Mark P) t, (∀ Q' ∈ Icc 2 Q, m.IsStepwiseBoundedMark C₀ Q') → CellIn P.ConstW m.y → (∀ z, ‖m.y z‖ ^ 2 ≤ 1) → ∀ r > (0 : ℕ), ∀ z, IsConj (P.cls p ^ r) z →
        ∃ θ, ∃ e ≤ (4 * C₁ / c.b : ℝ), Z.pos θ = Z.pos z ∧ S.f θ = S.f z ∧
          (c.marking (c.interpolatedMark 1 m c.free i) t).Passes c.w (c.tooth i) (strip (h i) (c.ξ i + Z.pos θ) c.ℓ) θ m.y 0 e := by
  obtain ⟨N, likely⟩ := S.toCoef.exists_likely P
  have δ := tolerance_pos₂ (b := b) (by omega)
  have b0 : (0 : ℝ) < b := by positivity
  have small {x y : ℝ} (p : 0 < y) : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * x ≤ y := ((continuous_mul_const x).tendsto' 0 0 (by simp)).eventually_le_const p
  obtain ⟨ε, ε0, ε₁, ε₂, ε₃, ε₄⟩ := ((eventually_le_nhds η0).and <| (eventually_le_nhds one_half_pos).and <| (small (x := log p) one_half_pos).and
    (small (x := b ^ 2 * (log p / toleranceBound b) * (log p + (2 * b + 2 : ℕ))) (inv_pos.2 b0))).exists_gt
  obtain ⟨J, h, h0, thin, total⟩ := exists_harmonic (x := 2 * b / toleranceBound b) (by positivity) ε0
  have hε (i) : h i ≤ ε := (le_mul_of_one_le_right (h0 i).le (by simp)).trans (thin i)
  obtain ⟨Q, wQ, JQ, δQ, εQ, hQ⟩ := ((eventually_ge_atTop (2 * b + 2 : ℝ)).and <| (eventually_ge_atTop (J : ℝ)).and <| (eventually_inv_le' δ).and <|
    (eventually_inv_le' ε0).and (eventually_all.2 fun i => eventually_inv_le' (h0 i))).exists
  have one : 1 ≤ Q := by linarith
  obtain ⟨A, A2, large⟩ := ((eventually_ge_atTop (2 : ℝ)).and (eventually_ge_atTop (C₀ + N * (Q * (Q ^ 11) ^ C₀ * Q ^ C₁)))).exists
  have A1 (i : ℕ) : 1 ≤ A ^ i := one_le_pow₀ (by linarith)
  have mono {i j : ℕ} (l : i ≤ j) : A ^ i ≤ A ^ j := pow_le_pow_right₀ (by linarith) l
  let c : Comb := {
    b, J, h, ℓ := toleranceBound b, ξ := fun i => A ^ (i.1 + 1), two_le := hb, ℓ_pos := δ, ℓ_le := le_rfl, h_pos := h0
    apart := fun {i j} l => le_trans (by rw [pow_succ A (i.1 + 1)]; nlinarith [A1 (i.1 + 1), tolerance_le_half hb]) (mono (i := i.1 + 1 + 1) (by omega))
    mass_le := fun i => by gcongr; linarith [hε i, show (2 : ℝ) ≤ b by exact_mod_cast hb]
    total := by rw [← Finset.sum_mul, total]; field_simp }
  refine ⟨c, fun i => (1 - ε) * h i, Q ^ 11 * exp (A ^ J), rfl, rfl, fun i => ⟨zero_le_one.trans (A1 _), mul_pos (by linarith) (h0 i),
    le_trans (by gcongr; nlinarith [h0 i]) ((thin i).trans ε₁), fun m t cheap cell norm r r0 z conj => ?_⟩⟩
  have lower {j} (n : c.interpolatedMark 1 m c.free i j ≠ c.free) : j < i ∧ c.interpolatedMark 1 m c.free i j = m := by
    unfold Comb.interpolatedMark at n ⊢; split_ifs at n ⊢ with _ l
    exacts [absurd rfl n, ⟨l, rfl⟩, absurd rfl n]
  have e1 : 1 ≤ exp (A ^ i.1) := one_le_exp (zero_le_one.trans (A1 _))
  have l : Q ≤ Q ^ 11 * exp (A ^ i.1) := (le_self_pow₀ one (by simp)).trans (le_mul_of_one_le_right (by positivity) e1)
  have l' := inv_anti₀ (by positivity) l
  have cost : NearBoundedHeightSubbundle (Q * (Q ^ 11 * exp (A ^ i.1)) ^ C₀) (Q⁻¹ ^ 10) ((c.marking (c.interpolatedMark 1 m c.free i) t).poly c.w) := by
    refine (Comb.nearBdl_poly (Q := Q ^ 11 * exp (A ^ i.1)) (C := C₀) (by positivity) fun j n => ?_).mono (by gcongr) ?_
    · rw [(lower n).2]
      refine ⟨cheap _ ⟨by linarith, mul_le_mul_of_nonneg_left (exp_le_exp.2 (mono i.2.le)) (by positivity)⟩,
        ⟨?_, le_trans (by simpa using wQ) l⟩, ⟨l'.trans (hQ j), (hε j).trans (by linarith)⟩, ⟨l'.trans δQ, c.ℓ_le_half⟩, ?_⟩
      · push_cast; linarith [c.mass_le_one j, c.b_pos]
      · exact (exp_le_exp.2 ((abs_of_nonneg (zero_le_one.trans (A1 _))).trans_le (mono (lower n).1))).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one))
    · calc _ ≤ Q * (Q ^ 11 * 1)⁻¹ := by gcongr
        _ = _ := by field_simp
  have hP : h i * log p ≤ 1 / 2 := le_trans (by gcongr; exact hε i) ε₃
  have rare := passes (M := c.marking (c.interpolatedMark 1 m c.free i) t) (w := c.w) (ξ := c.ξ i) (by simpa [Comb.mass_profile] using wQ) ⟨δQ, tolerance_le_half hb⟩
    ⟨εQ, ε₂⟩ (hQ i) hP (one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (one.trans l)))
    ⟨FiniteCoverTheory.Cells.isOpenProfile_strip (h0 i).le .., fun {z} k => by
      obtain ⟨j, a, n⟩ := Comb.exists_of_marked k
      exact indicator_of_notMem (fun x => by linarith [x.1, a.2, c.apart (lower n).1, c.ℓ_pos]) _,
      by rw [Comb.marking_ψ, Comb.mass_profile, FiniteCoverTheory.Cells.mass_strip (le_add_of_nonneg_right (by positivity))]; push_cast; linarith⟩ cost
  by_contra none
  refine ((likely p good conj _ fun v H value => none ?_).trans (mul_le_mul_of_nonneg_left rare N.cast_nonneg)).not_gt ?_
  · have pos : Z.pos (P.θ (p, v) ^ r) = r * log p := by simp
    have H := H r r0 m.y 1 (b ^ 2) (by positivity) cell norm
    rw [← pos] at H
    refine ⟨_, _, ?_, by obtain ⟨y, rfl⟩ := isConj_iff.1 conj; simp [Z.pos_mul, P.pos_cls], value, H⟩
    calc _ ≤ C₁ * (3 * b * 1 / b ^ 2 + b ^ 2 * (log p / toleranceBound b) * (ε * log p + (2 * b + 2 : ℕ) * ε)) := by gcongr; exacts [c.w_le, hε i]
      _ ≤ C₁ * (3 * b * 1 / b ^ 2 + (b : ℝ)⁻¹) := by gcongr; linarith
      _ = 4 * C₁ / b := by field_simp; ring
  · rw [← mul_div_assoc, div_lt_one (exp_pos _)]
    have K : 0 ≤ N * (Q * (Q ^ 11) ^ C₀ * Q ^ C₁) := by positivity
    calc _ = N * (Q * (Q ^ 11) ^ C₀ * Q ^ C₁) * exp (C₀ * A ^ i.1) := by rw [exp_nat_mul]; ring
      _ < exp ((A - C₀) * A ^ i.1) * exp (C₀ * A ^ i.1) := by gcongr; nlinarith [add_one_le_exp ((A - C₀) * A ^ i.1), A1 i]
      _ = exp (A ^ (i.1 + 1)) := by rw [← exp_add]; ring_nf

theorem proposition75 : ∀ᶠ C in atTop, ∀ M, Proposition75 P.toLocal S.f S.a (S.strength M) C := by
  obtain ⟨C₀, cheapMark, isBoundedTestFunction_comp, probe⟩ := (S.representation_mark_bound.and (S.isBoundedTestFunction_test.and S.eventually_strip_isTestProfile)).exists
  obtain ⟨C₁, passes⟩ := P.passes_at
  obtain ⟨C₂, lean⟩ := S.lean_le
  filter_upwards [eventually_ge_atTop (2 * C₀ + 2 * C₂ + 8 * C₁ + 100)] with C large M p good b Cb
  have δ := tolerance_pos₂ (b := b) (by omega)
  obtain ⟨Q₁, w₁, δ₁⟩ := ((eventually_ge_atTop (2 * b + 2 : ℝ)).and (eventually_inv_le' δ)).exists
  have two : 2 ≤ Q₁ := le_trans (by simp) w₁
  obtain ⟨c, h, Q₂, rfl, ℓ, H⟩ := S.exists_comb good C₀ (passes p good) (b := b) (by omega) (lt_min δ (by positivity : 0 < (Q₁ ^ C₀)⁻¹))
  obtain ⟨Q, B, l₁, l₂, mass⟩ := (c.eventually_bounded'.and <| (eventually_ge_atTop Q₁).and <| (eventually_ge_atTop Q₂).and
    (eventually_all.2 fun i => eventually_inv_le' (mul_pos (H i).2.1 c.ℓ_pos))).exists
  have P0 : 0 < log p := log_pos (by exact_mod_cast p.2.one_lt)
  have Q0 := B.pos
  have b0 := c.b_pos
  have l₃ : Q ≤ Q ^ 11 := le_self_pow₀ (by linarith) (by simp)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨N, N2, level, long, far, high⟩ := ((eventually_ge_atTop 2).and <| (eventually_ge_atTop (c.b ^ C₂)).and <|
    (cast.eventually_ge_atTop ((Q ^ 11) ^ C₀)).and <| ((cast.atTop_mul_const P0).eventually_ge_atTop (Q * (Q ^ 11) ^ C₀ * Q ^ C₂)).and
      ((cast.atTop_mul_const P0).eventually_ge_atTop (3 * log Q))).exists
  refine ⟨c, N, rfl, by omega, fun r Nr z conj k u n Nn legs cap tame afford strong entropy small few audible => ?_⟩
  have pos : N * log p ≤ Z.pos z := by
    obtain ⟨y, rfl⟩ := isConj_iff.1 conj; simpa [Z.pos_mul, P.pos_cls, P0] using Nr
  have cheap (Q') (l : Q' ∈ Icc 2 (Q ^ 11)) : (S.mark (M n) k k.bits).IsStepwiseBoundedMark C₀ Q' :=
    have := two_pos.trans_le l.1
    cheapMark _ (by omega) l.1 le_rfl cap.2 tame (afford.imp id fun a => .inr (a.1.of_le (by positivity) ((pow_le_pow_left₀ this.le l.2 _).trans long)))
  have fin : {q ∈ deviatingPrimes P.toLocal S.f k (toleranceBound c.b * k.cap) (range u.u) | log q ≤ Z.pos z + N * log p}.Finite :=
    ((finite_Iic ⌊exp (Z.pos z + N * log p)⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset fun q a => Nat.le_floor (le_exp_of_log_le a.2)
  rw [ncard_eq_toFinset_card _ fin] at few
  suffices a : c.strength (S.mark (M n) k k.bits) - c.strength c.free ≤ 2 * (C₂ / c.b + 4 * C₁ / c.b) + 8 * c.b ^ 2 * toleranceBound c.b by
    have e : 2 * (C₂ : ℝ) + 8 * C₁ + 8 < C := by exact_mod_cast (by omega : 2 * C₂ + 8 * C₁ + 8 < C)
    rw [Comb.strength_free (P := P)] at a
    refine lt_irrefl (0 : ℝ) ?_
    linear_combination strong + a + 8 * c.pow_mul_tol_le (i := 2) (j := 1) (by simp) + div_lt_div_of_pos_right e b0
  refine c.strength_sub_le 1 _ _ le_rfl fun i t => ?_
  obtain ⟨ξ, h0, thin, H⟩ := H i
  obtain ⟨θ, e, error, same, value, passes⟩ := H (S.mark (M n) k k.bits) t (fun Q' l => cheap Q' ⟨l.1, l.2.trans (l₂.trans l₃)⟩) (S.cellIn_mark ..)
    (fun z => pow_le_one₀ (by simp) (S.mark_norm_le _ le_rfl z)) r (by omega) z conj
  have lower {j} (a : c.interpolatedMark 1 (S.mark (M n) k k.bits) c.free i j ≠ c.free) : j < i ∧ c.interpolatedMark 1 (S.mark (M n) k k.bits) c.free i j = S.mark (M n) k k.bits := by
    unfold Comb.interpolatedMark at a ⊢; split_ifs at a ⊢ with _ l
    exacts [absurd rfl a, ⟨l, rfl⟩, absurd rfl a]
  have zero := S.mark_eq_zero (M n) (U := k.bits) ReadingData.cap_none
  have h₁ := le_min_iff.1 ((le_mul_of_one_le_right h0.le (by simp)).trans thin)
  have ξθ : c.ξ i ≤ Z.pos θ := by linarith [(abs_le.1 (B.abs_le i)).2]
  have θ0 := ξ.trans ξθ
  rw [← same] at legs
  rw [← zero] at passes
  rw [Comb.lean_const (by simp) (x := c.free) rfl, ← Comb.lean_const (t := t) (c.interpolatedMark_self (i := i) 1 (S.mark (M n) k k.bits) c.free) (a := 0) zero]
  refine (lean (M n) (κ := k.cap) (k' := .none) (E := fin.toFinset) (R := Q * (Q ^ 11) ^ C₀)
    ⟨B, ⟨Finset.Iio i, fun j a => by simpa using (lower a).1, le_trans (by gcongr; simp) (thin.trans (min_le_left ..))⟩,
      ⟨h0, by linarith [h₁.1, tolerance_le_half c.two_le]⟩, mass i, probe _ two (tolerance_le_half c.two_le) ⟨ℓ ▸ δ₁, c.ℓ_le⟩ ⟨h0, h₁.2⟩,
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)), ?_⟩
    (by omega) (level.trans (Nn.trans n.lt_two_pow_self.le)) (le_trans (by gcongr; omega) legs) (by linarith [add_one_le_exp (Z.pos θ)]) ξ
    (.inr (few.trans_eq (by rw [same]) |>.trans (le_mul_of_one_le_left (exp_pos (Z.pos θ / 2)).le one_le_two))) cap.1 le_rfl tame (fun l => l.elim)
    ⟨.inl ReadingData.cap_none, fun _ _ _ => funext fun l => l.elim, by simpa, small, value ▸ audible, ReadingData.silent_none (mul_pos δ cap.1).le⟩
    (fun M' norm => ?_) (fun j a => ⟨k, .inl rfl, (lower a).2, fun q loud near => fin.mem_toFinset.2 ⟨loud, ?_⟩⟩) passes).trans (by gcongr)
  · refine (Comb.nearBdl_poly (Q := Q ^ 11) (C := C₀) (by positivity) fun j a => ?_).mono (by gcongr; exact B.J)
      ((mul_le_mul_of_nonneg_right B.J (by positivity)).trans_eq (by field_simp))
    rw [(lower a).2]
    exact ⟨cheap _ ⟨by linarith, le_rfl⟩, (B.mono l₃).bounds ⟨by simp, le_trans (by simpa using B.b) l₃⟩ j⟩
  · refine (isBoundedTestFunction_comp M' (by omega) two ?_ (le_trans ?_ legs) (afford.imp id fun a => .inr (a.2.of_le
      ((pow_le_pow_left₀ (by positivity) (l₁.trans l₃) _).trans long)))).truncatedHeightBoundPrice_cellFlag ((S.cellIn_test M' _).mono fun _ => And.right) norm
      ⟨by exact_mod_cast (by omega : 1 ≤ 2 * c.b + 2), by simpa using w₁⟩ ⟨h0, h₁.2⟩ ⟨ℓ ▸ δ₁, c.ℓ_le_half⟩ (one_le_pow₀ (by exact_mod_cast b0))
    · rw [Push.bits, entropy]; exact le_mul_of_one_le_left (div_nonneg cap.1.le (by positivity)) (by linarith)
    · rw [abs_of_nonneg (add_nonneg ξ θ0)]
      calc _ ≤ C₀ * S.a * (Z.pos θ + Z.pos θ) := by gcongr
        _ = (2 * C₀ : ℕ) * S.a * Z.pos θ := by push_cast; ring
        _ ≤ _ := by gcongr; omega
  · have := (abs_le.1 near).2
    linarith [(abs_le.1 (B.abs_le i)).2, (abs_le.1 (B.abs_le j)).1, c.ℓ_le_half, B.one_le_log]

end Scene
end FiniteCoverTheory.Isolation
