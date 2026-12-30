import Gln.GaussianModel.AllRanks.Volume.SystemEnlargement
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SpanFlows

noncomputable section

namespace Grand.Volume

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass _root_.Grand.Count Filter Topology Toric
open Lower (pairSys)
open scoped Pointwise

theorem exists_walk {ρ : ℝ} (p : 0 < ρ) (l : ρ ≤ 1) (c : ℕ) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ L : ℕ in atTop, ∀ (f : ℕ → ℕ → ℝ) (R : ℕ), (∀ j s, 0 ≤ f j s) →
    (∀ s ≥ R, 1 ≤ f 0 s) → (∀ j s, (1 - ρ) * f j s + ρ * f j (s + L) ≤ f (j + 1) (s + c)) → ∀ j s, 1 - θ ^ s * (1 / θ ^ c + θ ^ j / θ ^ R) ≤ f j s := by
  obtain ⟨θ, t1, t0, big⟩ := ((eventually_gt_nhds one_pos).and
    (ContinuousAt.eventually_lt (f := fun _ => 1 - ρ) (g := (· ^ (c + 1))) (x₀ := 1) (by fun_prop) (by fun_prop) (by simpa))).exists_lt
  refine ⟨θ, ⟨t0, t1⟩, ?_⟩
  filter_upwards [(((tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).const_mul ρ).const_add (1 - ρ)).eventually_le_const (u := θ ^ (c + 1)) (by simpa)]
    with L drift f R zero start step j
  have ge {a b : ℕ} (h : a ≤ b) : 1 ≤ θ ^ a / θ ^ b := (one_le_div (by positivity)).2 (pow_le_pow_of_le_one t0.le t1.le h)
  induction j with
  | zero =>
    intro s
    rcases le_total R s with h | h
    · exact (sub_le_self _ (by positivity)).trans (start s h)
    · linear_combination zero 0 s + ge h + (by positivity : 0 ≤ θ ^ s / θ ^ c)
  | succ j ih =>
    intro s
    rcases le_total s c with h | h
    · linear_combination zero (j + 1) s + ge h + (by positivity : 0 ≤ θ ^ s * θ ^ (j + 1) / θ ^ R)
    obtain ⟨s, rfl⟩ := le_iff_exists_add'.1 h
    linear_combination step j s + mul_le_mul_of_nonneg_left (ih s) (sub_nonneg.2 l) + ρ * ih (s + L) + θ ^ s * (1 / θ ^ c + θ ^ j / θ ^ R) * drift +
      θ ^ (s + c) / θ ^ c * t1.le

variable {E : Type} [AddCommGroup E] [Module ℚ E] {d : ℕ} {P Q : Val E → ℝ}

theorem vol_smul (Y : Numbers E d) (p : IsToric P) (t : ℚ) : vol Y ((t : ℝ) • P) = t ^ d * vol Y P := by
  simp [vol, Chow.of_ratCast_smul p, smul_pow, mul_div_assoc]

omit [Module ℚ E] in
theorem vol_mono (Y : Numbers E d) (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) : vol Y P ≤ vol Y Q :=
  div_le_div_of_nonneg_right (by simpa using Y.prod_mono (s := .range d) (fun _ _ => p) (fun _ _ => q) fun _ _ => l) (by positivity)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} [Exact k] {I β : Type} {φ : Scaling k} {H : Count.Sizes k}
  {𝒰 : Ultrafilter I} {u : E → I → InvertibleMatrixClass Ω} {ρ Λ : ℝ} {X Y : I → Sys Ω} {U : IsUnits φ H 𝒰 u} {𝓢 : Stable φ H 𝒰 d} {ψ : β → E}

theorem Steps.prod (h : ∀ b, Steps k u 𝓢 X (ψ b) ρ) (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (x : ∀ n, (X n).Over k ⊤) (y : ∀ n, (Y n).Over k ⊤) (p : 0 < Λ) (s : Finset β) :
    (1 - ρ ^ s.card) * 𝓢.hull Y Λ + ρ ^ s.card * 𝓢.hull ((∏ b ∈ s, fun n => pairSys k (u (ψ b) n)) * Y) Λ ≤ 𝓢.hull (X ^ s.card * Y) Λ := by
  induction s using Finset.cons_induction generalizing Y with
  | empty => simp
  | cons b s _ ih =>
    have o n := Lower.over_pairSys (Exact.rich k) (u (ψ b) n)
    replace ih := @ih ((fun n => pairSys k (u (ψ b) n)) * Y) fun n => (o n).mul (y n)
    replace h := h b (X ^ s.card * Y) (fun n => ((x n).pow _).mul (y n)) Λ p
    rw [mul_left_comm _ (X ^ _)] at h
    rw [mul_left_comm (∏ _ ∈ s, _)] at ih
    rw [Finset.prod_cons, Finset.card_cons, pow_succ' X, mul_assoc, mul_assoc]
    linear_combination h + ρ * ih + mul_le_mul_of_nonneg_left (𝓢.hull_le_mul_left (.of_forall y) (Systems.pow (.of_forall x) s.card) p.le) (sub_nonneg.2 r1) +
      ρ * mul_le_mul_of_nonneg_left (𝓢.hull_le_mul_left (.of_forall y) (.of_forall o) p.le) (sub_nonneg.2 (pow_le_one₀ r0 r1 (n := s.card)))

variable [Products Ω] [Unbounded (𝒰 : Filter I)]

namespace IsUnits

theorem Fills.pow {t : ℚ} (h : U.Fills 𝓢 X (t • points P)) (p : IsPolytope P) (z : 0 ≤ t) (m : ℕ) : U.Fills 𝓢 (X ^ m) ((m * t) • points P) := by
  induction m with
  | zero => simpa [p.nonempty] using U.fills_one 𝓢
  | succ m ih => rw [Nat.cast_succ, add_one_mul, (convex_points P).add_smul (by positivity) z, pow_succ]; exact ih.mul h

theorem Fills.exists_reading_le_hull_pow [Fintype β] {W : I → Sys Ω} (w : U.Fills 𝓢 W (points P)) (sum : P = ∑ b, seg (ψ b)) (pos : 0 < vol (U.numbers 𝓢) P)
    (late : ∀ b, ∀ ε > 0, ∃ x, ∀ h ∈ H, ∀ᶠ n in 𝒰, h.matrixSizes (x / u (ψ b) n) ε ε) : ∃ (A : Ω.Sub Unit) (v : ℝ), 0 < v ∧ ∀ᶠ A' in 𝓝 A, (sys ⊤ A').Over k ⊤ ∧
      ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, ∀ Λ > 0, Λ ≤ v * j ^ d → (1 - ε) * Λ ≤ 𝓢.hull (φ.dyadic W m * (fun _ => sys ⊤ A') ^ (Fintype.card β * j)) Λ := by
  have p : IsPolytope P := sum ▸ .sum fun _ _ => isPolytope_seg _
  obtain ⟨ρ, ⟨r0, r1⟩, steps⟩ := U.exists_steps 𝓢 late p (sum ▸ Finset.sum_nonneg fun _ _ => seg_nonneg _) pos
  obtain ⟨θ, ⟨t0, t1⟩, walk⟩ := exists_walk (pow_pos r0 (Fintype.card β)) (pow_le_one₀ r0.le r1) (Fintype.card β)
  obtain ⟨a, walk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually walk).exists
  obtain ⟨X, x⟩ : ∃ X, U.Fills 𝓢 X (((2 : ℚ) ^ a)⁻¹ • points P) := ⟨_, w.flow (by positivity)⟩
  obtain ⟨A, near⟩ := steps (-a) X (by simpa using x)
  have fill (s : ℕ) : U.Fills 𝓢 (W * X ^ s) ((1 + s * (2 ^ a)⁻¹ : ℚ) • points P) := by
    rw [(convex_points P).add_smul zero_le_one (by positivity), one_smul]; exact w.mul (x.pow p (by positivity) s)
  have digits : ∑ b, {0, ψ b} + points P = (2 : ℚ) • points P := by
    simp only [sum, points_sum fun _ => isPolytope_seg _, ← Finset.sum_add_distrib, digits_seg, Finset.smul_sum]
  refine ⟨A, ((2 ^ a)⁻¹) ^ d * vol (U.numbers 𝓢) P, by positivity, near.mono fun A' ⟨o, steps⟩ => ⟨o, fun ε e => ?_⟩⟩
  obtain ⟨N, n, eq⟩ : ∃ N : I → Sys Ω, (∀ n, (N n).Over k ⊤) ∧ (fun _ => sys ⊤ A') = N := ⟨_, fun _ => o, rfl⟩
  simp only [eq] at steps ⊢
  obtain ⟨s, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).mul_const (1 / θ ^ Fintype.card β + 1)).eventually_le_const (u := ε) (by simpa)).exists
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (1 + s * (2 ^ a)⁻¹ : ℚ)] with m big j Λ z le
  have y j s i : ((W * X ^ s * N ^ (Fintype.card β * j)) i).Over k ⊤ := ((fill s).over i).mul ((n i).pow _)
  have key := walk (fun j s => 𝓢.hull (W * X ^ s * N ^ (Fintype.card β * j)) Λ / Λ) j (fun j s => div_nonneg (𝓢.hull_nonneg (.of_forall (y j s)) z.le) z.le)
    (fun s l => ?_) (fun j s => ?_) j s
  · rw [div_self (pow_pos t0 j).ne', le_div_iff₀ z] at key
    grw [← small, key]
    refine (fill s).hull_mul_le (B := (2 ^ m : ℚ) • points P) (by unfold Scaling.dyadic; simpa using w.flow (t := 2 ^ m) (by positivity)) ?_ (fun i => (n i).pow _) z
    rw [← points_smul (by positivity), ← points_smul (by positivity)]
    exact points_mono (smul_le_smul_of_nonneg_right (Rat.cast_le.2 big) (sum ▸ Finset.sum_nonneg fun _ _ => seg_nonneg _))
  · have f := fill s
    rw [← points_smul (by positivity)] at f
    rw [one_le_div z, mul_zero, pow_zero, mul_one, f.hull_eq (p.ratCast_smul (by positivity)) z.le, vol_smul _ p.toric]
    refine le_min (le.trans ?_) le_rfl
    rw [mul_right_comm, ← mul_pow]; push_cast; gcongr; grw [l]; linarith
  · have step := Steps.prod steps r0.le r1 (fun i => (n i).mul (x.over i)) (y j s) z .univ
    have le := (fill (s + 2 ^ a)).hull_mul_le ((Fills.prod (s := .univ) fun b => U.fills_pair 𝓢 (ψ b)).mul (w.mul (x.pow p (by positivity) s)))
      (by rw [← add_assoc, digits, ← (convex_points P).add_smul zero_le_two (by positivity)]; apply Eq.le; congr 1; push_cast; field_simp; ring)
      (Y := N ^ (Fintype.card β * j)) (fun i => (n i).pow _) z
    rw [mul_assoc (∏ _, _)] at le
    rw [Finset.card_univ, show (N * X) ^ Fintype.card β * (W * X ^ s * N ^ (Fintype.card β * j)) = W * X ^ (s + Fintype.card β) * N ^ (Fintype.card β * (j + 1)) by
      simp only [mul_pow, mul_add_one, pow_add, mul_assoc, mul_comm, mul_left_comm]] at step
    linear_combination (step + ρ ^ Fintype.card β * le) / Λ

variable (U 𝓢)

theorem exists_gains_box [Fintype β] (pos : 0 < vol (U.numbers 𝓢) (∑ b, seg (ψ b)))
    (late : ∀ b, ∀ ε > 0, ∃ x, ∀ h ∈ H, ∀ᶠ n in 𝒰, h.matrixSizes (x / u (ψ b) n) ε ε) : ∃ (A : Ω.Sub Unit) (C : ℕ), ∀ᶠ A' in 𝓝 A, (sys ⊤ A').Over k ⊤ ∧
      ∀ t ≥ (1 : ℝ), ∃ s > (0 : ℝ), ∃ p : ℕ, p * s ≤ 2 * Fintype.card β * t ∧ H.Gains d C (φ.flow s (sys ⊤ A') ^ p) t := by
  obtain ⟨W, w, b, bound⟩ := U.exists_fills 𝓢 (.sum fun b _ => isPolytope_seg (ψ b)) (Finset.univ.sum_nonneg fun _ _ => seg_nonneg _)
  obtain ⟨A, v, v0, near⟩ := w.exists_reading_le_hull_pow rfl pos late
  obtain ⟨C, c0, tail⟩ := 𝓢.tail
  obtain ⟨c, c1, cb, c2, cv⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (C * b)).and ((eventually_ge_atTop (2 * C)).and (eventually_ge_atTop (C / v))))).exists
  obtain ⟨C', gains⟩ := Lower.gains_of_meter 𝓢.rich d (c := c) (by positivity)
  refine ⟨A, C', near.mono fun A' ⟨o, read⟩ => ⟨o, fun t t1 => ?_⟩⟩
  obtain ⟨m, read⟩ := (read (c / t) (by positivity)).exists
  have y := (φ.over_flow (2 ^ m)⁻¹ o).pow (Fintype.card β * ⌈2 ^ m * t⌉₊)
  refine ⟨(2 ^ m)⁻¹, by positivity, _, ?_, gains H (fun X Λ => 𝓢.hull (W * fun _ => X) (v * Λ) / v) 1 _ t
    ⟨fun x y a b p => by simpa only [one_mul, div_div, mul_assoc] using (𝓢.isMeter w.systems).ruzsa x y a b (mul_pos v0 p)⟩
    (fun X T Λ x l p => ?_) .one y (by positivity) (by rw [H.tilt_one] <;> positivity) fun Λ p l => ?_⟩
  · grw [Nat.cast_mul, Nat.ceil_le_two_mul (by nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := m)])]
    exact le_of_eq (by field_simp)
  · have := H.tilt_nonneg X (T := T) (by positivity)
    grw [tail _ T _ (v * Λ) (by positivity) (by positivity) ((bound T (by positivity)).mul (Y := fun _ => X) (.of_forall fun _ => ⟨x, le_rfl⟩) (by positivity))]
    linear_combination T ^ d * cv + Λ / T * cb + H.tilt X T * Λ / T * c2 + C * (b + 2 * H.tilt X T) / T * Λ * div_self v0.ne'
  · replace read := read ⌈2 ^ m * t⌉₊ ((2 ^ m) ^ d * (v * Λ)) (by positivity) (by grw [l, ← c1, ← Nat.le_ceil]; exact le_of_eq (by ring))
    have e := 𝓢.hull_dyadic (w.systems.mul (.const y)) m (mul_pos v0 p).le
    rw [φ.dyadic_mul, show φ.dyadic (fun _ : I => φ.flow (2 ^ m)⁻¹ (sys ⊤ A') ^ _) m = (fun _ => sys ⊤ A') ^ (Fintype.card β * ⌈2 ^ m * t⌉₊) by
      ext1; simp [Scaling.dyadic, φ.flow_flow, -Scaling.flow_sys], zpow_natCast] at e
    rw [e, mul_left_comm] at read
    rw [one_mul, le_div_iff₀' v0, mul_left_comm]
    exact le_of_mul_le_mul_left read (by positivity)

theorem exists_gains (p : IsPolytope P) (pos : 0 < vol (U.numbers 𝓢) P) (late : ∀ ψ, ∀ ε > 0, ∃ x, ∀ h ∈ H, ∀ᶠ n in 𝒰, h.matrixSizes (x / u ψ n) ε ε) :
    ∃ (A : Ω.Sub Unit) (C c : ℕ), ∀ᶠ A' in 𝓝 A, (sys ⊤ A').Over k ⊤ ∧ ∀ t ≥ (1 : ℝ), ∃ s > (0 : ℝ), ∃ p : ℕ, p * s ≤ c * t ∧ H.Gains d C (φ.flow s (sys ⊤ A') ^ p) t := by
  obtain ⟨V, -, b⟩ := isPolytope_iff.1 p
  obtain ⟨A, C, h⟩ := U.exists_gains_box 𝓢 (ψ := fun b : V => b.1) (pos.trans_le (vol_mono _ p (.sum fun _ _ => isPolytope_seg _) fun G =>
    have ⟨ψ, m, e⟩ := b G
    e ▸ ((lin_le_seg ψ).trans (Finset.single_le_sum (f := fun b : V => seg b.1) (fun _ _ => seg_nonneg _) (Finset.mem_univ ⟨ψ, m⟩))) G)) fun _ => late _
  exact ⟨A, C, 2 * Fintype.card V, by exact_mod_cast h⟩

end IsUnits

end Grand.Volume
