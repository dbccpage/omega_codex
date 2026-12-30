import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.Averages


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
open Finset Real
theorem evQ (K m : ℕ) {δ : ℝ} (h : 0 < δ) : ∀ᶠ Q : ℕ in atTop, ∀ t, t = log Q → K ≤ log t ∧ log t ^ m ≤ √t ∧ 1 ≤ t ∧ ∀ M : ℕ, M ≤ log t ^ m → t ^ M ≤ (Q : ℝ) ^ δ := by
  have a := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [a.eventually ((tendsto_log_atTop.eventually_ge_atTop (K : ℝ)).and ((isLittleO_pow_log_id_atTop (n := m * 2)).eventuallyLE.and
    (((isLittleO_pow_log_id_atTop (n := m + 1)).bound h).and (eventually_ge_atTop 1)))), eventually_gt_atTop 0] with Q ⟨a, b, c, d⟩ Q0 t e
  simp only [Function.comp, ← e, id, norm_eq_abs] at a b c d
  have t0 : 0 < t := by linarith
  rw [abs_of_pos t0] at b c
  refine ⟨a, le_sqrt_of_sq_le (pow_mul (log t) m 2 ▸ (le_abs_self _).trans b), d, fun M l => ?_⟩
  rw [rpow_def_of_pos (Nat.cast_pos.2 Q0), ← e, ← exp_log (pow_pos t0 M), log_pow, exp_le_exp, mul_comm t]
  exact (mul_le_mul_of_nonneg_right l (log_nonneg d)).trans ((pow_succ _ _).ge.trans ((le_abs_self _).trans c))
theorem readsInMean_mono {A : Arith} {w} {𝒮 : PrimeJetSystems A w} {𝒬 a b j V e e' y} (h : ReadsInMean 𝒮 𝒬 a b j V e y) (l : e ≤ e') : ReadsInMean 𝒮 𝒬 a b j V e' y :=
  let ⟨f, a, b, c⟩ := h; ⟨f, a, b.trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)), c⟩
theorem div_pow_le_div_pow_of_le {t x : ℝ} (t0 : 0 ≤ t) (h : 1 ≤ x) {c c' : ℕ} (l : c ≤ c') : t / x ^ c' ≤ t / x ^ c :=
  div_le_div_of_nonneg_left t0 (by positivity) (pow_le_pow_right₀ h l)
structure Hy (w C c : ℕ) (ε : ℝ) (Q : ℕ) (t a T : ℝ) (L β i j : ℕ) (𝒬 𝓛 : Finset Nat.Primes) : Prop where
  ht : t = log Q
  a₁ : t ^ C ≤ a
  a₂ : a ≤ t ^ c
  aT : a ≤ T
  ij : i + j ≤ w
  QL : Q ^ (2 * w + 2) ≤ L
  Lβ : L ^ 8 * Q ^ (2 * j) ≤ β
  βQ : β ≤ Q ^ c
  q : PrimesInRange Q (c * Q) 𝒬
  l : PrimesInRange L (2 * L) 𝓛
  hT : T * Q ^ ε ≤ min Q 𝒬.card
  card : Q ^ (w + 2) ≤ 𝓛.card
structure Fa (w C c K Q : ℕ) (t a T : ℝ) (L β : ℕ) : Prop where
  hK : (K + 200 + 80 * w + c + c ^ w : ℕ) ≤ log t
  lt : log t ≤ t
  ta : t ≤ a
  TQ : T * t ^ (C + 1) ≤ Q
  tQ : t ^ 20 ≤ Q
  Q7 : 7 ≤ Q
  cQ : c * Q ≤ Q ^ 2
  QL : Q ≤ L
  L8 : 2 * (2 * L) ^ 2 ≤ L ^ 8
  Lβ : L ^ 8 ≤ β
  lβ : log β ≤ log t * t
  lL : log (2 * L : ℕ) ≤ log t * t
  bQ : ∀ r < w, Q ^ r * T * t ^ (C + 1) ≤ Q ^ w
theorem eventually_numeric_bounds (w C c K : ℕ) {ε : ℝ} (h : 0 < ε) (C0 : C ≠ 0) : ∀ᶠ Q : ℕ in atTop, ∀ {t a T L β i j 𝒬 𝓛}, Hy w C c ε Q t a T L β i j 𝒬 𝓛 → Fa w C c K Q t a T L β := by
  filter_upwards [evQ (K + 200 + 80 * w + c + c ^ w) 1 one_pos, evQ (C + 1) 1 h, eventually_ge_atTop (c + 7)] with Q e₁ e₂ Q7 t a T L β i j 𝒬 𝓛 H
  obtain ⟨a₁, -, t1, a₂⟩ := e₁ t H.ht
  obtain ⟨b₁, -, -, b₂⟩ := e₂ t H.ht
  have ta : t ≤ a := (le_self_pow₀ t1 C0).trans H.a₁
  have TQ : T * t ^ (C + 1) ≤ Q := (mul_le_mul_of_nonneg_left (b₂ _ (by simpa using b₁)) (by linarith [H.aT])).trans (H.hT.trans (Nat.cast_le.2 (min_le_left _ _)))
  have QL : Q ≤ L := (Nat.le_self_pow (by omega) _).trans H.QL
  have L8 : 2 * (2 * L) ^ 2 ≤ L ^ 8 := by
    calc _ ≤ 2 ^ 6 * L ^ 2 := by nlinarith
      _ ≤ L ^ 6 * L ^ 2 := by gcongr; omega
      _ = _ := by ring
  have Lβ : L ^ 8 ≤ β := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans H.Lβ
  have L2 : 2 * L ≤ β := le_trans (by nlinarith) (L8.trans Lβ)
  have lβ : log β ≤ log t * t := (log_le_log (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 H.βQ)).trans (by
    rw [Nat.cast_pow, log_pow, ← H.ht]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (by omega)).trans a₁) (by linarith))
  refine ⟨a₁, log_le_self (by linarith), ta, TQ, by simpa using a₂ 20 (((Nat.cast_le.2 (by omega)).trans a₁).trans (pow_one _).ge), by omega, by nlinarith, QL, L8, Lβ, lβ,
    (log_le_log (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 L2)).trans lβ, fun r l => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left TQ (by positivity)).trans ((pow_succ _ _).ge.trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega)) l))
section
variable {w C c K Q : ℕ} {t a T : ℝ} {L β : ℕ} (F : Fa w C c K Q t a T L β)
include F
theorem Fa.n {x : ℕ} (h : x ≤ K + 200 + 80 * w + c + c ^ w) : x ≤ log t := (Nat.cast_le.2 h).trans F.hK
theorem Fa.l : 200 ≤ log t ∧ 200 ≤ t ∧ log t * t ≤ t ^ 2 ∧ (1 : ℝ) ≤ Q ∧ ∀ r, a ≤ Q ^ r * a := by
  have a₁ : (200 : ℝ) ≤ log t := by exact_mod_cast F.n (x := 200) (by omega)
  have a₂ := F.lt
  have Q1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by linarith [F.Q7])
  exact ⟨a₁, by linarith, by nlinarith, Q1, fun r => le_mul_of_one_le_left (by linarith [F.ta]) (one_le_pow₀ Q1)⟩
theorem Fa.b (aT : a ≤ T) {r} (l : r < w) {x : ℝ} (h : x ≤ t ^ (C + 1)) : Q ^ r * T * x ≤ Q ^ w :=
  (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (by linarith [F.ta, F.l.2.1]))).trans (F.bQ r l)
end
variable {A : Arith} {dg : Degree A} {𝒮₁ : PrimeJetSystems A 1}
theorem comp {Ck} (k : HeightReductionLaws dg Ck) (hV : JetWindowLiftStatement) (𝒮₁ : PrimeJetSystems A 1) : ∃ C₀, ∀ (w C c c' : ℕ) (ε : ℝ), C₀ ≤ C → 0 < ε → ∀ᶠ Q : ℕ in atTop,
    ∀ {t a T L β i j 𝒬 𝓛}, Hy w C c ε Q t a T L β i j 𝒬 𝓛 → ∀ l I', ∃ U, Disjoint U I' ∧ ∃ v : ℕ → A.M.F, ∀ r < j, (v r).mean = 0 ∧
      Lo dg (insert (nm β l) U) (Q ^ (w + 1)) (t ^ C) (v r) ∧ ReadsInMean 𝒮₁ 𝓛 (Q ^ (i + r) * a) (Q ^ (i + r) * T) 1 (iv (coord β l)) (t / log t ^ c') (v r) := by
  obtain ⟨C₀, h⟩ := hV dg 𝒮₁
  refine ⟨2 * C₀ + 1, fun w C c c' ε hC e0 => ?_⟩
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (h (c' + c + 1) ((c + 1 : ℕ) : ℝ)⁻¹ (by positivity))
  filter_upwards [eventually_numeric_bounds w C c 0 e0 (by omega), eventually_ge_atTop L₀] with Q e₁ e₂ t a T L β i j 𝒬 𝓛 H l I'
  have F := e₁ H
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have QL : (Q : ℝ) ≤ L := Nat.cast_le.2 F.QL
  have tL : t ≤ log L := H.ht ▸ log_le_log (by linarith) QL
  have Lt : log L ≤ log t * t := (log_le_log (by linarith) (Nat.cast_le.2 (by omega))).trans F.lL
  have RL : log L ^ C₀ ≤ t ^ C := (pow_le_pow_left₀ (by linarith) (Lt.trans l₃) _).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have LQ : (L : ℝ) ^ ((c + 1 : ℕ) : ℝ)⁻¹ ≤ Q := by
    rw [rpow_inv_le_iff_of_pos L.cast_nonneg Q.cast_nonneg (by positivity), rpow_natCast]
    exact_mod_cast ((Nat.le_self_pow (by omega) _).trans F.Lβ).trans (H.βQ.trans (Nat.pow_le_pow_right (by linarith [F.Q7]) c.le_succ))
  have b : ∀ r < j, (Q : ℝ) ^ (i + r) * T ≤ Q ^ w := fun r m => by simpa using F.b H.aT (r := i + r) (by linarith [H.ij]) (one_le_pow₀ (by linarith))
  choose! v U d lo me rd using fun r (m : r < j) => h L (e₂.trans F.QL) _ _ _ β 𝓛 rfl ((RL.trans H.a₁).trans (l₄ (i + r)))
    (mul_le_mul_of_nonneg_left H.aT (by positivity)) F.Lβ (H.βQ.trans ((Nat.pow_le_pow_left F.QL _).trans (Nat.pow_le_pow_right (by linarith [F.Q7, F.QL]) (by omega)))) H.l (by
      rw [mul_comm 2, rpow_mul L.cast_nonneg, rpow_two]
      refine le_trans ?_ (Nat.cast_le.2 H.card)
      rw [Nat.cast_pow, pow_add _ w]; gcongr; exact b r m) l I'
  refine ⟨(range j).biUnion U, (disjoint_biUnion_left _ _ _).2 fun r m => d r (mem_range.1 m), v, fun r m => ⟨me r m, k.lo_mono _ _ _ _ _ _ _
    (insert_subset_insert _ (subset_biUnion_of_mem U (mem_range.2 m))) (by rw [pow_succ _ w]; gcongr; exact b r m) RL (lo r m), readsInMean_mono (rd r m) ?_⟩⟩
  calc _ ≤ log t * t / log t ^ (c' + c + 1) := by gcongr
    _ = t / log t ^ (c' + c) := by field_simp; ring
    _ ≤ _ := div_pow_le_div_pow_of_le (by linarith) (by linarith) (by omega)
theorem nu {s x J : ℝ} {j w c c₁ c₀ : ℕ} (x1 : 200 ≤ x) (wx : 80 * (w : ℝ) ≤ x) (jw : j + 1 ≤ w) (Jx : J ≤ x ^ c₁) (J0 : 0 ≤ J) (c0 : c + 2 ≤ c₀)
    (xs : x ^ (3 * c₁ + c + 3) ≤ s) {e B X} (he : e = s / x ^ (3 * c₁ + c + 3)) (hB : B = s * x ^ (c₁ + 1)) (hX : X = s ^ 2 / x ^ (c₁ + c + 1)) :
    1 ≤ e ∧ 4 * (j + 1) * e ≤ B ∧ 2 * (J + 1) * w * s ^ 2 ≤ B ^ 2 ∧ B ≤ s ^ 2 ∧ 40 * (J + 1) * (j + 1) * (B * e) ≤ X ∧
      (20 * (J + 1) * (j + 1) * e) ^ 2 ≤ X ∧ s * x ≤ B ∧ 2 * w * s ^ 2 ≤ (s * x / 8) ^ 2 ∧ X + 2 * (s * x / 8) * (s / x ^ c₀ + s / x ^ c₀) ≤ s ^ 2 / x ^ c := by
  have x0 : 0 < x := by linarith
  have p := fun n => one_le_pow₀ (n := n) (show 1 ≤ x by linarith)
  have s0 : 0 < s := by linarith [p (3 * c₁ + c + 3)]
  have jw' : (j + 1 : ℝ) ≤ w := by exact_mod_cast jw
  have j0 := j.cast_nonneg (α := ℝ)
  have a₁ : 40 * (J + 1) * w ≤ x ^ (c₁ + 1) := by rw [pow_succ]; nlinarith [p c₁]
  have a₂ : 40 * (J + 1) * (j + 1) ≤ x ^ (c₁ + 1) := le_trans (by gcongr) a₁
  have e1 : 1 ≤ e := he ▸ (one_le_div (by positivity)).2 xs
  have es : e ≤ s := he ▸ div_le_self s0.le (p _)
  have a₃ : x ^ (c₁ + 1) * (B * e) = X := by rw [he, hB, hX]; field_simp; ring
  have a₄ : x ≤ x ^ (c₁ + 1) := le_self_pow₀ (by linarith) (by omega)
  have a₅ : x ^ (c₁ + 1) ≤ s := (pow_le_pow_right₀ (by linarith) (by omega)).trans xs
  have a₆ : s ^ 2 / x ^ (c + 1) ≤ s ^ 2 / x ^ c / 2 := by rw [pow_succ x, ← div_div]; gcongr; linarith
  have a₇ := div_pow_le_div_pow_of_le (sq_nonneg s) (show 1 ≤ x by linarith) (show c + 1 ≤ c₁ + c + 1 by omega)
  have a₈ := mul_le_mul_of_nonneg_left (div_pow_le_div_pow_of_le s0.le (show 1 ≤ x by linarith) c0) (mul_pos s0 x0).le
  rw [show s * x * (s / x ^ (c + 2)) = s ^ 2 / x ^ (c + 1) by field_simp; ring] at a₈
  have a₉ : 0 ≤ s ^ 2 / x ^ (c + 1) := by positivity
  generalize x ^ (c₁ + 1) = y at *
  have y0 : 0 < y := by linarith
  have Jj := mul_nonneg J0 j0
  refine ⟨e1, hB ▸ (mul_comm _ _).trans_le (mul_le_mul es (by linarith) (by positivity) s0.le), ?_, by nlinarith, ?_, ?_, by nlinarith, ?_, by linarith⟩
  · rw [hB, mul_pow, mul_comm (s ^ 2)]; gcongr; nlinarith
  · rw [← a₃, hB]; gcongr
  · calc _ ≤ (y * e) ^ 2 := by gcongr; linarith
      _ = y * (e * y * e) := by ring
      _ ≤ _ := by rw [← a₃, hB]; gcongr
  · rw [show (s * x / 8) ^ 2 = x * x / 64 * s ^ 2 by ring]; gcongr; nlinarith
end Gh

end JetModuleSystems.U
