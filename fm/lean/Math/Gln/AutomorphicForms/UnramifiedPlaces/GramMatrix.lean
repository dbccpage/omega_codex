import Gln.AutomorphicForms.UnramifiedPlaces.HodgeRiemannData
import Gln.AutomorphicForms.UnramifiedPlaces.IntersectionNumbers

noncomputable section
namespace UnramifiedPlaces
open GaussianTensorProducts GaussianTensorProducts.WeilInequalityCycles Grand Grand.Limit Real Theory Finset Filter ComplexConjugate Number

theorem polar_tilt {Λ : Type} [Fintype Λ] (c : ℝ) (χ : ℝ → ℝ) (q : ℕ) (l : Λ → ℂ) (α β : ℝ) :
    polar q l (fun s => -2 * c * (1 + exp (-s)) * χ (s - α)) (fun s => -2 * c * (1 + exp (-s)) * χ (s - β)) =
      (4 * c ^ 2 : ℝ) * polar q l (fun s => (1 + exp (-s)) * χ (s - α)) (fun s => (1 + exp (-s)) * χ (s - β)) := by
  rw [polar, polar, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [mul_left_comm, ← Complex.ofReal_mul, overlap, overlap, ← MeasureTheory.integral_const_mul]
  refine congrArg (fun f : ℝ → ℝ => (∑ a, l a ^ j) * ((∫ σ, f σ : ℝ) : ℂ)) (funext fun σ => ?_)
  ring

theorem coefficient_eq {c d : ℝ} (e : d * c = 1) (v w : ℝ) (m : ℕ) :
    -2 * d * ((-1) ^ (1 + m - 1) * v) * w * (4 * c ^ 2) = (-1) ^ (1 + m) * (c * (8 * v * w)) := by
  rw [Nat.add_sub_cancel_left, pow_add, pow_one]
  linear_combination (-8 * c * (-1) ^ m * v * w) * e

theorem norm_sub_le_add {d g u w : ℂ} {M : ℝ} (m : ‖d - g - u‖ ≤ M) (e : u = w) : ‖d - w‖ ≤ ‖g‖ + M := by
  rw [← e, show d - u = g + (d - g - u) by ring]
  exact norm_add_le_of_le le_rfl m

theorem term_le {ε K m : ℝ} {u d p : ℂ} (sq : ε * ε = 1) (one : ‖u‖ ≤ 1) (h : ‖d - (ε * K : ℝ) * p‖ ≤ m) : ε * (u * d).re ≤ K * (u * p).re + m := by
  have e : ε * (u * d).re - K * (u * p).re = ((ε : ℂ) * (u * (d - (ε * K : ℝ) * p))).re := by
    rw [Complex.re_ofReal_mul, mul_sub u, mul_left_comm u, Complex.sub_re, Complex.re_ofReal_mul]
    linear_combination K * (u * p).re * sq
  have o : ‖(ε : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 sq.le
  have l := (Complex.re_le_norm _).trans (norm_mul_le_of_le o (norm_mul_le_of_le one h))
  linarith

theorem form_le {ε K m₁ m₀ m : ℝ} {a b d₁ d₀ d p₁ p₀ p : ℂ} (sq : ε * ε = 1) (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2)
    (h₁ : ‖d₁ - (ε * K : ℝ) * p₁‖ ≤ m₁) (h₀ : ‖d₀ - (ε * K : ℝ) * p₀‖ ≤ m₀) (h : ‖d - (ε * K : ℝ) * p‖ ≤ m) :
    ε * (‖a‖ ^ 2 * d₁.re + ‖b‖ ^ 2 * d₀.re + 2 * (conj a * b * d).re) ≤
      K * (‖a‖ ^ 2 * p₁.re + ‖b‖ ^ 2 * p₀.re + 2 * (conj a * b * p).re) + (m₁ + m₀ + 2 * m) := by
  have one {z : ℂ} (k : ‖z‖ ≤ 1 / 2) : ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z]
  have cross : ‖conj a * b‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have k₁ := term_le sq (one ha) h₁
  have k₀ := term_le sq (one hb) h₀
  have k := term_le sq cross h
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at k₁ k₀
  linarith

theorem ratio_le {r s c W M : ℝ} (pos : 0 < r) (one : 1 ≤ s) (dom : r * s ≤ c) (h : -(2 * s + M) ≤ c * W) : -(2 + |M|) ≤ r * W := by
  obtain z | z := le_total 0 W
  · linarith [mul_nonneg pos.le z, abs_nonneg M]
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le one)
  have a := mul_le_mul_of_nonpos_right dom z
  have b := mul_le_mul_of_nonneg_right one (abs_nonneg M)
  linarith [le_abs_self M]

theorem nonneg_of_eventually {ι : Type} {l : Filter ι} [l.NeBot] {r : ι → ℝ} {w G K : ℝ} (top : Tendsto r l atTop) (pos : 0 < w)
    (h : ∀ᶠ i in l, K ≤ r i * (w * G)) : 0 ≤ G := by
  refine not_lt.1 fun neg => ?_
  obtain ⟨i, a, b⟩ := (h.and ((top.atTop_mul_const_of_neg (mul_neg_of_pos_of_neg pos neg)).eventually (eventually_lt_atBot K))).exists
  exact a.not_gt b

variable {I P ι : Type} {n N : I → ℕ} [Fintype I] [DecidableEq I] [Setting I n P] [Nonempty I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {q : ℕ} {R C : ι → ℝ} {𝒯 : Theory R P} {S : ι → Finset ℕ} {T : Bool → ℝ} {χ : ℝ → ℝ}
  {B : Bool → Slot n → ι → P → ℝ} {y : Bool → Slot n → ι → Cls P}

theorem Signed.gram [(Polar.large R).NeBot] (h : Signed F ρ q C 𝒯 S (fun σ _ => T σ) (fun _ _ => χ) B y) (f : Forms N 𝒯 F A ρ v)
    (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S) (pr : q.Prime) (mem : ∀ i, q ∈ S i) (pos : 0 < v) (ar : Around (ρ / 2) 0 χ) (lip : Number.Lip R fun _ => χ)
    (le : T false ≤ T true) {p : Bool → Bool → ℂ}
    (hp : ∀ σ τ, polar q (eigen A q) (fun s => (1 + exp (-s)) * χ (s - T σ)) (fun s => (1 + exp (-s)) * χ (s - T τ)) = p σ τ)
    {a b : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2) :
    0 ≤ ‖a‖ ^ 2 * (p true true).re + ‖b‖ ^ 2 * (p false false).re + 2 * (conj a * b * p true false).re := by
  have d := h.sides (fun σ => .const _) (fun _ _ => ar) fun _ => lip
  obtain ⟨L, Q, c, x, bQ, one, bc, first, dom, hx, ev⟩ := h.sign
  have near := numbers (L := L) (x := x) (α := site n q fun σ _ => T σ) d f s pr mem bQ one bc Prod.mk (fun _ _ _ => rfl) (fun _ _ _ => first _ _) hx
  obtain ⟨ω, ⟨st, o, e, k, sign⟩, near⟩ := (ev.and near).exists
  have z (i) : 0 < c i := (exp_pos _).trans_le (first (true, 0) i)
  have key (σ τ) (l : T τ ≤ T σ) : ∃ M, ∀ i, ‖deg (star (y σ 0 i - o σ 0 i + e σ 0 i + x σ 0 i) * (y τ 0 i - o τ 0 i + e τ 0 i + x τ 0 i)) -
      ((-1) ^ half n * (c i * (8 * v * log q)) : ℝ) * p σ τ‖ ≤ ‖deg (star (y σ 0 i) * y τ 0 i)‖ + M := by
    obtain ⟨M, m⟩ := near st o e k σ τ 0 0 fun _ => add_le_add l le_rfl
    refine ⟨M, fun i => norm_sub_le_add (m i) ((congrArg _ (polar_tilt (c i) χ ..)).trans ?_)⟩
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, hp]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    exact congrArg (fun r : ℝ => (r : ℂ) * p σ τ) (coefficient_eq (inv_mul_cancel₀ (z i).ne') ..)
  obtain ⟨M₁, m₁⟩ := key true true le_rfl
  obtain ⟨M₀, m₀⟩ := key false false le_rfl
  obtain ⟨M, m⟩ := key true false le
  have w : 0 < 8 * v * log q := mul_pos (by linarith) (log_pos (Nat.one_lt_cast.2 pr.one_lt))
  have sq : (-1 : ℝ) ^ half n * (-1) ^ half n = 1 := by rw [← mul_pow]; simp
  have top : Tendsto (fun i => big (R i)) (Polar.large R) atTop := tendsto_comap
  refine nonneg_of_eventually (K := -(2 + |M₁ + M₀ + 2 * M|)) top w ((sign b a hb ha).mono fun i sign => ?_)
  have main := (sign.trans_eq (congrArg _ (re_deg_pair ..))).trans (form_le sq ha hb (m₁ i) (m₀ i) (m i))
  have dom := dom i
  have g (σ τ) := norm_nonneg (deg (star (y σ 0 i) * y τ 0 i))
  simp only [Fintype.sum_bool] at dom
  refine ratio_le (big_pos _) ?_ dom ?_
  · linarith [g true true, g true false, g false true, g false false, abs_nonneg (C i)]
  rw [← mul_assoc]
  linarith [g true true, g true false, g false true, g false false, abs_nonneg (C i), le_abs_self (C i)]

end UnramifiedPlaces
