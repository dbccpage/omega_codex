import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Rays

noncomputable section
namespace FormsAsCovers.Summit.Height
open FormsAsCovers.Graph FormsAsCovers.Infinity
open FormsAsCovers.Near.Copy (slot)
open Grand.Limit (Divisors)
open scoped ComplexConjugate Matrix
variable {k : ℕ} {v : Fin k → ℂ}

theorem len_sq : len v ^ 2 = sqLen v := Real.sq_sqrt (by positivity)
theorem len_pos (h : v ≠ 0) : 0 < len v := Newton.len_pos h
theorem norm_le_len (v : Fin k → ℂ) (i) : ‖v i‖ ≤ len v := Newton.norm_le_len v i
theorem len_smul (c : ℂ) : len (c • v) = ‖c‖ * len v := by simp only [Near.Copy.len_eq_norm, WithLp.toLp_smul, norm_smul]

theorem map_complete {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F) (s t : R) : ∀ m, f (Thom.complete s t m) = Thom.complete (f s) (f t) m
  | 0 => map_one f
  | 1 => rfl
  | m + 2 => by simp only [Thom.complete, map_sub, map_mul, map_complete f s t m, map_complete f s t (m + 1)]

def decode (f : Fin k → Fin k → ℝ) (i j : Fin k) : ℂ := ⟨f j i + f i j, f j i - f i j⟩

theorem decode_eq {f : Fin k → Fin k → ℝ} {m : Fin k → Fin k → ℂ} (star : ∀ i j, m j i = conj (m i j)) (h : ∀ i j, f i j = 2⁻¹ * ((m j i).re + (m j i).im)) (i j) : decode f i j = m i j := by
  apply Complex.ext <;> simp [decode, h, star i j] <;> ring

theorem isCoord_decode {P : Type} [Divisors P] {z : P → ℝ} {u : Fin k → Fin k → P → ℝ} (pz : ∀ q, 0 ≤ z q) (d : ∀ i j, IsDivisor (u i j)) (small : ∀ i j, ∃ C, ∀ q, |u i j q| ≤ C * z q) (i j) :
    IsCoord z fun q => decode (fun a b => u a b q / z q) i j := by
  choose C le using small
  have bound a b q : |u a b q / z q| ≤ |C a b| := by
    rw [abs_div, abs_of_nonneg (pz q)]; exact div_le_of_le_mul₀ (pz q) (abs_nonneg _) ((le a b q).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pz q)))
  have eq a b q : z q * (u a b q / z q) = u a b q := mul_div_cancel_of_imp' fun e => by simpa [e] using le a b q
  exact isCoord_of (fun q => (abs_add_le ..).trans (add_le_add (bound j i q) (bound i j q))) (fun q => (abs_sub ..).trans (add_le_add (bound j i q) (bound i j q)))
    (((d j i).add (d i j)).congr fun _ => by simp only [decode, mul_add, eq]) (((d j i).sub (d i j)).congr fun _ => by simp only [decode, mul_sub, eq])

theorem decode_right (x : Point k) (i j) : decode (fun a b => slot (.inr (true, a, b)) x) i j = ray x.2.1 i j :=
  decode_eq (by simp [ray, mul_comm]) (fun i j => by
    have : (Newton.len x.2.1 : ℂ) ^ 2 = sqLen x.2.1 := mod_cast len_sq
    simp [slot, Thom.slotFunction, Thom.entryP, Thom.entry, ray, this, ← div_eq_mul_inv]; ring) i j

theorem decode_left (x : Point k) (i j) : decode (fun a b => slot (.inr (false, a, b)) x) i j = Thom.sC j x * conj (Thom.sC i x) / sqLen (Newton.βC · x) :=
  decode_eq (m := fun i j => Thom.sC j x * conj (Thom.sC i x) / sqLen (Newton.βC · x)) (by simp [mul_comm]) (fun i j => by
    have : Thom.sqC Newton.βC x = sqLen (Newton.βC · x) := (Thom.sqC_apply ..).trans (congrArg _ len_sq)
    simp [slot, Thom.slotFunction, Thom.entry, this]; ring) i j

theorem decode_near {x : Point k} {δ : ℝ} (pos : 0 ≤ δ) (one : δ ≤ 1) (hp : x.2.1 ≠ 0) (small : ‖x.2.2 ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ x.2.1‖ ≤ δ * (len (x.2.2 ᵥ* (Matrix.of x.1)⁻¹) * len x.2.1)) (i j) :
    ‖decode (fun a b => slot (.inr (false, a, b)) x) i j - ray (x.2.2 ᵥ* (Matrix.of x.1)⁻¹) j i‖ ≤ 3 * δ := by
  have y : x.2.2 ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ x.2.1 = yAt x := by simp [yAt, detAt, Matrix.inv_def, Matrix.smul_mulVec, div_eq_inv_mul]
  rw [decode_left, ← show (Newton.βC · x) = x.2.2 ᵥ* (Matrix.of x.1)⁻¹ from funext fun _ => Newton.βC_apply .., ray, ← sub_div] 
  rw [y, ← show (Newton.βC · x) = x.2.2 ᵥ* (Matrix.of x.1)⁻¹ from funext fun _ => Newton.βC_apply ..] at small
  have := len_pos hp; have : 0 ≤ len (Newton.βC · x) := Real.sqrt_nonneg _
  have near i : ∃ e : ℂ, ‖e‖ ≤ δ * len (Newton.βC · x) ∧ Thom.sC i x = Newton.βC i x + e := ⟨-(yAt x * ((len x.2.1 : ℂ)⁻¹ ^ 2 * conj (x.2.1 i))), by
    simp only [norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_conj, Complex.norm_of_nonneg (len_pos hp).le]
    grw [small, norm_le_len]; apply le_of_eq; field_simp, by simp [Thom.sC, Newton.dualP, sub_eq_add_neg, len, Newton.len]⟩
  obtain ⟨⟨a, la, ea⟩, b, lb, eb⟩ := And.intro (near i) (near j)
  rw [ea, eb, norm_div, ← len_sq, Complex.norm_of_nonneg (sq_nonneg _), map_add, add_mul, mul_add, add_assoc, add_sub_cancel_left]
  refine div_le_of_le_mul₀ (sq_nonneg _) (by positivity) ?_
  grw [norm_add_le, norm_mul, norm_mul, norm_add_le, Complex.norm_conj, Complex.norm_conj, la, lb, norm_le_len (Newton.βC · x) i, norm_le_len (Newton.βC · x) j]
  linarith [mul_le_of_le_one_left (mul_nonneg pos (sq_nonneg (len (Newton.βC · x)))) one]

end FormsAsCovers.Summit.Height
