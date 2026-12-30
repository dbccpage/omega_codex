import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.FractionalTwist

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing ZeroObject Finset FormsAsCovers.Hall.Angles.Regular

variable {r : ℕ} {s : Setting r} {σ : Stability s.D} {f g : s.D → ℝ} {A B X : s.D} {e e' : ℝ} {u v : ℤ → ℝ}

structure IsLength (f : s.D → ℝ) : Prop where
  nonneg (Y : s.D) : 0 ≤ f Y
  zero {Y : s.D} : IsZero Y → f Y = 0
  le {P Y Q : s.D} : IsExt P Y Q → f Y ≤ f P + f Q
  ge {P Y Q : s.D} : IsExt P Y Q → f P + f Q ≤ f Y + f (P⟦(1 : ℤ)⟧) + f (Q⟦(-1 : ℤ)⟧)

theorem IsLength.iso (h : IsLength f) (e : A ≅ B) : f A = f B := by
  have k {A B} (e : A ≅ B) : f B ≤ f A := by simpa [h.zero (isZero_zero _)] using h.le ((IsExt.id_zero A (isZero_zero _)).iso₂ e)
  exact (k e.symm).antisymm (k e)

theorem IsLength.long (h : IsLength f) (t : IsExt A X B) (j : ℤ) :
    f (X⟦j⟧) ≤ f (A⟦j⟧) + f (B⟦j⟧) ∧ f (B⟦j⟧) ≤ f (X⟦j⟧) + f (A⟦j + 1⟧) ∧ f (A⟦j⟧) ≤ f (B⟦j + -1⟧) + f (X⟦j⟧) := by
  rw [h.iso (shiftAdd A j 1), h.iso (shiftAdd B j (-1))]; exact ⟨h.le (t.shift j), h.le (t.shift j).rot, h.le (t.shift j).inv⟩

def HasKoszul (s : Setting r) : Prop := ∀ a > 0, ∀ P : ℕ → s.D → Prop, (∀ X, IsZero X → P 0 X) →
  (∀ n X C, IsExt X ((s.T a).obj X) C → P n C → P (n + 1) X) → ∀ X, P (r + 1) X

def Total (u : ℤ → ℝ) (e : ℝ) : Prop := ∀ J : Finset ℤ, ∑ j ∈ J, u j ≤ e

namespace Total

theorem mono (h : Total u e) (l : ∀ j, v j ≤ u j) (k : e ≤ e' := by linarith) : Total v e' := fun J => (sum_le_sum fun j _ => l j).trans ((h J).trans k)

theorem add (h : Total u e) (k : Total v e') : Total (fun j => u j + v j) (e + e') := fun J => sum_add_distrib.trans_le (add_le_add (h J) (k J))

theorem move (h : Total u e) (k : ℤ) : Total (fun j => u (j + k)) e := fun J => by simpa using h (J.map (addRightEmbedding k))

theorem single (p : 0 ≤ e) : Total (fun j => if j = 0 then e else 0) e := fun J => by rw [sum_ite_eq']; split <;> simp [p]

theorem of_shift (iso : ∀ {A B}, (A ≅ B) → f A = f B) {k : ℤ} (h : Total (fun j => f (X⟦k⟧⟦j⟧)) e) : Total (fun j => f (X⟦j⟧)) e :=
  (h.move (-k)).mono fun j => (iso ((shiftFunctorAdd' _ k (j + -k) j (by ring)).app X)).le

end Total

theorem IsLength.extrapolate (h : IsLength f) (koszul : HasKoszul s) {a : ℚ} (pos : 0 < a) (X) : ∀ e ≥ 0,
    (∀ i < r + 1, Total (fun j => f (((s.T ((i + 1) * a)).obj X)⟦j⟧)) e) → Total (fun j => f (X⟦j⟧)) (3 ^ (r + 1) * e) := by
  refine koszul a pos (fun n X => ∀ e ≥ 0, (∀ i < n, Total (fun j => f (((s.T ((i + 1) * a)).obj X)⟦j⟧)) e) → Total (fun j => f (X⟦j⟧)) (3 ^ n * e))
    (fun X z e p _ J => by simpa [h.zero (Functor.map_isZero _ z)]) (fun n X C t ih e p k => ?_) X
  have one := k 0 (by simp); rw [Nat.cast_zero, zero_add, one_mul] at one
  refine (((ih (e + e) (by positivity) fun i l => ((k (i + 1) (by omega)).add ((k i (by omega)).move 1)).mono fun j =>
    (h.long ((t.map (s.T ((i + 1) * a))).iso₂ (s.sum _ X (by push_cast; ring))) j).2.1).move (-1)).add one).mono (fun j => (h.long t j).2.2) ?_
  rw [pow_succ]; linarith [le_mul_of_one_le_left p (one_le_pow₀ (a := 3) (n := n) (by simp))]

abbrev Error (σ : Stability s.D) (f : s.D → ℝ) (X : s.D) (e : ℝ) : Prop := Total (fun j => |f (X⟦j⟧) - σ.rk 0 (X⟦j⟧)|) e

theorem rk_low {k j : ℤ} (h : σ.below (k * π + π / 2) X) (l : k < j) : σ.rk 0 (X⟦j⟧) = 0 := by
  have : (k + 1 : ℝ) ≤ j := mod_cast l
  rw [σ.rk_shift]; exact σ.rk_of_below h (by nlinarith [pi_pos])

theorem rk_high {k j : ℤ} (h : σ.above (k * π + π / 2) X) (l : j ≤ k) : σ.rk 0 (X⟦j⟧) = 0 := by
  have : (j : ℝ) ≤ k := mod_cast l
  rw [σ.rk_shift]; exact σ.rk_of_above h (by nlinarith [pi_pos])

theorem rk_heart (w : σ.Between (-(π / 2)) (π / 2) X) (j : ℤ) : σ.rk 0 (X⟦j⟧) = if j = 0 then σ.proj 0 X else 0 := by
  obtain l | rfl | l := lt_trichotomy j 0
  · simp [l.ne, rk_high (k := -1) (j := j) w.1.mono (by omega)]
  · simp [σ.rk_shift, σ.rk_eq_proj (θ := 0) w.mono]
  · simp [l.ne', rk_low w.2.mono l]

private theorem abs_cuts {x a b a' b' p q : ℝ} (j : ℤ) (x0 : 0 ≤ x) (l : x ≤ a + b) (g : a + b ≤ x + a' + b') : |x - if j = 0 then p + q else 0| ≤
    |a - if j = 0 then p else 0| + |a' - if j + 1 = 0 then p else 0| + (|b - if j = 0 then q else 0| + |b' - if j + -1 = 0 then q else 0|) := by
  obtain rfl | n := eq_or_ne j 0
  · simp; exact abs_le.2 ⟨by linarith [neg_abs_le (a - p), neg_abs_le (b - q), le_abs_self a', le_abs_self b'],
      by linarith [le_abs_self (a - p), le_abs_self (b - q), abs_nonneg a', abs_nonneg b']⟩
  · simp only [n, ite_false, sub_zero, abs_of_nonneg x0]
    exact l.trans (add_le_add (le_add_of_le_of_nonneg (le_abs_self a) (abs_nonneg _)) (le_add_of_le_of_nonneg (le_abs_self b) (abs_nonneg _)))

private theorem abs_near {x a p c d : ℝ} (l : x ≤ a + c) (g : a ≤ x + d) (c0 : 0 ≤ c) (d0 : 0 ≤ d) : |x - p| ≤ |a - p| + c + d :=
  abs_le.2 ⟨by linarith [neg_abs_le (a - p)], by linarith [le_abs_self (a - p)]⟩

theorem Error.cuts (h : IsLength f) {θ} (w : σ.Between (-(π / 2)) (π / 2) X) (a : Error σ f (σ.lo θ X) (e * σ.mass (σ.lo θ X)))
    (b : Error σ f (σ.hi θ X) (e * σ.mass (σ.hi θ X))) : Error σ f X (2 * e * σ.mass X) := by
  refine ((a.add (a.move 1)).add (b.add (b.move (-1)))).mono (fun j => ?_) (by rw [← σ.mass_lo_add_hi θ X]; linarith)
  simp only [rk_heart w, rk_heart (w.lo θ), rk_heart (w.hi θ), σ.proj_additive 0 (σ.isExt θ X)]
  exact abs_cuts j (h.nonneg _) (h.long (σ.isExt θ X) j).1 (by rw [h.iso (shiftAdd _ j 1), h.iso (shiftAdd _ j (-1))]; exact h.ge ((σ.isExt θ X).shift j))

theorem Error.of_heart (h : IsLength f) (heart : ∀ X, σ.Between (-(π / 2)) (π / 2) X → Error σ f X (e * σ.mass X)) (X) : Error σ f X (3 * e * σ.mass X) := by
  obtain ⟨R, -, w⟩ := σ.exists_between X
  obtain ⟨n, big⟩ := exists_nat_ge (R / π + 1 / 2)
  replace big := (div_le_iff₀ pi_pos).1 (le_sub_iff_add_le.2 big)
  suffices ∀ k ≥ (-n : ℤ), ∀ X, σ.Between ((-n : ℤ) * π + π / 2) (k * π + π / 2) X →
      Total (fun j => |f (X⟦j⟧) - σ.rk 0 (X⟦j⟧)| + if k < j then f (X⟦j + 1⟧) else 0) (3 * e * σ.mass X) from
    (this n (by omega) X w.mono).mono fun j => by split <;> simp [h.nonneg]
  intro k l
  induction k, l using Int.leInduction with intro X w
  | base => have z := w.isZero; simp [Total, h.zero (Functor.map_isZero _ z), σ.mass_zero z, σ.rk_of_below (a := -π) (θ := 0) (.zero (Functor.map_isZero _ z))]
  | succ k _ ih =>
    have b := w.2.between_hi (k * π + π / 2); have c := σ.cuts (k * π + π / 2) X
    specialize ih _ (w.1.between_lo _)
    generalize σ.lo (k * π + π / 2) X = A, σ.hi (k * π + π / 2) X = B at *
    have d := Total.of_shift (f := fun X => |f X - σ.rk 0 X|) (fun e => by rw [h.iso e, σ.rk_iso e]) (heart _ (b.shift (k + 1)))
    refine (ih.add (d.add ((d.move 1).add (d.move (-1))))).mono (fun j => ?_) (by rw [σ.mass_cuts c, σ.mass_shift]; linarith)
    have x := h.long c.1 j; have y := h.nonneg (X⟦j⟧)
    have z : σ.rk 0 (X⟦j⟧) = σ.rk 0 (A⟦j⟧) + σ.rk 0 (B⟦j⟧) := by simp only [σ.rk_shift, σ.rk_cuts c]
    obtain l | l := le_or_gt j k
    · have u := rk_high c.3 l; have v := rk_high (j := j + -1) c.3 (by omega)
      rw [z, u, v, ite_eq_right (by omega), ite_eq_right (by omega)]; simp only [add_zero, sub_zero, abs_of_nonneg (h.nonneg _)]
      linarith [abs_near (p := σ.rk 0 (A⟦j⟧)) x.1 (x.2.2.trans_eq (add_comm ..)) (h.nonneg _) (h.nonneg _), abs_nonneg (f (B⟦j + 1⟧) - σ.rk 0 (B⟦j + 1⟧))]
    · have u := rk_low c.2 l; have v := rk_low (j := j + 1) b.2 (by omega)
      have t := abs_nonneg (f (B⟦j + -1⟧) - σ.rk 0 (B⟦j + -1⟧))
      rw [z, u, v, ite_eq_left l]; simp only [zero_add, sub_zero, abs_of_nonneg (h.nonneg _)]; split
      · simp only [rk_low b.2 ‹_›, sub_zero, abs_of_nonneg (h.nonneg _)]; linarith [(h.long c.1 (j + 1)).1]
      · linarith [abs_near (p := σ.rk 0 (B⟦j⟧)) (x.1.trans_eq (add_comm ..)) x.2.1 (h.nonneg _) (h.nonneg _), h.nonneg (B⟦j + 1⟧)]

theorem exists_sandwich (z : CentralCharge r) (nondeg : ∀ v, der v = 0 → (z v).re = 0 → v = 0) {K ε : ℝ} (K0 : 0 < K) (pos : 0 < ε) : ∃ β > 0, ∃ δ > 0,
    ∀ (s : Setting r) (σ : Stability s.D) f, HasKoszul s → Good σ z K → IsLength f → (∀ X, σ.Between (-(π / 2) + β) (π / 2 - β) X →
      Total (fun j => |f (X⟦j⟧) - if j = 0 then (z (s.χ X)).re else 0|) (δ * ‖s.χ X‖)) → ∀ X, Error σ f X (ε * σ.mass X) := by
  have := two_le_pi; have S2 := two_le_speed r K; have S0 := speed_nonneg r K
  obtain ⟨e, e0, e1, small⟩ := ((eventually_le_nhds one_half_pos).and (((continuous_const_mul (12 * (6 * 3 ^ (r + 1) + 1 : ℝ))).tendsto' 0 0 (by simp)).eventually_le_const pos)).exists_gt
  obtain ⟨a, a0, wide, slow⟩ : ∃ a > 0, Narrow r K ((r + 1) * a) ∧ ((r + 1) * a : ℚ) < e / speed r K :=
    let ⟨a, n⟩ := exists_narrow r K (show 0 < e / speed r K by positivity); ⟨a / (r + 1), div_pos n.1.1 (by positivity), by rwa [mul_div_cancel₀ _ (by positivity)]⟩
  obtain ⟨d, d0, detect⟩ := exists_detect (Complex.reCLM.comp z) nondeg a0
  obtain ⟨γ, ⟨γ0, _⟩, drop⟩ := exists_drop (r := r) (K := K) (a := a) ⟨a0, le_trans (by gcongr; exact le_mul_of_one_le_left a0.le (by simp)) wide.2⟩ d0
  obtain ⟨β, β0, _, _⟩ : ∃ β > 0, β ≤ γ ∧ β ≤ e := ⟨_, lt_min γ0 e0, min_le_left .., min_le_right ..⟩
  refine ⟨β, β0, e / K, by positivity, fun s σ f koszul g h inner X => ?_⟩
  replace inner {X} (w : σ.Between (-(π / 2) + β) (π / 2 - β) X) : Error σ f X (e * σ.mass X) :=
    (inner X w).mono (by simp [rk_heart w.mono, Stability.proj, g.Z]) (by grw [g.bound, ← mul_assoc, div_mul_cancel₀ _ K0.ne'])
  have edge {X} (w : σ.Between (π / 2 - β) (π / 2 + β) X) : Total (fun j => f (X⟦j⟧)) (3 ^ (r + 1) * (6 * e * σ.mass X)) := by
    refine h.extrapolate koszul a0 X _ (mul_nonneg (by positivity) (by simp)) fun i l => ?_
    have m : |(i + 1) * a| ≤ (r + 1) * a := by rw [abs_of_pos (by positivity)]; gcongr; omega
    have t := g.turns ((i + 1) * a) (ε := e) (le_trans (by gcongr; exact_mod_cast m) ((lt_div_iff₀' (by positivity)).1 slow).le)
    have b : σ.Between (π / 2 - 2 * e) (π / 2 - β) _ := ⟨(t.above w.1).mono,
      (g.speed.below S0 ((drop s σ z g detect X).1 w.2.mono) (le_mul_of_one_le_left a0.le (by simp))).mono⟩
    refine ((inner b.mono).add (.single (σ.proj_nonneg (θ := 0) b.mono))).mono (fun j => by rw [rk_heart b.mono, ← sub_le_iff_le_add]; exact le_abs_self _) ?_
    grw [← σ.rk_eq_proj b.mono, rk_le_of_above σ (θ := 0) (η := 2 * e) b.1 (by positivity), g.mass_twist (wide.le m)]; linarith
  have side {X} (w : σ.Between (-(π / 2)) (π / 2) X) (t : Total (fun j => f (X⟦j⟧)) (3 ^ (r + 1) * (6 * e * σ.mass X))) (l : σ.rk 0 X ≤ e * σ.mass X) :
      Error σ f X ((6 * 3 ^ (r + 1) + 1) * e * σ.mass X) := (t.add (.single (σ.rk_nonneg 0 X))).mono fun j => by
    rw [σ.rk_eq_proj w.mono, ← rk_heart w]; exact (abs_sub ..).trans (by rw [abs_of_nonneg (h.nonneg _), abs_of_nonneg (by simp)])
  have weak {X c c'} (k : Error σ f X (c * σ.mass X)) (l : c ≤ c') : Error σ f X (c' * σ.mass X) := k.mono (fun _ => le_rfl) (mul_le_mul_of_nonneg_right l (by simp))
  have : 0 ≤ 3 ^ (r + 1) * e := by positivity
  refine weak (Error.of_heart h (fun X w => .cuts (θ := π / 2 - β) (e := 2 * ((6 * 3 ^ (r + 1) + 1) * e)) h w (.cuts (θ := -(π / 2) + β) h (w.lo _) ?_ ?_) ?_) X) (by linarith)
  · exact side ((w.lo _).lo _) (.of_shift (k := -1) h.iso (by simpa using edge (((w.1.lo (π / 2 - β)).between_lo (-(π / 2) + β)).shift (-1))))
      (rk_le_of_below σ (σ.below_lo ..) e0.le)
  · exact weak (inner (σ.between_slice ..)) (by linarith)
  · exact weak (side (w.hi _) (edge (w.2.between_hi _).mono) (rk_le_of_above σ (σ.above_hi ..) e0.le)) (by linarith)

end FormsAsCovers.Hall.Angles.Ordinary
