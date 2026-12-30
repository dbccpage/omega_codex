import Gln.GaussianModel.Arakelov.HermitianLineBundles.Main

namespace Arakelov.Locus
open Filter Finset Real
variable {σ ι A κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {τ : Maass.Scale} {V V' : Set Y.sphere}
  {E : κ → MetrisedLineBundle σ ι} {D : MetrisedLineBundle σ ι} {n : ℕ}

variable (Y) in
def Covers (E : κ → MetrisedLineBundle σ ι) (V : Set Y.sphere) : Prop :=
  ∀ ε > 0, ∃ m : ℕ, 0 < m ∧ ∃ u : κ → A, (∀ k, Y.Sec (m • E k) (u k)) ∧ ∀ v ∈ V, ∃ k, exp (m * ((E k).2 v - ε)) ≤ ‖Y.ev v (u k)‖

theorem Covers.mono (h : Y.Covers E V) (l : V' ⊆ V) : Y.Covers E V' := fun ε p => let ⟨m, a, u, b, h⟩ := h ε p; ⟨m, a, u, b, fun v i => h v (l i)⟩

theorem Covers.smul (h : Y.Covers E V) {t : ℚ} (l : 0 ≤ t) : Y.Covers (t • E) V := fun ε p => by
  lift t to ℚ≥0 using l
  obtain ⟨m, a, u, sec, h⟩ := h (ε / (t.num + 1)) (by positivity)
  have e : (t : ℚ) * t.den = t.num := mod_cast t.mul_den_eq_num
  refine ⟨m * t.den, Nat.mul_pos a t.den_pos, (u · ^ t.num), fun k => ((sec k).pow _).cast ?_, fun v i => (h v i).imp fun k l => ?_⟩
  · rw [Pi.smul_apply]; match_scalars; rw [← e]; ring
  · have : t.num * (ε / (t.num + 1)) ≤ t.den * ε := by grw [← Nat.one_le_of_lt t.den_pos]; field_simp; simp
    grw [map_pow, norm_pow, ← l, ← exp_nat_mul, exp_le_exp, mul_left_comm, Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ m.cast_nonneg
    rify at e
    simp [Rat.smul_def]; linear_combination this + (E k).2 v * e

theorem Positive.covers (h : Y.Positive D) (deg : D.1 ≠ 0) (l : Fintype.card σ ≤ n) : Y.Covers (fun _ : Fin n => D) V := fun _ p =>
  let ⟨m, a, t, h⟩ := h.exists_fin deg l p; ⟨m, a, t, h.sec, fun v _ => by simpa [mul_sub] using h.large v⟩

variable [Nonempty ι] (dvd : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i)
include dvd

theorem divide_near {m : ℕ} {η : ℝ} {u : κ → A} (m0 : 0 < m) (p : 0 < η) (sec : ∀ k, Y.Sec (m • E k) (u k)) (large : ∀ v, ∃ k, exp (m * ((E k).2 v.1 - η)) ≤ ‖Y.ev v (u k)‖)
    (hE : ∀ k, Y.Positive (.unit - E k)) (l : Fintype.card κ * Fintype.card σ < n) : ∀ᶠ i in τ.𝒰, ∀ f, Y.Sec (τ.N i • ((2 * n) • .unit + .const η)) f →
      ∃ g : κ → A, (∀ k, Y.Sec (τ.N i • ((2 * n) • .unit - E k + .const ((2 * n + 6) * η))) (g k)) ∧ ∑ k, u k ^ (τ.N i / m) * g k = f := by
  have base k : ∀ᶠ i in τ.𝒰, ∃ t : Fin (Fintype.card σ) → A, Y.IsBase (τ.N i • (.unit + (.unit - E k))) (τ.N i * η) t := by
    obtain ⟨m, a, t, h⟩ := (Positive.unit.add (hE k)).exists_fin (fun e => (add_pos_of_pos_of_nonneg one_pos ((hE k).nonneg _)).ne' congr($e (Classical.arbitrary _))) le_rfl p
    filter_upwards [dvd m a] with i ⟨j, e⟩ using ⟨_, (h.pow j).mono (by rw [e]; push_cast; linarith) (by rw [e]; module)⟩
  obtain ⟨i, base, j, e⟩ := ((eventually_all.2 base).and (dvd m m0)).exists
  have q0 := τ.N_pos i
  rw [e] at base q0
  choose t ht using base
  have base : Y.IsBase ((m * j) • 2 • .unit) ((m * j : ℕ) * (2 * η)) fun p : _ × _ => u p.1 ^ j * t p.1 p.2 := by
    refine ⟨fun _ => (((sec _).pow j).mul ((ht _).sec _)).cast (by module), fun v => ?_⟩
    obtain ⟨k, a⟩ := large v
    obtain ⟨l, b⟩ := (ht k).large v
    exact ⟨(k, l), by grw [map_mul, norm_mul, ← b, map_pow, norm_pow, ← a, ← exp_nat_mul, ← exp_add]; simp; linarith⟩
  have := LinearOrder.lift' _ (Fintype.equivFin (κ × Fin (Fintype.card σ))).injective
  have ex := base.exact dvd (D := (2 * n) • .unit - Fintype.card (κ × Fin (Fintype.card σ)) • 2 • .unit) q0 (by positivity) (Y.cone.nsmul_mem Positive.unit 2) (by simp) <| by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    exact Positive.cast (Y.cone.nsmul_mem Positive.unit (2 * k)) (by rw [Fintype.card_prod, Fintype.card_fin]; module)
  filter_upwards [ex, dvd _ q0, (Maass.Scale.Poly.const (Fintype.card σ)).le_exp p] with i h ⟨a, e⟩ few f k
  obtain ⟨g, hg, rfl⟩ := h.divide k
  refine ⟨fun k => ∑ l, t k l ^ a * g (k, l), fun k => ?_, ?_⟩
  · refine ((Sec.sum (fun l _ => (((ht k).sec l).pow a).mul (hg _)) (e := η * τ.N i) (by simpa using few)).cast
      (E := τ.N i • ((2 * n) • .unit - E k + .const ((2 * (Fintype.card κ * Fintype.card σ : ℕ) + 6) * η))) ?_).mono fun _ => by simp [-Nat.cast_mul]; gcongr
    rw [e]; ext <;> simp <;> ring
  · rw [e, Nat.mul_div_cancel_left _ q0]; simp [Fintype.sum_prod_type, mul_pow, mul_sum, mul_assoc, m0, pow_mul]

theorem Covers.divide {ν : Type} [Finite ν] (h : Y.Covers E V) {c : ℝ} (sec : Y.Sec D (algebraMap ℂ A (exp c))) (out : ∀ v ∉ V, D.2 v ≤ c)
    (hE : ∀ k, Y.Positive (.unit - E k)) (hD : Y.Positive (.unit - D)) (l : (Fintype.card κ + 1) * Fintype.card σ < n) {f : ν → τ → A} (small : ∀ j, Y.Small ((2 * n) • .unit) (f j)) :
    ∃ u : κ → τ → A, (∀ k, Y.Small (E k) (u k)) ∧ ∀ j, ∃ (g : κ → τ → A) (g₀ : τ → A), (∀ k, Y.Small ((2 * n) • .unit - E k) (g k)) ∧ Y.Small ((2 * n) • .unit - D) g₀ ∧
      ∀ᶠ i in τ.𝒰, f j i = algebraMap ℂ A (exp c) ^ τ.N i * g₀ i + ∑ k, u k i * g k i := by
  let F (k : Option κ) := k.elim D E
  suffices H : ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∃ g : κ ⊕ ν × Option κ → A, (∀ k, Y.Sec (τ.N i • (k.elim E (fun k => (2 * n) • .unit - F k.2) + .const ε)) (g k)) ∧
      ∀ j, f j i = algebraMap ℂ A (exp c) ^ τ.N i * g (.inr (j, none)) + ∑ k, g (.inl k) * g (.inr (j, some k)) by
    obtain ⟨g, a, b⟩ := exists_small _ H
    have s k : Y.Small _ (g · k) := fun ε p => (a ε p).mono fun _ h => h k
    exact ⟨fun k i => g i (.inl k), fun k => s (.inl k), fun j => ⟨fun k i => g i (.inr (j, some k)), (g · (.inr (j, none))), fun k => s (.inr (j, some k)), s (.inr (j, none)),
      b.mono fun _ h => h j⟩⟩
  intro ε _
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, (2 * n + 6) * η = ε := ⟨ε / (2 * n + 6), by positivity, by field_simp⟩
  obtain ⟨m, m0, u, hu, large⟩ := h η p
  let w (k : Option κ) := k.elim (algebraMap ℂ A (exp c) ^ m) u
  have large v : ∃ k, exp (m * ((F k).2 v.1 - η)) ≤ ‖Y.ev v (w k)‖ := by
    by_cases i : v ∈ V
    · exact (large v i).elim fun k h => ⟨some k, h⟩
    · exact ⟨none, by simp [F, w, exp_nat_mul]; gcongr; linarith [out v i]⟩
  filter_upwards [divide_near dvd (E := F) (u := w) (n := n) m0 p (by rintro (_ | k); exacts [sec.pow m, hu k]) large (by rintro (_ | k); exacts [hD, hE k]) (by simpa using l),
    eventually_all.2 fun j => small j η p, dvd m m0] with i h s d
  choose g sec e using fun j => h _ (s j)
  exact ⟨Sum.elim (u · ^ (τ.N i / m)) fun k => g k.1 k.2, by
    rintro (k | k)
    exacts [(((hu k).pow _).cast (E := τ.N i • E k) (by rw [smul_smul, Nat.div_mul_cancel d])).mono fun _ => by simp; positivity, sec k.1 k.2],
    fun j => by simp [← e j, Fintype.sum_option, w, ← pow_mul, Nat.mul_div_cancel' d]⟩

end Arakelov.Locus
