import Gln.GaussianModel.Foundations.CurveSquare.Jets
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Rules Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} {T E N A : L.Sub Unit} {w η : ℝ}

variable (C) in
def sieve (z : Z) (T E : L.Sub Unit) : ℕ → L.Sub Unit
  | 0 => T
  | m + 1 => C.tr z (sieve z T E m ⊓ E)

theorem exists_sieve (z : Z) (t : C.Const T) (e : C.Alg E) (n : C.Const N) (l : N ≤ T) {M : ℕ} (p : 0 < M) :
    ∃ m, sieve C z T E m ≤ T ∧ exc (sieve C z T E m) E ≤ 1 / M ∧ exc N (sieve C z T E m) ≤ M * exc N E := by
  have h (m) : C.Alg (sieve C z T E m) ∧ sieve C z T E m ≤ T ∧ exc N (sieve C z T E m) ≤ m * exc N E := by
    induction m with
    | zero => exact ⟨C.const_alg t, le_rfl, by simp [sieve, excess_eq_zero₂.2 l]⟩
    | succ m h =>
      have a := Class.inf _ h.1 e
      have x := (C.tr z).exc_apply_apply (C.const_alg n) a
      rw [C.tr_const z n] at x
      refine ⟨C.alg_tr z a, ((C.tr z).mono a (C.const_alg t) (inf_le_left.trans h.2.1)).trans_eq (C.tr_const z t), x.trans_le ?_⟩
      push_cast; linarith [excess_inf_le₂ N (sieve C z T E m) E, h.2.2]
  have r (m) : exc (sieve C z T E m) E = rk (sieve C z T E m) - rk (sieve C z T E (m + 1)) := by
    rw [sieve, (C.tr z).rk_eq (Class.inf _ (h m).1 e), exc]; linarith [rk_sup_add_inf (sieve C z T E m) E]
  obtain ⟨m, lt, le⟩ := Finset.exists_le_of_sum_le (s := .range M) (f := fun m => exc (sieve C z T E m) E) (g := fun _ => 1 / M) ⟨0, by simpa⟩ (by
    simp only [r, Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 p.ne' : (M : ℝ) ≠ 0)]
    linarith [rk_nonneg (sieve C z T E M), rk_le_one (sieve C z T E 0)])
  exact ⟨m, (h m).2.1, le, (h m).2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_range.1 lt).le) (exc_nonneg ..))⟩

theorem eventually_exists_of_small_height [C.Wide] (F : Rules.Factor C) (a : C.Alg A) (b : Bdl A) (o : On F.sitesᶜ A) (p : 0 < w) (l : w ≤ F.width) (q : 0 < η)
    (small : ht A ≤ η * w) : ∀ᶠ α in C.thin, ∀ z, ∃ m, let N := sieve C z (F.T w) (F.K α ⊔ A) m
      Bdl N → ht N ≤ η * w * (mass α / F.width) → dist ((N ⊔ F.K α ⊓ F.T w) ⊓ F.T (mass α)) (A ⊓ F.T (mass α)) ≤ 7 * η * (mass α / F.width) := by
  have W := F.width_pos
  obtain ⟨δ, d, values⟩ := F.values a o (η * (η * w) / (F.width * (F.width + η * w))) (by positivity)
  filter_upwards [C.eventually_diagonal d, F.jets p l (mul_pos q p), C.eventually_mass_le (mul_pos q p)] with α diag ⟨le, _, jets⟩ tiny z
  have pos := diag.mass_pos
  have prof := diag.thin.profile
  have r0 : 0 < mass α / F.width := by positivity
  have M0 : 0 < (η * (mass α / F.width))⁻¹ := by positivity
  obtain ⟨m, inT, x₁, x₂⟩ := exists_sieve z (F.const_T w) (Class.sup _ (F.alg_K α) a) (Class.inf _ (F.const_Γ A) (F.const_T w)) inf_le_right (Nat.ceil_pos.2 M0)
  refine ⟨m, ?_⟩
  generalize sieve C z (F.T w) (F.K α ⊔ A) m = N at *
  dsimp only
  intro bN hN
  replace x₁ : exc N (F.K α ⊔ A) ≤ η * (mass α / F.width) := x₁.trans (by rw [one_div]; exact inv_le_of_inv_le₀ (by positivity) (Nat.le_ceil _))
  replace x₂ : F.width * exc (F.Γ A ⊓ F.T w) N ≤ η * w := by
    have : exc (F.Γ A ⊓ F.T w) (F.K α ⊔ A) ≤ _ := le_trans (by gcongr; exact inf_le_left) (values α diag.thin)
    grw [x₂, this, (Nat.ceil_lt_add_one M0.le).le]
    calc _ = η * w * ((F.width + η * mass α) / (F.width + η * w)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by gcongr))
  have rN : w * (rk A - 2 * η) ≤ F.width * rk N := by
    have h₁ := F.rk_Γ_T A l ⟨C.alg_reg a, o⟩
    have h₂ := le_h0 (isSubbundlePair_bot b) b bot_le le_rfl w
    have h₃ := mul_le_mul_of_nonneg_left (rk_mono (le_sup_left : F.Γ A ⊓ F.T w ≤ _ ⊔ N)) W.le
    simp only [ht_bot, rk_bot, exc] at h₂ x₂; linarith
  have bK : Bdl (F.K α ⊓ F.T w) := (F.bundle_kernel_inf_truncation diag.fin l).1
  have rK := F.rk_jets prof le l
  have rQ : rk (F.T (mass α)) = mass α / F.width := by rw [eq_div_iff W.ne', mul_comm, F.rk_T (le.trans l), max_eq_left pos.le]
  have h₁ := (le_h0 (F.subq_K_inf_T (F.bundle_kernel_of_finite diag.fin) w) (Bdl.sup bN bK) le_sup_right (sup_le inT inf_le_right) (-w)).trans jets
  have h₂ := F.comass_mul_le diag.fin.isOpen (Bdl.inf bN bK) (inf_le_right.trans inf_le_left)
  have h₃ := ht_sup_add_inf bN bK
  have e : (F.K α ⊔ A) ⊓ F.T (mass α) ≤ A := by
    have := inf_sup_indep (F.indep (F.on_K α) o) (F.indep (F.on_T (mass α)) o)
    rw [F.K_inf_T_eq_bot prof (le.trans l) le_rfl, bot_sup_eq] at this
    exact (inf_le_inf_left _ le_sup_left).trans this.ge
  have x₃ : exc (N ⊔ F.K α ⊓ F.T w) (F.K α ⊔ A) ≤ η * (mass α / F.width) :=
    (excess_sup_le₂ ..).trans (by rwa [excess_eq_zero₂.2 (le_sup_of_le_left inf_le_left : F.K α ⊓ F.T w ≤ _), add_zero])
  have m₁ := rk_sup_add_inf N (F.K α ⊓ F.T w)
  have inT' : N ⊔ F.K α ⊓ F.T w ≤ F.T w := sup_le inT inf_le_right
  have inQ := F.T_mono le
  have iQ := F.indep' o (F.on_T (mass α))
  rw [diag.comass] at h₂
  generalize N ⊔ F.K α ⊓ F.T w = P at *
  generalize F.T (mass α) = Q at *
  have m₂ := rk_sup_add_inf P Q
  have m₃ := rk_mono (sup_le inT' inQ)
  have x₄ : exc (P ⊓ Q) (A ⊓ Q) ≤ η * (mass α / F.width) := by
    refine le_trans ?_ (le_trans (b := exc (P ⊓ Q) (F.K α ⊔ A)) le_rfl (le_trans (by gcongr; exact inf_le_left) x₃))
    have : P ⊓ Q ⊓ (F.K α ⊔ A) ≤ P ⊓ Q ⊓ (A ⊓ Q) := by order
    simp only [exc]; linarith [rk_mono this, rk_sup_add_inf (P ⊓ Q) (A ⊓ Q), rk_sup_add_inf (P ⊓ Q) (F.K α ⊔ A)]
  have big : w * ((rk A - 5 * η) * (mass α / F.width)) ≤ w * (rk P - rk (F.K α ⊓ F.T w)) := by
    have k₁ := mul_le_mul_of_nonneg_right rN r0.le
    rw [show F.width * rk N * (mass α / F.width) = mass α * rk N by field_simp] at k₁
    have k₂ := mul_le_mul_of_nonneg_left (show rk N - mass α / F.width ≤ rk (N ⊓ (F.K α ⊓ F.T w)) by linarith [rk_mono inT']) pos.le
    linarith [mul_le_mul_of_nonneg_right tiny r0.le]
  rw [dist_eq_two_mul_excess, iQ.rk_inf, rQ]
  linarith [le_of_mul_le_mul_left big p]
end FormsAsCovers.Powers.Bands
