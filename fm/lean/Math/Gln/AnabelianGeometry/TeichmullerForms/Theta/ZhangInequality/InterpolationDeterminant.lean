import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Height

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter MeasureTheory Real Transfer Submodule Pointwise

variable {ι K Y : Type} [Fintype ι] [DecidableEq ι] [Field K] {w : ι → ℕ} {N : ℕ}

theorem det_eq_of_sub_mem_span {u v : ι → ι → K} (h : ∀ i, u i - v i ∈ span K (v '' {j | w j < w i})) :
    (Matrix.of u).det = (Matrix.of v).det := by
  choose c hc h using fun i => (Finsupp.mem_span_image_iff_linearCombination K).1 (h i)
  have h0 (i j) (h : w i ≤ w j) : c i j = 0 := (Finsupp.mem_supported' K _).1 (hc i) j h.not_gt
  have h₁ : Matrix.of u = (1 + Matrix.of fun i j => c i j) * .of v := by
    ext i j
    simpa [add_mul _ _ (Matrix.of v), Matrix.mul_apply (M := .of _), Finsupp.linearCombination_apply,
      Finsupp.sum_fintype, sub_eq_iff_eq_add'] using congrFun (h i).symm j
  have h₂ : (1 + Matrix.of fun i j => c i j).BlockTriangular (OrderDual.toDual ∘ w) :=
    Matrix.blockTriangular_one.add fun i j h => h0 i j h.le
  rw [h₁, Matrix.det_mul, h₂.det, Finset.prod_eq_one fun n _ => .trans (congrArg _ ?_) Matrix.det_one, one_mul]
  ext i j
  simp [Matrix.toSquareBlock_def, h0 i j (i.2.trans j.2.symm).ge, Matrix.one_apply, Subtype.ext_iff]

theorem det_add_pow_mul {R : Set (ι → K)} {b : ι → ι → K} (hw : ∀ i, w i ≤ N) (hb : ∀ i, b i ∈ R ^ (2 * N - w i))
    (hR : ∀ n ≤ N, R ^ (2 * N - n) ⊆ span K (b '' {i | w i = n})) (z : ι → K) {s : ι → K} (hs : s ∈ span K R) :
    (Matrix.of fun i => (z + s) ^ w i * b i).det = (Matrix.of fun i => z ^ w i * b i).det := by
  refine det_eq_of_sub_mem_span (w := w) fun i => ?_
  simp only [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, add_mul,
    add_sub_cancel_right, Finset.sum_mul]
  refine sum_mem fun n hn => ?_
  rw [Finset.mem_range] at hn
  have := hw i
  have h := mul_mem_mul (Submodule.pow_mem_pow _ hs (w i - n)) (subset_span (R := K) (hb i))
  rw [span_pow, span_mul_span, ← pow_add, show w i - n + (2 * N - w i) = 2 * N - n by omega] at h
  rw [mul_right_comm, ← nsmul_eq_mul', mul_assoc]
  refine nsmul_mem (span_mono ?_ (apply_mem_span_image_of_mem_span (.mulLeft K (z ^ n))
    (span_le.2 (hR n (by omega)) h))) _
  rintro _ ⟨_, ⟨j, rfl, rfl⟩, rfl⟩
  exact ⟨j, hn, rfl⟩

theorem abs_det_le (v : AbsoluteValue K ℝ) {A : Matrix ι ι K} (a b : ι → ℝ) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hN : Fintype.card ι ≤ 2 ^ N) (hv : IsNonarchimedean v ∨ ∀ j, 2 ≤ exp (c j))
    (h : ∀ i j, v (A i j) ≤ exp (a i + b j)) : v A.det ≤ exp (N * ∑ j, c j + (∑ i, a i + ∑ j, b j)) := by
  have key (τ : Equiv.Perm ι) : v (τ.sign • ∏ i, A (τ i) i) ≤ exp (∑ i, a i + ∑ j, b j) := by
    rw [v.map_units_int_smul, map_prod, ← Equiv.sum_comp τ a, ← Finset.sum_add_distrib, exp_sum]
    gcongr
    exact h ..
  rw [Matrix.det_apply, exp_add]
  obtain hv | hv := hv
  · exact (Finset.sum_induction _ (v · ≤ _) (fun _ _ h h' => (hv ..).trans (max_le h h')) (by simp [exp_nonneg])
      fun τ _ => key τ).trans (le_mul_of_one_le_left (exp_nonneg _)
        (one_le_exp (mul_nonneg N.cast_nonneg (Fintype.sum_nonneg hc))))
  · refine (v.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun τ _ => key τ).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, exp_nat_mul, exp_sum]
    gcongr
    refine le_trans (b := (∏ _j : ι, 2) ^ N) ?_ (by gcongr; exact hv _)
    rw [Finset.prod_const, pow_right_comm]
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hN _)

theorem abs_le_of_mem_pow (v : AbsoluteValue K ℝ) {R : Set (Y → K)} {y : Y} {B : ℝ} (h : ∀ r ∈ R, v (r y) ≤ B)
    {b : Y → K} (hb : b ∈ R ^ N) : v (b y) ≤ B ^ N := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hb
  rw [List.prod_ofFn, Finset.prod_apply, map_prod, ← Fin.prod_const]
  gcongr with i
  exact h _ (f i).2

def Close (σ : Embedding) (R : Set (Y → Qbar)) (z : Y → Qbar) (g : Y → ℂ) (e : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ e y) ∧ ∃ s ∈ span ℂ (σ.hom.compLeft Y '' R),
    ∀ y, ∀ B ≥ 1, ‖σ (z y)‖ ≤ B → (∀ r ∈ R, ‖σ (r y)‖ ≤ B) → ‖g y - s y‖ ≤ e y * B

theorem Close.mono {σ R R' z g} {e : Y → ℝ} (h : Close σ R z g e) (hR : R ⊆ R') : Close σ R' z g e :=
  let ⟨h0, s, hs, h⟩ := h
  ⟨h0, s, span_mono (Set.image_mono hR) hs, fun y B h₁ h₂ h₃ => h y B h₁ h₂ fun r hr => h₃ r (hR hr)⟩

theorem Close.comp {ι : Type} {σ R z g} {e : Y → ℝ} (h : Close σ R z g e) (y : ι → Y) :
    Close σ ((· ∘ y) '' R) (z ∘ y) (g ∘ y) (e ∘ y) := by
  obtain ⟨h0, s, hs, h⟩ := h
  refine ⟨fun _ => h0 _, s ∘ y, ?_, fun i B h₁ h₂ h₃ => h _ B h₁ h₂ fun r hr => h₃ _ ⟨r, hr, rfl⟩⟩
  have := apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ y) hs
  rwa [Set.image_image] at this ⊢

theorem mul_measure_close_le {R : Set (ι → Qbar)} {b : ι → ι → Qbar} {z : ι → Qbar} {C T H : ℝ} (h1 : 1 ∈ R)
    (hN : Fintype.card ι ≤ 2 ^ N) (hw : ∀ i, w i ≤ N) (hb : ∀ i, b i ∈ R ^ (2 * N - w i))
    (hR : ∀ n ≤ N, R ^ (2 * N - n) ⊆ span Qbar (b '' {i | w i = n}))
    (hdet : (Matrix.of fun i => z ^ w i * b i).det ≠ 0)
    (hC : ∀ j, HeightLE (insert 2 (insert (z j) ((· j) '' R))) C) (hH : 0 ≤ H)
    (hT : H + N * (2 * Fintype.card ι) ≤ T * ∑ i, (w i : ℝ)) :
    H * volume.real {σ | ∃ e, Close σ R z (σ.hom ∘ z) e ∧ exp T * ∑ j, e j ≤ 2 * Fintype.card ι} ≤
      3 * N * (Fintype.card ι * C) := by
  simp only [HeightLE, Set.forall_mem_insert, Set.forall_mem_image] at hC
  choose c hc hC h using hC
  rw [← eventually_all] at h
  have row {v : Place} {j} (i) (h : ∀ r ∈ R, v.abs (r j) ≤ exp (c j v)) {x a : ℝ} (h0 : 0 ≤ x)
      (hx : x ≤ exp a * exp (c j v)) : x ^ w i * v.abs (b i j) ≤ exp (w i * a + 2 * N * c j v) := by
    grw [abs_le_of_mem_pow v.abs h (hb i), hx]
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by have := hw i; omega)]
    simp [← exp_nat_mul, exp_add]
  refine le_trans (mul_measure_le_integral hdet ((integrable_finsetSum .univ fun j _ => hc j).const_mul (3 * N))
    (h.mono fun v h => ?_) hH ((Embedding.ae_place h).mono fun σ h => ?_)) ?_
  · refine (abs_det_le v.abs 0 (2 * N * c · v) (c := (c · v)) (fun j => by simpa using (h j).2.2 h1) hN ?_
      fun i j => by simpa using row (a := 0) i (h j).2.2 (v.abs.nonneg (z j)) (by simpa using (h j).2.1)).trans_eq ?_
    · by_cases hv : v.1 = none
      · exact .inr fun j => le_trans (by simp [Place.abs, hv, chosenAbs, map_ofNat, AbsoluteValue.comp]) (h j).1
      · exact .inl (isNonarchimedean_abs hv)
    · simp [← Finset.mul_sum]
      ring
  · rintro ⟨e, ⟨h0, s, hs, he⟩, hsum⟩
    let Φ := σ.hom.compLeft ι
    have hc0 (j) : 0 ≤ c j σ.place := by simpa using (h j).2.2 h1
    have : σ (Matrix.of fun i => z ^ w i * b i).det = (Matrix.of fun i => (Φ z + -s) ^ w i * Φ (b i)).det := by
      rw [det_add_pow_mul hw (fun i => Set.image_pow Φ R _ ▸ Set.mem_image_of_mem Φ (hb i)) ?_ _ (neg_mem hs)]
      · simp only [← map_pow, ← map_mul]
        exact σ.hom.map_det _
      intro n hn
      rw [← Set.image_pow, ← Set.image_image Φ b]
      exact (Set.image_mono (hR n hn)).trans (image_span_subset_span
        (⟨⟨Φ, Φ.map_add⟩, fun _ _ => funext fun _ => σ.hom.map_mul ..⟩ : _ →ₛₗ[σ.hom] _) _)
    rw [this]
    refine (abs_det_le (NormedField.toAbsoluteValue ℂ) (-T * w ·) (fun j => N * (exp T * e j) + 2 * N * c j σ.place)
      hc0 hN (.inr fun j => by simpa [map_ofNat] using (h j).1) fun i j => ?_).trans (exp_le_exp.2 ?_)
    · have := h0 j
      change ‖(σ (z j) - s j) ^ w i * σ (b i j)‖ ≤ _
      rw [norm_mul, norm_pow]
      refine (row (a := exp T * e j - T) i (h j).2.2 (norm_nonneg _)
        ((he j _ (one_le_exp (hc0 j)) (h j).2.1 (h j).2.2).trans ?_)).trans (exp_le_exp.2 ?_)
      · gcongr
        rw [exp_sub, le_div_iff₀' (exp_pos _)]
        linarith [add_one_le_exp (exp T * e j)]
      · have : w i * (exp T * e j) ≤ N * (exp T * e j) := by grw [hw i]
        linarith
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hsum N.cast_nonneg]
  · rw [integral_const_mul, integral_finsetSum _ fun j _ => hc j]
    gcongr
    simpa using Finset.univ.sum_le_sum fun j _ => hC j

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
