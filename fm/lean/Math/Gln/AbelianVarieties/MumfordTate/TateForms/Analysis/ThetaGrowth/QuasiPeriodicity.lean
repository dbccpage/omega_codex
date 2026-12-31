import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Statement

open Complex Matrix Metric
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem period_eq_two_pi_I_mul (y : Fin n → ℂ) (r : Fin g) (c : Fin (g + g)) :
    Φ.P y r c = (2 * Real.pi * I) * Φ.per y (Fin.castAdd g r) c := by
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Raw.per, Matrix.smul_apply, Matrix.of_apply, Fin.addCases_left, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  first
  | exact congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P y) (right := Φ.η y) r).symm c
  | exact (congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) r) c).symm
  | simp [Fin.addCases, Fin.castAdd, Fin.natAdd]

theorem quasiPeriod_eq_two_pi_I_mul (y : Fin n → ℂ) (r : Fin g) (c : Fin (g + g)) :
    Φ.η y r c = (2 * Real.pi * I) * Φ.per y (Fin.natAdd g r) c := by
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Raw.per, Matrix.smul_apply, Matrix.of_apply, Fin.addCases_right, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  first
  | exact congrFun (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P y) (right := Φ.η y) r).symm c
  | exact (congrFun (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) r) c).symm
  | simp [Fin.addCases, Fin.castAdd, Fin.natAdd]

theorem analyticOnNhd_period_entry₂ (h : Φ.Fam l) (r c) : AnalyticOnNhd ℂ (fun y => Φ.P y r c) Φ.T := by
  have e : (fun y => Φ.P y r c) = fun y => (2 * Real.pi * I) * Φ.per y (Fin.castAdd g r) c :=
    funext fun y => period_eq_two_pi_I_mul y r c
  rw [e]; exact analyticOnNhd_const.mul (h.an.2.1 _ _)

theorem analyticOnNhd_quasiPeriod_entry (h : Φ.Fam l) (r c) : AnalyticOnNhd ℂ (fun y => Φ.η y r c) Φ.T := by
  have e : (fun y => Φ.η y r c) = fun y => (2 * Real.pi * I) * Φ.per y (Fin.natAdd g r) c :=
    funext fun y => quasiPeriod_eq_two_pi_I_mul y r c
  rw [e]; exact analyticOnNhd_const.mul (h.an.2.1 _ _)

theorem eq_zero_or_eq_zero_of_analytic_mul_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set V} (hU : IsOpen U)
    (hc : IsPreconnected U) {f k : V → ℂ} (hf : AnalyticOnNhd ℂ f U) (hk : AnalyticOnNhd ℂ k U)
    (h0 : ∀ w ∈ U, f w * k w = 0) : (∀ w ∈ U, f w = 0) ∨ ∀ w ∈ U, k w = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨⟨w0, hw0, hf0⟩, ⟨w1, hw1, hk1⟩⟩ := hne
  have hev : k =ᶠ[nhds w0] 0 := by
    filter_upwards [hU.mem_nhds hw0, (hf w0 hw0).continuousAt.eventually (eventually_ne_nhds hf0)]
      with w hw hfw
    exact (mul_eq_zero.1 (h0 w hw)).resolve_left hfw
  exact hk1 (by simpa using hk.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hw0 hev hw1)

theorem exists_eq_zero_of_analytic_prod_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set V} (hU : IsOpen U)
    (hc : IsPreconnected U) (hne : U.Nonempty) {F : ℂ → V → ℂ} (hF : ∀ ζ, AnalyticOnNhd ℂ (F ζ) U)
    (s : Finset ℂ) (h0 : ∀ w ∈ U, ∏ ζ ∈ s, F ζ w = 0) : ∃ ζ ∈ s, ∀ w ∈ U, F ζ w = 0 := by
  classical
  revert h0
  refine Finset.induction_on s ?_ ?_
  · intro h0
    obtain ⟨w, hw⟩ := hne
    have := h0 w hw
    simp at this
  · intro a s ha ih h0
    have h1 : ∀ w ∈ U, F a w * ∏ ζ ∈ s, F ζ w = 0 := fun w hw => by
      have h' := h0 w hw; rwa [Finset.prod_insert ha] at h'
    rcases eq_zero_or_eq_zero_of_analytic_mul_eq_zero hU hc (hF a) (Finset.analyticOnNhd_fun_prod s fun ζ _ => hF ζ) h1 with h2 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h2⟩
    · obtain ⟨ζ, hζ, h3⟩ := ih h2
      exact ⟨ζ, Finset.mem_insert_of_mem hζ, h3⟩

theorem analyticAt_snd_fst_apply (p : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) (j : Fin (g + g)) : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => w.2.1 j) p := by
  first | exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (g + g) => ℂ) j).comp ((ContinuousLinearMap.fst ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ))))).analyticAt p | (convert ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (g + g) => ℂ) j).comp ((ContinuousLinearMap.fst ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ))))).analyticAt p using 1; ext; simp)

theorem analyticAt_snd_snd_apply (p : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) (j : Fin g) : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => w.2.2 j) p := by
  first | exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).comp ((ContinuousLinearMap.snd ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ))))).analyticAt p | (convert ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).comp ((ContinuousLinearMap.snd ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ))))).analyticAt p using 1; ext; simp)

theorem analyticAt_snd_fst_proj (p : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => w.2.1) p := by
  first | exact ((ContinuousLinearMap.fst ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ)))).analyticAt p | (convert ((ContinuousLinearMap.fst ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ)))).analyticAt p using 1; ext; simp)

theorem analyticAt_snd_snd_proj (p : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => w.2.2) p := by
  first | exact ((ContinuousLinearMap.snd ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ)))).analyticAt p | (convert ((ContinuousLinearMap.snd ℂ (Fl g) (Fin g → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fl g × (Fin g → ℂ)))).analyticAt p using 1; ext; simp)

theorem analyticAt_translate_snd_fst (p : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) (u : Fl g) : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => (w.1, w.2.1 + u, w.2.2)) p :=
  analyticAt_fst.prod (((analyticAt_snd_fst_proj p).add analyticAt_const).prod (analyticAt_snd_snd_proj p))

theorem analyticOnNhd_theta_jointly (h : Φ.Fam l) (i) : AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.Ψ i w.2.1 w.1 w.2.2) (Φ.T ×ˢ Set.univ) := by
  rintro ⟨τ, x, b⟩ ⟨hτ, -⟩
  have hP : ∀ r c, AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.P w.1 r c) (τ, x, b) :=
    fun r c => AnalyticAt.comp (g := fun y => Φ.P y r c) (f := Prod.fst) (analyticOnNhd_period_entry₂ h r c τ hτ) analyticAt_fst
  have hH : ∀ r c, AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.η w.1 r c) (τ, x, b) :=
    fun r c => AnalyticAt.comp (g := fun y => Φ.η y r c) (f := Prod.fst) (analyticOnNhd_quasiPeriod_entry h r c τ hτ) analyticAt_fst
  have hx : ∀ j, AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => w.2.1 j) (τ, x, b) :=
    fun j => analyticAt_snd_fst_apply _ j
  have hb : ∀ j, AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => w.2.2 j) (τ, x, b) :=
    fun j => analyticAt_snd_snd_apply _ j
  have hPx : ∀ r, AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => (Φ.P w.1 *ᵥ w.2.1) r) (τ, x, b) := by
    intro r
    show AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => ∑ j, Φ.P w.1 r j * w.2.1 j) (τ, x, b)
    exact Finset.analyticAt_fun_sum _ fun j _ => (hP r j).mul (hx j)
  have hHx : ∀ r, AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => (Φ.η w.1 *ᵥ w.2.1) r) (τ, x, b) := by
    intro r
    show AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => ∑ j, Φ.η w.1 r j * w.2.1 j) (τ, x, b)
    exact Finset.analyticAt_fun_sum _ fun j _ => (hH r j).mul (hx j)
  have hz : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.P w.1 *ᵥ w.2.1 + w.2.2) (τ, x, b) :=
    AnalyticAt.pi (f := fun r (w : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) => (Φ.P w.1 *ᵥ w.2.1 + w.2.2) r)
      fun r => (hPx r).add (hb r)
  have hθ : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.θ i w.1 (Φ.P w.1 *ᵥ w.2.1 + w.2.2)) (τ, x, b) :=
    AnalyticAt.comp (g := fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 w.2)
      (f := fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => (w.1, Φ.P w.1 *ᵥ w.2.1 + w.2.2))
      (h.an.2.2 i (τ, Φ.P τ *ᵥ x + b) ⟨hτ, trivial⟩) (analyticAt_fst.prod hz)
  have hE : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) =>
      (Φ.η w.1 *ᵥ w.2.1) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P w.1 *ᵥ w.2.1 + w.2.2)) (τ, x, b) := by
    show AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) =>
      ∑ r, (Φ.η w.1 *ᵥ w.2.1) r * ((1 / 2 : ℂ) * (Φ.P w.1 *ᵥ w.2.1) r + w.2.2 r)) (τ, x, b)
    exact Finset.analyticAt_fun_sum _ fun r _ => (hHx r).mul ((analyticAt_const.mul (hPx r)).add (hb r))
  exact (hE.neg.cexp').mul hθ

theorem exists_theta_quasiperiodic_factor (h : Φ.Fam l) (i) (m : Fin (g + g) → ℤ) {τ} (hτ : τ ∈ Φ.T) : ∃ ε : ℂ,
    ((∀ a, 8 ∣ m a) → ε = 1) ∧ ∀ x b, Φ.Ψ i (x + zc m) τ b = ε * exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc m)) * Φ.Ψ i x τ b := by
  obtain ⟨Θ, -, hE, hP, hη, hθ⟩ := h.klein τ hτ
  obtain ⟨ε, -, hε8, hper⟩ := Θ.per i m
  refine ⟨ε, hε8, fun x b => ?_⟩
  have hl := Θ.leg x (zc m)
  have hq := hper (Φ.P τ *ᵥ x + b)
  simp only [hP, hη, hE] at hl
  simp only [hP, hη, hθ] at hq
  have hq' : Φ.θ i τ (Φ.P τ *ᵥ (x + zc m) + b) = ε * exp ((Φ.η τ *ᵥ zc m) ⬝ᵥ
      (Φ.P τ *ᵥ x + b + (1 / 2 : ℂ) • Φ.P τ *ᵥ zc m)) * Φ.θ i τ (Φ.P τ *ᵥ x + b) := by
    rw [Matrix.mulVec_add, add_right_comm (Φ.P τ *ᵥ x) (Φ.P τ *ᵥ zc m) b]; exact hq
  have key : -((Φ.η τ *ᵥ (x + zc m)) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P τ *ᵥ (x + zc m) + b)) +
      (Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ x + b + (1 / 2 : ℂ) • Φ.P τ *ᵥ zc m) =
      Real.pi * I * IntMatrixBilinearForm Φ.E x (zc m) + -((Φ.η τ *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P τ *ᵥ x + b)) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_smul, smul_add, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * hl
  have e := congrArg exp key
  simp only [exp_add] at e
  simp only [Raw.Ψ]
  rw [hq']
  linear_combination (ε * Φ.θ i τ (Φ.P τ *ᵥ x + b)) * e

theorem exists_theta_quasiperiodic_factor_pow_eight_or_zero (h : Φ.Fam l) (i) (m : Fin (g + g) → ℤ) {τ} (hτ : τ ∈ Φ.T) : ∃ ε : ℂ,
    ((∀ a, 8 ∣ m a) → ε = 1) ∧ (ε ^ 8 = 1 ∨ ∀ x b, Φ.Ψ i x τ b = 0) ∧
    ∀ x b, Φ.Ψ i (x + zc m) τ b = ε * exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc m)) * Φ.Ψ i x τ b := by
  obtain ⟨ε, hε8, hs⟩ := exists_theta_quasiperiodic_factor h i m hτ
  obtain ⟨ε', hε'8, hs'⟩ := exists_theta_quasiperiodic_factor h i (fun a => 8 * m a) hτ
  have h1 : ε' = 1 := hε'8 fun a => dvd_mul_right 8 (m a)
  refine ⟨ε, hε8, ?_, hs⟩
  have hlin : ∀ (x y : Fl g) (c : ℂ), IntMatrixBilinearForm Φ.E (x + c • y) (zc m) = IntMatrixBilinearForm Φ.E x (zc m) + c * IntMatrixBilinearForm Φ.E y (zc m) := by
    intro x y c
    simp only [IntMatrixBilinearForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro d _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlin8 : ∀ x : Fl g, IntMatrixBilinearForm Φ.E x ((8 : ℂ) • zc m) = 8 * IntMatrixBilinearForm Φ.E x (zc m) := by
    intro x
    simp only [IntMatrixBilinearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro d _; ring
  have hz8 : zc (fun a => 8 * m a) = (8 : ℂ) • zc m := by
    funext a; simp [zc]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, IntMatrixBilinearForm Φ.E (zc m) (zc m) = Q := ⟨∑ a, ∑ d, m a * Φ.E a d * m d, by simp [IntMatrixBilinearForm, zc]⟩
  have it : ∀ k : ℕ, ∀ x b, Φ.Ψ i (x + (k : ℂ) • zc m) τ b =
      ε ^ k * exp (Real.pi * I * ∑ j ∈ Finset.range k, IntMatrixBilinearForm Φ.E (x + (j : ℂ) • zc m) (zc m)) * Φ.Ψ i x τ b := by
    intro k
    induction k with
    | zero => intro x b; simp
    | succ k ih =>
      intro x b
      rw [show x + ((k + 1 : ℕ) : ℂ) • zc m = x + (k : ℂ) • zc m + zc m by
        push_cast; rw [add_smul, one_smul, add_assoc], hs, ih, Finset.sum_range_succ,
        show ∀ u v : ℂ, exp (Real.pi * I * (u + v)) = exp (Real.pi * I * u) * exp (Real.pi * I * v) from
          fun u v => by rw [mul_add, exp_add]]
      ring
  by_cases hz : ∀ x b, Φ.Ψ i x τ b = 0
  · exact Or.inr hz
  left
  push_neg at hz
  obtain ⟨x, b, hx⟩ := hz
  have A := it 8 x b
  have B := hs' x b
  rw [h1, hz8, hlin8] at B
  have hsum : ∑ j ∈ Finset.range 8, IntMatrixBilinearForm Φ.E (x + (j : ℂ) • zc m) (zc m) =
      8 * IntMatrixBilinearForm Φ.E x (zc m) + 28 * IntMatrixBilinearForm Φ.E (zc m) (zc m) := by
    simp only [hlin, Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [hsum, hQ] at A
  simp only [Nat.cast_ofNat] at A
  have hq : exp (Real.pi * I * (8 * IntMatrixBilinearForm Φ.E x (zc m) + 28 * (Q : ℂ))) = exp (Real.pi * I * (8 * IntMatrixBilinearForm Φ.E x (zc m))) := by
    rw [show Real.pi * I * (8 * IntMatrixBilinearForm Φ.E x (zc m) + 28 * (Q : ℂ)) =
      Real.pi * I * (8 * IntMatrixBilinearForm Φ.E x (zc m)) + ((14 * Q : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hq] at A
  have h2 : (ε ^ 8 - 1) * (exp (Real.pi * I * (8 * IntMatrixBilinearForm Φ.E x (zc m))) * Φ.Ψ i x τ b) = 0 := by
    linear_combination B - A
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 (mul_ne_zero (exp_ne_zero _) hx)

theorem theta_quasiperiodic_eighth_root_of_unity (h : Φ.Fam l) (i) (m : Fin (g + g) → ℤ) : ∃ ε : ℂ, ε ^ 8 = 1 ∧ ((∀ a, 8 ∣ m a) → ε = 1) ∧ ∀ τ ∈ Φ.T, ∀ x b,
    Φ.Ψ i (x + zc m) τ b = ε * exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc m)) * Φ.Ψ i x τ b := by
  by_cases h8 : ∀ a, 8 ∣ m a
  · refine ⟨1, one_pow _, fun _ => rfl, fun τ hτ x b => ?_⟩
    obtain ⟨ε, hε, hs⟩ := exists_theta_quasiperiodic_factor h i m hτ
    rw [hs, hε h8]
  let U : Set ((Fin n → ℂ) × Fl g × (Fin g → ℂ)) := Φ.T ×ˢ Set.univ
  let F : ℂ → (Fin n → ℂ) × Fl g × (Fin g → ℂ) → ℂ := fun ζ w =>
    Φ.Ψ i (w.2.1 + zc m) w.1 w.2.2 - ζ * exp (Real.pi * I * IntMatrixBilinearForm Φ.E w.2.1 (zc m)) * Φ.Ψ i w.2.1 w.1 w.2.2
  have hU : IsOpen U := h.dom.1.prod isOpen_univ
  have hc : IsPreconnected U := h.dom.2.1.isPreconnected.prod isPreconnected_univ
  have hne : U.Nonempty := by
    obtain ⟨τ, hτ⟩ := h.dom.2.1.nonempty
    exact ⟨(τ, 0, 0), hτ, trivial⟩
  have hF : ∀ ζ, AnalyticOnNhd ℂ (F ζ) U := by
    intro ζ w hw
    have hw' : (w.1, w.2.1 + zc m, w.2.2) ∈ U := ⟨hw.1, trivial⟩
    have a1 : AnalyticAt ℂ ((fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.Ψ i w.2.1 w.1 w.2.2) ∘
        fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => (w.1, w.2.1 + zc m, w.2.2)) w :=
      AnalyticAt.comp (g := fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.Ψ i w.2.1 w.1 w.2.2)
        (f := fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => (w.1, w.2.1 + zc m, w.2.2)) (analyticOnNhd_theta_jointly h i _ hw') (analyticAt_translate_snd_fst w (zc m))
    have a2 := analyticOnNhd_theta_jointly h i w hw
    have a3 : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => exp (Real.pi * I * IntMatrixBilinearForm Φ.E w.2.1 (zc m))) w := by
      have hEa : AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => IntMatrixBilinearForm Φ.E w.2.1 (zc m)) w := by
        show AnalyticAt ℂ (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => ∑ a, ∑ d, w.2.1 a * (Φ.E a d : ℂ) * zc m d) w
        exact Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun d _ =>
          ((analyticAt_snd_fst_apply w a).mul analyticAt_const).mul analyticAt_const
      exact (analyticAt_const.mul hEa).cexp'
    exact a1.sub ((analyticAt_const.mul a3).mul a2)
  have h0 : ∀ w ∈ U, ∏ ζ ∈ Polynomial.nthRootsFinset 8 (1 : ℂ), F ζ w = 0 := by
    rintro ⟨τ, x, b⟩ ⟨hτ, -⟩
    obtain ⟨ε, -, h1 | h1, hs⟩ := exists_theta_quasiperiodic_factor_pow_eight_or_zero h i m hτ
    · exact Finset.prod_eq_zero ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 h1)
        (by simp only [F]; rw [hs]; ring)
    · exact Finset.prod_eq_zero ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 (one_pow 8))
        (by simp only [F, h1, mul_zero, sub_zero])
  obtain ⟨ζ, hζ, hz⟩ := exists_eq_zero_of_analytic_prod_eq_zero hU hc hne hF _ h0
  refine ⟨ζ, (Polynomial.mem_nthRootsFinset (by norm_num) 1).1 hζ, fun h' => absurd h' h8, fun τ hτ x b => ?_⟩
  have := hz (τ, x, b) ⟨hτ, trivial⟩
  simp only [F] at this
  exact sub_eq_zero.1 this

theorem psi_shift (h : Φ.Fam l) (i s) : ∃ (v : (Fin n → ℂ) → Fin g → ℂ) (κ : Fn n), AnalyticOnNhd ℂ v Φ.T ∧ AnalyticOnNhd ℂ κ Φ.T ∧
    ∀ τ ∈ Φ.T, ∀ x, κ τ * Φ.Ψ i x τ (v τ) = exp (2 * Real.pi * I * x s) * Φ.Ψ i x τ 0 := by
  obtain ⟨τ₀, hτ₀⟩ := h.dom.2.1.nonempty
  obtain ⟨Θ₀, -, hE₀, -⟩ := h.klein τ₀ hτ₀
  obtain ⟨W, hW⟩ := Θ₀.unit
  let m : Fin (g + g) → ℤ := (↑W⁻¹ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ Pi.single s 1
  have hm : Φ.E *ᵥ m = Pi.single s 1 := by
    rw [← hE₀, ← hW, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hEf : ∀ x : Fl g, IntMatrixBilinearForm Φ.E x (zc m) = x s := by
    intro x
    have hc : ∀ a, (∑ j, (Φ.E a j : ℂ) * (m j : ℂ)) = ((Pi.single s (1 : ℤ) : Fin (g + g) → ℤ) a : ℂ) := by
      intro a; rw [← hm]; simp [Matrix.mulVec, dotProduct]
    simp only [IntMatrixBilinearForm, zc, mul_assoc, ← Finset.mul_sum, hc]
    simp [Pi.single_apply]
  obtain ⟨ε, hε8, -, hper⟩ := theta_quasiperiodic_eighth_root_of_unity h i m
  have hPw : ∀ τ ∈ Φ.T, ∀ r, AnalyticAt ℂ (fun τ => (Φ.P τ *ᵥ zc m) r) τ := by
    intro τ hτ r
    show AnalyticAt ℂ (fun τ => ∑ j, Φ.P τ r j * zc m j) τ
    exact Finset.analyticAt_fun_sum _ fun j _ => (analyticOnNhd_period_entry₂ h r j τ hτ).mul analyticAt_const
  have hHw : ∀ τ ∈ Φ.T, ∀ r, AnalyticAt ℂ (fun τ => (Φ.η τ *ᵥ zc m) r) τ := by
    intro τ hτ r
    show AnalyticAt ℂ (fun τ => ∑ j, Φ.η τ r j * zc m j) τ
    exact Finset.analyticAt_fun_sum _ fun j _ => (analyticOnNhd_quasiPeriod_entry h r j τ hτ).mul analyticAt_const
  refine ⟨fun τ => Φ.P τ *ᵥ zc m,
    fun τ => ε ^ 7 * exp (-((1 / 2 : ℂ) * ((Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m)))), ?_, ?_, ?_⟩
  · intro τ hτ
    exact AnalyticAt.pi (f := fun r τ => (Φ.P τ *ᵥ zc m) r) fun r => hPw τ hτ r
  · intro τ hτ
    have hd : AnalyticAt ℂ (fun τ => (Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m)) τ := by
      show AnalyticAt ℂ (fun τ => ∑ r, (Φ.η τ *ᵥ zc m) r * (Φ.P τ *ᵥ zc m) r) τ
      exact Finset.analyticAt_fun_sum _ fun r _ => (hHw τ hτ r).mul (hPw τ hτ r)
    exact analyticAt_const.mul ((analyticAt_const.mul hd).neg.cexp')
  intro τ hτ x
  dsimp only
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein τ hτ
  have hl := Θ.leg x (zc m)
  simp only [hP, hη, hE] at hl
  have h1 := hper τ hτ x 0
  have key : -((Φ.η τ *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P τ *ᵥ x + Φ.P τ *ᵥ zc m)) =
      (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc m) + (1 / 2 : ℂ) * ((Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m))) +
      -((Φ.η τ *ᵥ (x + zc m)) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P τ *ᵥ (x + zc m) + 0)) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_smul, smul_add, smul_eq_mul, add_zero]
    linear_combination (1 / 2 : ℂ) * hl
  have h2 : Φ.Ψ i x τ (Φ.P τ *ᵥ zc m) = exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc m) +
      (1 / 2 : ℂ) * ((Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m))) * Φ.Ψ i (x + zc m) τ 0 := by
    simp only [Raw.Ψ]
    rw [show Φ.P τ *ᵥ (x + zc m) + 0 = Φ.P τ *ᵥ x + Φ.P τ *ᵥ zc m by rw [Matrix.mulVec_add, add_zero], key]
    simp only [exp_add]; ring
  have e : exp (-((1 / 2 : ℂ) * ((Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m)))) *
      exp (Real.pi * I * x s + (1 / 2 : ℂ) * ((Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m))) * exp (Real.pi * I * x s) =
      exp (2 * Real.pi * I * x s) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [h2, h1, hEf]
  linear_combination (exp (-((1 / 2 : ℂ) * ((Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m)))) *
      exp (Real.pi * I * x s + (1 / 2 : ℂ) * ((Φ.η τ *ᵥ zc m) ⬝ᵥ (Φ.P τ *ᵥ zc m))) * exp (Real.pi * I * x s) *
      Φ.Ψ i x τ 0) * hε8 + Φ.Ψ i x τ 0 * e

end MumfordTateTateForms.LG
