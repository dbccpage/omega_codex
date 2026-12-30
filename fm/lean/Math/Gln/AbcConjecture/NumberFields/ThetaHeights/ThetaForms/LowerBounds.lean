module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.Inequality
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem one_div_le_detDenom (i : Fin g) :
    (1 : ℝ) / detDenom g ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) := by
  have hg : 0 < g := i.pos
  have hn : g ≤ siegelDim g + 1 := by
    unfold siegelDim
    have : 2 * g ≤ g * (g + 1) := by nlinarith
    omega
  have hle : 2 * g.factorial * g * 2 ^ g ≤ detDenom g := by
    unfold detDenom
    gcongr
  rw [Fintype.card_fin]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hle

theorem exists_exp_le_norm_gradientDeterminant_of_analyticGood (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → AnalyticGood g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
        C * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖gradientDeterminant M τ‖ := by
  classical
  obtain ⟨K₀, hK₀, hK₀τ⟩ := exists_exp_le_norm_thetaTerm g hc
  refine ⟨g * K₀, by positivity, fun M hMpos hA => ?_⟩
  have hM₁ := (hA g le_rfl).1
  have hδ : (0 : ℝ) ≤ 1 / detDenom g := by positivity
  have hIwahoriPowerModule : 1 ≤ M := hMpos
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hIwahoriPowerModule
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  obtain ⟨v, hv⟩ : ∃ v : Fin g → Fin g → ℤ, v = fun i => Pi.single i 1 := ⟨_, rfl⟩
  have hv1 : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    simp only [hv, Pi.single_apply]
    split_ifs <;> simp
  have hmw : ∀ i j, monomialWeight {j} (fun k => (v i k : ℝ) / M) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ := by
    intro i j
    rw [hv]
    by_cases h : i = j
    · subst h
      simp [monomialWeight]
    · simp [monomialWeight, Matrix.one_apply_ne h, Pi.single_apply, Ne.symm h]
  choose l hl hlτ using fun i : Fin g => exists_classMoment_eq_sum_levelMoment hMpos (v i)
  refine ⟨1 / 2 * ((M : ℝ)⁻¹) ^ g, by positivity, fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin g → ℂ, θ = fun i => thetaTerm τ 0 fun k => (v i k : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin g) (Fin g) ℂ,
      P = Matrix.of fun i j => classMoment {j} M τ (fun k => (v i k : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin g) (Fin g) ℂ,
      B = Matrix.of fun i j => P i j / (θ i * (M : ℂ)⁻¹) := ⟨_, rfl⟩
  have hθ0 : ∀ i, θ i ≠ 0 := fun i => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hd0 : (M : ℂ)⁻¹ ≠ 0 := inv_ne_zero hMc
  have hBA : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ 1 / detDenom g := by
    intro i j
    have h := hM₁ τ hτ (v i) (hv1 i) {j} (by simp)
    rw [hmw] at h
    have he : B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j =
        (P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i) / (θ i * (M : ℂ)⁻¹) := by
      rw [hB, Matrix.of_apply]
      field_simp [hθ0 i, hd0]
    have hδd : 1 / detDenom g / (M : ℝ) ^ 2 ≤ 1 / detDenom g * ‖(M : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hδ (by positivity) (by nlinarith)
    have hpos : 0 < ‖θ i‖ * ‖(M : ℂ)⁻¹‖ := mul_pos (norm_pos_iff.mpr (hθ0 i)) (norm_pos_iff.mpr hd0)
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i‖ ≤ 1 / detDenom g / (M : ℝ) ^ 2 * ‖θ i‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ 1 / detDenom g * ‖(M : ℂ)⁻¹‖ * ‖θ i‖ := mul_le_mul_of_nonneg_right hδd (norm_nonneg _)
      _ = 1 / detDenom g * (‖θ i‖ * ‖(M : ℂ)⁻¹‖) := by ring
  have hdet : P.det = (∏ i, θ i) * ((∏ _j : Fin g, (M : ℂ)⁻¹) * B.det) := by
    have e1 : P = Matrix.of fun i j => θ i * (Matrix.of fun i j => (fun _ : Fin g => (M : ℂ)⁻¹) j * B i j) i j := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [hθ0 i, hd0]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ _j : Fin g, ‖(M : ℂ)⁻¹‖ = ((M : ℝ)⁻¹) ^ g := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_inv, Complex.norm_natCast]
  have hE : Real.exp (-(g * K₀) * imTrace τ / M ^ 2) ≤ ∏ i, ‖θ i‖ := by
    calc Real.exp (-(g * K₀) * imTrace τ / M ^ 2)
        = ∏ _i : Fin g, Real.exp (-K₀ * imTrace τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ i, ‖θ i‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          rw [hθ]
          exact hK₀τ M τ hτ (v i) (hv1 i)
  have hPl : P = Matrix.of fun i j => ∑ c, l i c * levelMoment {j} M τ 0 c := by
    ext i j
    rw [hP, Matrix.of_apply, Matrix.of_apply, hlτ i {j} τ hτ.1 0]
  have hup : ‖P.det‖ ≤ ‖gradientDeterminant M τ‖ := by
    rw [hPl]
    exact AbcNumberFields.Preliminaries₃.norm_det_sum_le l hl fun c j => levelMoment {j} M τ 0 c
  have hBA' : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) :=
    fun i j => (hBA i j).trans (one_div_le_detDenom i)
  have hBd := AbcNumberFields.Preliminaries₃.half_norm_det_le_of_le 1 B (fun i j => by
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]) (by simp) hBA'
  rw [Matrix.det_one, norm_one] at hBd
  refine le_trans ?_ hup
  rw [hdet, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc 1 / 2 * ((M : ℝ)⁻¹) ^ g * Real.exp (-(g * K₀) * imTrace τ / M ^ 2)
      = Real.exp (-(g * K₀) * imTrace τ / M ^ 2) * (((M : ℝ)⁻¹) ^ g * (1 / 2)) := by ring
    _ ≤ (∏ i, ‖θ i‖) * (((M : ℝ)⁻¹) ^ g * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left hBd (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


theorem exists_exp_le_norm_thetaConstant_of_sameParity_of_analyticGood (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → AnalyticGood g c (M / 2) → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → ∀ s : Characteristic g M,
        ∃ a, SameParity a s ∧ C * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖thetaConstant M τ a‖ := by
  classical
  obtain ⟨K₀, hK₀, hK₀τ⟩ := exists_exp_le_norm_thetaTerm g hc
  refine ⟨K₀, hK₀, fun M hM hA h2 => ⟨1 / 2, by norm_num, fun τ hτ s => ?_⟩⟩
  obtain ⟨N, rfl⟩ := h2
  have hR : RadicalGood g c N := by
    have h := (hA g le_rfl).2
    rwa [Nat.mul_div_cancel_left N two_pos] at h
  have hNpos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  obtain ⟨v, hv⟩ : ∃ v : Fin g → ℕ, v = fun j => (s.1 j : ℕ) % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℕ, e = fun j => (s.2 j : ℕ) % 2 := ⟨_, rfl⟩
  have hv2 : ∀ j, v j ≤ 1 := fun j => by rw [hv]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have he2 : ∀ j, e j ≤ 1 := fun j => by rw [he]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  let a : (Fin g → Fin N) → Characteristic g (2 * N) := fun b =>
    (fun j => ⟨v j, by have := hv2 j; omega⟩, fun j => ⟨e j + 2 * b j, by have := he2 j; have := (b j).isLt; omega⟩)
  have hpar : ∀ b, SameParity (a b) s := fun b j => by
    constructor
    · show v j % 2 = _
      rw [hv]
      exact Nat.mod_mod _ _
    · show (e j + 2 * (b j : ℕ)) % 2 = _
      rw [he]
      dsimp only
      omega
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℝ, u = fun j => ((v j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin g → ℝ, r = fun j => ((e j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  have huN : ∀ j, |(N : ℝ) * u j| ≤ 1 := fun j => by
    have h1 : ((v j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hv2 j
    have h : (N : ℝ) * u j = (v j : ℝ) / 2 := by
      rw [hu]
      push_cast
      field_simp
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  have hdom := hR τ hτ u r huN
  have hterm : Real.exp (-K₀ * imTrace τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ ‖thetaTerm τ 0 u‖ := by
    have h := hK₀τ (2 * N) τ hτ (fun j => (v j : ℤ)) fun j => by
      have := hv2 j
      rw [abs_le]
      constructor <;> omega
    have hu' : (fun j => (((v j : ℤ) : ℝ)) / ((2 * N : ℕ) : ℝ)) = u := by
      rw [hu]
      funext j
      simp
    rwa [hu'] at h
  have hθb : ∀ b : Fin g → Fin N, thetaMoment 0 τ u (fun j => (r j : ℂ) + ((b j : ℕ) : ℂ) / N) =
      thetaConstant (2 * N) τ (a b) := fun b => by
    rw [thetaConstant, thetaFunction_eq_levelMoment, levelMoment]
    congr 1
    funext j
    show (r j : ℂ) + ((b j : ℕ) : ℂ) / N = (0 : Fin g → ℂ) j + (((e j + 2 * (b j : ℕ) : ℕ)) : ℂ) / ((2 * N : ℕ) : ℂ)
    rw [hr, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  have hnorm : ∀ b : Fin g → Fin N,
      ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N))‖ = 1 := fun b => by
    have h : -(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N) =
        ((-(2 * Real.pi * ∑ j, u j * ((b j : ℕ) : ℝ) / N) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  have havg : ‖classMoment 0 N τ u fun j => (r j : ℂ)‖ ≤
      ((N : ℝ) ^ g)⁻¹ * ∑ b : Fin g → Fin N, ‖thetaConstant (2 * N) τ (a b)‖ := by
    rw [classMoment_eq_sum 0 hNpos hτ.1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (by positivity)
    rw [norm_mul, hnorm b, one_mul, hθb b]
  have hsum : ∑ _b : Fin g → Fin N, ‖classMoment 0 N τ u fun j => (r j : ℂ)‖ ≤
      ∑ b : Fin g → Fin N, ‖thetaConstant (2 * N) τ (a b)‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (le_inv_mul_iff₀ (by positivity)).mp havg
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le ⟨fun _ => ⟨0, hNpos⟩, Finset.mem_univ _⟩ hsum
  refine ⟨a b, hpar b, ?_⟩
  calc 1 / 2 * Real.exp (-K₀ * imTrace τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ 1 / 2 * ‖thetaTerm τ 0 u‖ :=
        mul_le_mul_of_nonneg_left hterm (by norm_num)
    _ ≤ ‖classMoment 0 N τ u fun j => (r j : ℂ)‖ := by linarith
    _ ≤ ‖thetaConstant (2 * N) τ (a b)‖ := hb


theorem exists_exp_le_norm_gradientDeterminant (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
        C * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖gradientDeterminant M τ‖ := by
  obtain ⟨K, hK, h⟩ := exists_exp_le_norm_gradientDeterminant_of_analyticGood g hc
  obtain ⟨M₀, hM₀⟩ := exists_analyticGood g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    h M (le_trans (le_max_right _ _) hM) (hM₀ M (le_trans (le_max_left _ _) hM))⟩

theorem exists_exp_le_norm_thetaConstant_of_sameParity (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → ∀ s : Characteristic g M,
        ∃ a, SameParity a s ∧ C * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖thetaConstant M τ a‖ := by
  obtain ⟨K, hK, h⟩ := exists_exp_le_norm_thetaConstant_of_sameParity_of_analyticGood g hc
  obtain ⟨M₀, hM₀⟩ := exists_analyticGood g hc
  exact ⟨2 * M₀ + 2, K, hK, fun M hM h2 => h M (by omega) (hM₀ _ (by omega)) h2⟩

end AbcNumberFields.ThetaHeights
