module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.FiniteFourierTransform
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.DominantTerm
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Derivatives
public import Gln.AbcConjecture.NumberFields.Preliminaries.Matrix.DeterminantBounds
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma monomialWeight_pair (a b : Fin g) (u : Fin g → ℝ) :
    monomialWeight {a, b} u = (u a : ℂ) * u b := by
  simp only [monomialWeight, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem exists_exp_le_norm_frameJacobian_of_analyticGood (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → AnalyticGood g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
        C * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖frameJacobian M τ‖ := by
  classical
  obtain ⟨v, hv, hA⟩ := AbcNumberFields.Preliminaries₃.exists_det_quadraticMonomials_ne_zero g
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← hAdef] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast hv s j
    cases t with
    | none => simp [hAdef]
    | some p =>
      rw [hAdef, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have hAdelicDetProperties : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have hAZ : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [hAdef, hZ]
    have hZ0 : Z.det ≠ 0 := fun h => hA (by rw [hAZ, h, Int.cast_zero])
    rw [hAZ, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hZ0
  set δ : ℝ := 1 / detDenom g with hδdef
  have hδ : 0 < δ := by
    have := two_le_detDenom g
    positivity
  have hδA : ∀ B : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine AbcNumberFields.Preliminaries₃.half_norm_det_le_of_le A B hA1 hAdelicDetProperties fun i j => ?_
    have h := hB i j
    rw [hδdef, detDenom, ← card_option_siegelIndex] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, hK₀τ⟩ := exists_exp_le_norm_thetaTerm g hc
  refine ⟨Fintype.card (Option (SiegelIndex g)) * K₀, by positivity, fun M hMpos hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have hIwahoriPowerModule : 1 ≤ M := hMpos
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hIwahoriPowerModule
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (SiegelIndex g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (SiegelIndex g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hd0 : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, hMc]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, monomialWeight (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, hAdef, monomialWeight]
    | some p =>
      simp only [hw, hd, hAdef, Option.elim, monomialWeight_pair, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl hlτ using fun s : Option (SiegelIndex g) =>
    AbcNumberFields.ThetaHeights.exists_classMoment_eq_sum_levelMoment hMpos (v s)
  have hApos : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SiegelIndex g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (SiegelIndex g) → ℂ,
      θ = fun s => thetaTerm τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℂ,
      P = Matrix.of fun s t => classMoment (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have hθ0 : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (hv s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [hθ0 s, hd0 t]
    have hδd : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (hθ0 s)) (norm_pos_iff.mpr (hd0 t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right hδd (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have hdet : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [hθ0 s, hd0 t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SiegelIndex g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (SiegelIndex g)) * K₀) * imTrace τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (SiegelIndex g)) * K₀) * imTrace τ / M ^ 2)
        = ∏ _s : Option (SiegelIndex g), Real.exp (-K₀ * imTrace τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact hK₀τ M τ hτ (v s) (hv s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (thetaConstant M τ c) fun p => thetaConstantDeriv M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, hlτ s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (thetaFunction_eq_levelMoment M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (thetaConstantDeriv_eq_levelMoment M hτ.1 c p).symm
  have hup : ‖P.det‖ ≤ ‖frameJacobian M τ‖ := by
    rw [hPl]
    exact AbcNumberFields.Preliminaries₃.norm_det_sum_le l hl fun c t => t.elim (thetaConstant M τ c) fun p =>
      thetaConstantDeriv M τ c p
  refine le_trans ?_ hup
  rw [hdet, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SiegelIndex g) *
        Real.exp (-(Fintype.card (Option (SiegelIndex g)) * K₀) * imTrace τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (SiegelIndex g)) * K₀) * imTrace τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SiegelIndex g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SiegelIndex g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (hδA B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem exists_exp_le_norm_frameJacobian (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
        C * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖frameJacobian M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := exists_exp_le_norm_frameJacobian_of_analyticGood g hc
  obtain ⟨M₀, hM₀⟩ := exists_analyticGood g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (hM₀ M (le_trans (le_max_left _ _) hM))⟩

end AbcNumberFields.ThetaHeights
