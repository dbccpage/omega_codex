import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.MinkowskiReduction

noncomputable section

namespace Grand.Tube

open Matrix

variable {j j' : ℕ} {Q Q₁ : Matrix (Fin j) (Fin j) ℝ} {Q' : Matrix (Fin j') (Fin j') ℝ} {R R' κ : ℝ}

def Spaced (Q : Matrix (Fin j) (Fin j) ℝ) (R : ℝ) : Prop := ∀ t ≠ 0, 1 ≤ R * quad Q (pt t)

def Spans (Q : Matrix (Fin j) (Fin j) ℝ) (R : ℝ) : Prop :=
  ∃ A : Matrix (Fin j) (Fin j) ℤ, A.det ≠ 0 ∧ ∀ i, quad Q (pt (A.col i)) ≤ R

def Embeds (Q : Matrix (Fin j) (Fin j) ℝ) (Q' : Matrix (Fin j') (Fin j') ℝ) (κ : ℝ) : Prop :=
  ∃ A : Matrix (Fin j') (Fin j) ℤ, (∀ t, A *ᵥ t = 0 → t = 0) ∧ ∀ t, quad Q' (ofInt A *ᵥ t) ≤ κ * quad Q t

theorem det_ne_zero_iff {A : Matrix (Fin j) (Fin j) ℤ} : A.det ≠ 0 ↔ ∀ t, A *ᵥ t = 0 → t = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]; simp [not_imp_not]

theorem Spaced.mono (h : Spaced Q R) (p : Q.PosSemidef) (l : R ≤ R') : Spaced Q R' :=
  fun t z => (h t z).trans (mul_le_mul_of_nonneg_right l (quad_nonneg p _))

theorem Spans.mono (h : Spans Q R) (l : R ≤ R') : Spans Q R' := h.imp fun _ h => ⟨h.1, fun i => (h.2 i).trans l⟩

theorem spaced_of_lower (h : ∀ t, t ⬝ᵥ t ≤ R * quad Q t) : Spaced Q R := fun _ z => (one_le_dot z).trans (h _)

theorem spans_of_upper (h : ∀ t, quad Q t ≤ R * (t ⬝ᵥ t)) : Spans Q R :=
  ⟨1, by simp, fun i => by rw [← mulVec_single_one, one_mulVec]; simpa using h (Pi.single i 1)⟩

theorem Embeds.rank_le (h : Embeds Q Q' κ) : j ≤ j' := by
  obtain ⟨A, i, -⟩ := h
  simpa using LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) ((injective_iff_map_eq_zero _).2 i)

theorem Embeds.spaced (h : Embeds Q Q' κ) (r : 0 ≤ R) (s : Spaced Q' R) : Spaced Q (κ * R) := fun t z => by
  obtain ⟨A, i, l⟩ := h
  have := mul_le_mul_of_nonneg_left (l (pt t)) r
  rw [ofInt_mulVec] at this; linarith [s _ (mt (i t) z)]

theorem Embeds.spans (h : Embeds Q Q₁ κ) (k : 0 ≤ κ) (s : Spans Q R) : Spans Q₁ (κ * R) := by
  obtain ⟨A, i, l⟩ := h
  obtain ⟨B, d, b⟩ := s
  refine ⟨A * B, by rw [det_mul]; exact mul_ne_zero (det_ne_zero_iff.2 i) d, fun i => ?_⟩
  rw [← mulVec_single_one, ← mulVec_mulVec, mulVec_single_one, ← ofInt_mulVec]
  exact (l _).trans (mul_le_mul_of_nonneg_left (b i) k)

theorem turn_embeds (Q : Matrix (Fin j) (Fin j) ℝ) (γ : GL (Fin j) ℤ) : Embeds ((ofInt γ.1)ᵀ * Q * ofInt γ.1) Q 1 :=
  ⟨γ.1, det_ne_zero_iff.1 (isUnits_det_units γ).ne_zero, fun t => by rw [quad_conj, one_mul]⟩

theorem embeds_turn (Q : Matrix (Fin j) (Fin j) ℝ) (γ : GL (Fin j) ℤ) : Embeds Q ((ofInt γ.1)ᵀ * Q * ofInt γ.1) 1 :=
  ⟨γ⁻¹.1, det_ne_zero_iff.1 (isUnits_det_units _).ne_zero, fun t => by
    rw [quad_conj, mulVec_mulVec, ← ofInt_mul, Units.mul_inv]; simp⟩

theorem spaced_turn (r : 0 ≤ R) (γ : GL (Fin j) ℤ) : Spaced ((ofInt γ.1)ᵀ * Q * ofInt γ.1) R ↔ Spaced Q R :=
  ⟨fun h => one_mul R ▸ (embeds_turn Q γ).spaced r h, fun h => one_mul R ▸ (turn_embeds Q γ).spaced r h⟩

theorem spans_turn (γ : GL (Fin j) ℤ) : Spans ((ofInt γ.1)ᵀ * Q * ofInt γ.1) R ↔ Spans Q R :=
  ⟨fun h => one_mul R ▸ (turn_embeds Q γ).spans zero_le_one h, fun h => one_mul R ▸ (embeds_turn Q γ).spans zero_le_one h⟩

theorem Embeds.reverse (h : Embeds Q Q₁ 1) (p : Q.PosDef) (p₁ : Q₁.PosDef) :
    Q₁.det ≤ Q.det ∧ ∀ κ, Q.det ≤ κ * Q₁.det → Embeds Q₁ Q κ := by
  obtain ⟨A, i, l⟩ := h
  have z := det_ne_zero_iff.2 i
  have o : (1 : ℝ) ≤ (A.det : ℝ) ^ 2 := by exact_mod_cast sq_pos_of_ne_zero z
  have d : ((ofInt A)ᵀ * Q₁ * ofInt A).det = (A.det : ℝ) ^ 2 * Q₁.det := by rw [det_mul, det_mul, det_transpose, det_ofInt]; ring
  have q : ((ofInt A)ᵀ * Q₁ * ofInt A).PosDef := by
    simpa using p₁.conjTranspose_mul_mul_same (B := ofInt A) (mulVec_injective_iff_isUnit.2 (by simpa [isUnit_iff_isUnit_det, det_ofInt] using z))
  simp only [← quad_conj] at l
  have w := p₁.det_pos
  refine ⟨?_, fun κ k => ⟨A.adjugate, det_ne_zero_iff.1 (by rw [det_adjugate]; exact pow_ne_zero _ z), fun t => ?_⟩⟩
  · have := det_le_of_le p q.posSemidef l
    rw [d, one_pow] at this; nlinarith
  have := quad_mul_det_le q p.1 (by simpa using l) (ofInt A.adjugate *ᵥ t)
  have e : ofInt A * ofInt A.adjugate = (A.det : ℝ) • 1 := by
    rw [← ofInt_mul, mul_adjugate]; ext; simp only [ofInt_apply, Matrix.smul_apply]; simp [Matrix.one_apply]
  rw [d, quad_conj, mulVec_mulVec, e, smul_mulVec, one_mulVec, quad_smul_vec] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left k (mul_nonneg (zero_le_one.trans o) (quad_nonneg p₁.posSemidef t))]

theorem Spans.spaced_inv (p : Q.PosDef) (h : Spans Q⁻¹ R) : Spaced Q R := fun t z => by
  obtain ⟨A, d, l⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (mt (det_ne_zero_iff.1 (det_transpose A ▸ d) t) z)
  have o : (1 : ℝ) ≤ (pt (A.col i) ⬝ᵥ pt t) ^ 2 := by
    simp only [dotProduct, pt_apply]; exact_mod_cast sq_pos_of_ne_zero hi
  have e : Q⁻¹ *ᵥ Q *ᵥ pt t = pt t := by rw [mulVec_mulVec, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mulVec]
  have := dot_sq_le p.inv.posSemidef (pt (A.col i)) (Q *ᵥ pt t)
  rw [show quad Q⁻¹ (Q *ᵥ pt t) = quad Q (pt t) by rw [quad, e, dotProduct_comm]; rfl, e] at this
  exact (o.trans this).trans (mul_le_mul_of_nonneg_right (l i) (quad_nonneg p.posSemidef _))

variable (j) in
theorem exists_round : ∃ C ≥ (1 : ℝ), ∀ Q : Matrix (Fin j) (Fin j) ℝ, Q.PosDef → ∃ γ : GL (Fin j) ℤ, ∀ R ≥ 0,
    (Spaced Q R → ∀ t, t ⬝ᵥ t ≤ C * R * quad ((ofInt γ.1)ᵀ * Q * ofInt γ.1) t) ∧
    (Spans Q R → ∀ t, quad ((ofInt γ.1)ᵀ * Q * ofInt γ.1) t ≤ C * R * (t ⬝ᵥ t)) := by
  obtain ⟨C, c, h⟩ := exists_reduced j
  refine ⟨(j + 1) * C, by nlinarith [j.cast_nonneg (α := ℝ)], fun Q p => (h Q p).imp fun γ h R r => ?_⟩
  have q : ((ofInt γ.1)ᵀ * Q * ofInt γ.1).PosSemidef := by simpa using p.posSemidef.conjTranspose_mul_mul_same (ofInt γ.1)
  rw [← spaced_turn r γ, ← spans_turn γ]
  generalize (ofInt γ.1)ᵀ * Q * ofInt γ.1 = P at h q
  refine ⟨fun s t => ?_, fun ⟨A, d, l⟩ t => ?_⟩
  · have : t ⬝ᵥ t ≤ ∑ _ : Fin j, R * (C * quad P t) := Finset.sum_le_sum fun i _ => by
      have : 1 ≤ R * P i i := by simpa using s (Pi.single i 1) (by simp)
      nlinarith [mul_le_mul_of_nonneg_left (h t i) r, sq_nonneg (t i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith [mul_nonneg (by positivity : 0 ≤ C * R) (quad_nonneg q t)]
  refine (quad_le_of_diag q (R := C * R) (fun i => ?_) t).trans ?_
  · obtain ⟨k, z⟩ : ∃ k, A i k ≠ 0 := by contrapose! d; exact det_eq_zero_of_row_eq_zero i d
    have o : (1 : ℝ) ≤ pt (A.col k) i ^ 2 := by rw [pt_apply]; exact_mod_cast sq_pos_of_ne_zero z
    exact ((le_mul_of_one_le_right q.diag_nonneg o).trans (h _ i)).trans (by gcongr; exact l k)
  · rw [Fintype.card_fin]; linarith [mul_nonneg (by positivity : 0 ≤ C * R) (dot_nonneg t)]

theorem upper_of_lower (p : Q.PosDef) (r : 1 ≤ R) (h : ∀ t, t ⬝ᵥ t ≤ R * quad Q t) (t) : quad Q t ≤ R ^ j * Q.det * (t ⬝ᵥ t) := by
  have := quad_mul_det_le PosDef.one (p.posSemidef.smul (zero_le_one.trans r)).1 (by simpa [quad_smul] using h) t
  simp only [quad_smul, det_one, det_smul, quad_one, Fintype.card_fin] at this
  nlinarith [quad_nonneg p.posSemidef t]

theorem lower_of_upper (p : Q.PosDef) (r : 1 ≤ R) (h : ∀ t, quad Q t ≤ R * (t ⬝ᵥ t)) (t) : Q.det * (t ⬝ᵥ t) ≤ R ^ j * quad Q t := by
  have := quad_mul_det_le p (PosSemidef.one.smul (zero_le_one.trans r)).1 (by simpa [quad_smul] using h) t
  simp only [quad_smul, det_one, det_smul, quad_one, Fintype.card_fin] at this
  nlinarith [mul_nonneg p.det_pos.le (dot_nonneg t)]

end Grand.Tube
