import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.NormalFormInverse
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Grading

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

open scoped MatrixOrder in
theorem det_le_det_add_posSemidef {Y N : Mat ℝ g} (hY : Y.PosDef) (hN : N.PosSemidef) : Y.det ≤ (Y + N).det := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.posSemidef.nonneg
  have p := hY.det_pos
  have c : IsUnit C.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at p
  have hM := hN.conjTranspose_mul_mul_same C⁻¹
  have e : star C * C + N = star C * (1 + C⁻¹ᴴ * N * C⁻¹) * C := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      star_eq_conjTranspose, ← conjTranspose_mul, nonsing_inv_mul _ c, Matrix.mul_assoc,
      nonsing_inv_mul _ c]
    simp
  generalize C⁻¹ᴴ * N * C⁻¹ = M at hM e
  have o : 1 ≤ (1 + M).det := by
    have h := congrArg (Polynomial.eval (-1)) hM.1.charpoly_eq
    rw [eval_charpoly, show scalar (Fin g) (-1 : ℝ) - M = -(1 + M) by rw [map_neg, map_one]; abel,
      det_neg, Polynomial.eval_prod] at h
    have : ∏ i, (1 + hM.1.eigenvalues i) = (1 + M).det := by
      refine mul_left_cancel₀ (pow_ne_zero (Fintype.card (Fin g)) (neg_ne_zero.2 one_ne_zero)) ?_
      rw [h, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp; ring
    rw [← this]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      fun i _ => le_add_of_nonneg_right (hM.eigenvalues_nonneg i)
  rw [e, det_mul, det_mul, det_mul] at *
  nlinarith

def SubexponentialFunctions {T : Type} (t : T → ℝ) (h : ∀ x, 0 ≤ t x) : Subalgebra ℂ (T → ℂ) where
  carrier := {f | ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * Real.exp (ε * t x)}
  mul_mem' {a b} ha hb ε hε := by
    obtain ⟨C, h₁⟩ := ha _ (half_pos hε)
    obtain ⟨D, h₂⟩ := hb _ (half_pos hε)
    refine ⟨C * D, fun x => ?_⟩
    rw [Pi.mul_apply, norm_mul, ← add_halves ε, add_mul, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (h₁ x) (h₂ x) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x))
  add_mem' {a b} ha hb ε hε := by
    obtain ⟨C, h₁⟩ := ha _ hε
    obtain ⟨D, h₂⟩ := hb _ hε
    exact ⟨C + D, fun x => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h₁ x) (h₂ x))⟩
  algebraMap_mem' r ε hε := ⟨‖r‖, fun x =>
    le_mul_of_one_le_right (norm_nonneg r) (Real.one_le_exp (mul_nonneg hε.le (h x)))⟩

section
variable {T : Type}

theorem mem_subexponential_of_linear_bound {t : T → ℝ} {h} {f : T → ℂ} (a b : ℝ) (hf : ∀ x, ‖f x‖ ≤ a + |b| * t x) : f ∈ SubexponentialFunctions t h := by
  refine fun ε hε => ⟨|a| + |b| / ε, fun x => (hf x).trans ?_⟩
  have h₁ := Real.add_one_le_exp (ε * t x)
  have h₂ := mul_nonneg hε.le (h x)
  have h₃ : |b| * t x = |b| / ε * (ε * t x) := by field_simp
  have h₄ : 0 ≤ |b| / ε := by positivity
  rw [h₃]
  nlinarith [abs_nonneg a, le_abs_self a]

variable (𝒜 : Subalgebra ℂ (T → ℂ))

theorem const_mem_functionAlgebra (c : ℂ) : (fun _ => c) ∈ 𝒜 := 𝒜.algebraMap_mem c
theorem ha_sum {ι : Type} [Fintype ι] {f : T → ι → ℂ} (h : ∀ i, (f · i) ∈ 𝒜) :
    (fun x => ∑ i, f x i) ∈ 𝒜 := by
  convert 𝒜.sum_mem (t := Finset.univ) fun i _ => h i using 1; ext; simp
theorem prod_mem_functionAlgebra {ι : Type} [Fintype ι] {f : T → ι → ℂ} (h : ∀ i, (f · i) ∈ 𝒜) :
    (fun x => ∏ i, f x i) ∈ 𝒜 := by
  convert 𝒜.prod_mem (t := Finset.univ) fun i _ => h i using 1; ext; simp
theorem det_mem_functionAlgebra {M : T → Mat ℂ g} (h : ∀ i j, (M · i j) ∈ 𝒜) : (fun x => (M x).det) ∈ 𝒜 := by
  simp only [det_apply']
  exact ha_sum 𝒜 fun σ => 𝒜.mul_mem (const_mem_functionAlgebra 𝒜 _) (prod_mem_functionAlgebra 𝒜 fun i => h _ _)
theorem adjugate_mem_functionAlgebra {M : T → Mat ℂ g} (h : ∀ i j, (M · i j) ∈ 𝒜) (i j) :
    (fun x => (M x).adjugate i j) ∈ 𝒜 := by
  simp only [adjugate_apply]
  refine det_mem_functionAlgebra 𝒜 fun a b => ?_
  simp only [updateRow_apply]
  split_ifs
  exacts [const_mem_functionAlgebra 𝒜 _, h _ _]
theorem block_mem_functionAlgebra {M N P Q : T → Mat ℂ g} (h₁ : ∀ i j, (M · i j) ∈ 𝒜) (h₂ : ∀ i j, (N · i j) ∈ 𝒜)
    (h₃ : ∀ i j, (P · i j) ∈ 𝒜) (h₄ : ∀ i j, (Q · i j) ∈ 𝒜) (i j) :
    (fun x => blk (M x) (N x) (P x) (Q x) i j) ∈ 𝒜 := by
  simp only [blk, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h₁ _ _, h₂ _ _, h₃ _ _, h₄ _ _]
theorem tensorEval_mem_functionAlgebra {n : ℕ} {v : T → Ten ℂ J n} {M : T → Mat ℂ n} (hv : ∀ i, (v · i) ∈ 𝒜)
    (h : ∀ i j, (M · i j) ∈ 𝒜) (s) : (fun x => ev (v x) (M x) s) ∈ 𝒜 :=
  ha_sum 𝒜 fun _ => 𝒜.mul_mem (hv _) (prod_mem_functionAlgebra 𝒜 fun _ => h _ _)
theorem mvPolynomial_eval_mem_functionAlgebra {σ : Type} {v : T → σ → ℂ} (h : ∀ i, (v · i) ∈ 𝒜) (P : MvPolynomial σ ℂ) :
    (fun x => MvPolynomial.eval (v x) P) ∈ 𝒜 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using const_mem_functionAlgebra 𝒜 a
  | add p q hp hq => simp only [map_add]; exact 𝒜.add_mem hp hq
  | mul_X p n hp => simp only [map_mul, MvPolynomial.eval_X]; exact 𝒜.mul_mem hp (h n)

theorem eval_vec_and_chi_mem_functionAlgebra {Z : T → Mat ℂ g} {p : Ix3 g d e → FactorCharacteristic g}
    (h : ∀ i L, L.length ≤ 2 → (fun x => jt (Z x) (p i) L) ∈ 𝒜)
    (hO : ∀ i, (fun x => ev (fun i => (w i : ℂ)) (InversePeriodBlockMatrix (Z x)) i) ∈ 𝒜) (s) (P : MvPolynomial _ ℂ) :
    (fun x => MvPolynomial.eval (vec (Z x) p w s) P) ∈ 𝒜 ∧ (fun x => chiP (Z x) p) ∈ 𝒜 := by
  have h0 := fun i => h i [] (by simp)
  have h1 := fun i a => h i [a] (by simp)
  have D : ∀ i j, (fun x => ScaledThetaMatrixD (Z x) (p ∘ .inl) i j) ∈ 𝒜 := fun i j =>
    𝒜.sub_mem (𝒜.mul_mem (h0 _) (h1 _ _)) (𝒜.mul_mem (h0 _) (h1 _ _))
  have Q : ∀ i j, (fun x => ScaledThetaMatrixQ (Z x) (p ∘ .inl) i j) ∈ 𝒜 := fun i j =>
    𝒜.sub_mem (𝒜.mul_mem (h0 _) (h _ [i, j] le_rfl)) (𝒜.mul_mem (h1 _ _) (h1 _ _))
  have n : (fun x => dn (Z x) (p ∘ .inl) ^ Fintype.card J) ∈ 𝒜 :=
    𝒜.pow_mem (𝒜.mul_mem (𝒜.pow_mem (h0 _) 2) (det_mem_functionAlgebra 𝒜 D)) _
  refine ⟨mvPolynomial_eval_mem_functionAlgebra 𝒜 (fun i => ?_) P, prod_mem_functionAlgebra 𝒜 fun a => h0 _⟩
  rcases i with _ | _ | i
  · exact 𝒜.mul_mem (h0 _) n
  · simp only [vec, num, ← ev_mul]
    exact 𝒜.mul_mem (h0 _) (tensorEval_mem_functionAlgebra 𝒜 hO (block_mem_functionAlgebra 𝒜
      (fun i j => 𝒜.mul_mem (𝒜.pow_mem (h0 _) 4) (adjugate_mem_functionAlgebra 𝒜 D i j)) (fun i j => const_mem_functionAlgebra 𝒜 0)
      (fun i j => 𝒜.mul_mem (𝒜.pow_mem (h0 _) 2)
        (ha_sum 𝒜 fun a => 𝒜.mul_mem (Q i a) (adjugate_mem_functionAlgebra 𝒜 D a j)))
      fun i j => 𝒜.mul_mem (det_mem_functionAlgebra 𝒜 D) (D j i)) s)
  · exact 𝒜.mul_mem (h0 _) n
end

theorem norm_prod_le_norm_mul_pow {f : Fin e → ℂ} {C : ℝ} (c : 1 ≤ C) (h : ∀ a, ‖f a‖ ≤ C) (a) :
    ‖∏ a, f a‖ ≤ ‖f a‖ * C ^ e := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun i _ => h i).trans ?_) (norm_nonneg _)
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ c (by simp)

theorem Red.reg {C : ℝ} (h : Red C u) : Reg (C ^ 2) u := fun v => by
  have p := h.1.2.posSemidef
  have h₁ : v ⬝ᵥ v ≤ C * ∑ i, (u i i).im * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.2.2.1 i, sq_nonneg (v i)]
  have h₂ : 0 ≤ ∑ i, (u i i).im * v i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (p.diag_nonneg (i := i)) (sq_nonneg _)
  have h₃ := h.2.2.2.2 v
  have h₄ : 0 ≤ v ⬝ᵥ u.map im *ᵥ v := p.dotProduct_mulVec_nonneg v
  rcases le_total 0 C with c | c
  · nlinarith [mul_le_mul_of_nonneg_left h₃ c]
  · nlinarith [mul_nonneg (sq_nonneg C) h₄]

theorem tensorEval_inverseFrame_add_smul {S : Mat ℤ g} (hw : der (blk 0 0 S 0) w = 0) (τ : ℂ) :
    ev (fun i => (w i : ℂ)) (InversePeriodBlockMatrix (u + τ • S.map (↑))) = ev (fun i => (w i : ℂ)) (InversePeriodBlockMatrix u) := by
  have m : ∀ a b c d a' b' c' d' : Mat ℂ g, blk a b c d * blk a' b' c' d'
      = blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := fun _ _ _ _ _ _ _ _ => by
    simp [blk, fromBlocks_multiply]
  have e : InversePeriodBlockMatrix (u + τ • S.map (↑)) = (1 + blk 0 0 (-τ • S.map (↑)) 0) * InversePeriodBlockMatrix u := by
    rw [Matrix.add_mul, Matrix.one_mul, InversePeriodBlockMatrix, InversePeriodBlockMatrix, m]
    ext i j
    simp only [blk, reindex_apply, submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp [mul_add, mul_left_comm]
  rw [e, ← ev_mul, ev_one_add (by rw [m]; simp [blk])]
  funext I
  have c : ∀ i j, blk (0 : Mat ℂ g) 0 (-τ • S.map (↑)) 0 i j = -τ * (blk (0 : Mat ℤ g) 0 S 0 i j : ℤ) := fun i j => by
    simp only [blk, reindex_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  have h := congrArg (fun z : ℤ => -τ * (z : ℂ)) (congrFun hw I)
  simp only [der, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Pi.zero_apply, Int.cast_zero, mul_zero] at h
  simp only [der, c, Pi.zero_apply, mul_left_comm _ (-τ), h]

end MumfordTateTateForms.AH
