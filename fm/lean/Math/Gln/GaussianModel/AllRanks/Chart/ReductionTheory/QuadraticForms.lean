import Mathlib

noncomputable section

namespace Grand.Tube

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A B : Matrix ι ι ℝ} {c δ R : ℝ}

def quad (A : Matrix ι ι ℝ) (t : ι → ℝ) : ℝ := t ⬝ᵥ A *ᵥ t

def pt (t : ι → ℤ) : ι → ℝ := fun i => t i

def ofInt (γ : Matrix ι κ ℤ) : Matrix ι κ ℝ := γ.map Int.cast

omit [Fintype ι] in
@[simp] theorem pt_apply (t : ι → ℤ) (i) : pt t i = t i := rfl

omit [Fintype ι] in
@[simp] theorem pt_zero : pt (0 : ι → ℤ) = 0 := by ext; simp

omit [Fintype ι] in
theorem pt_add (t u : ι → ℤ) : pt (t + u) = pt t + pt u := by ext; simp

omit [Fintype ι] in
theorem pt_sub (t u : ι → ℤ) : pt (t - u) = pt t - pt u := by ext; simp

omit [Fintype ι] in
theorem pt_smul (a : ℤ) (t : ι → ℤ) : pt (a • t) = (a : ℝ) • pt t := by ext; simp

omit [Fintype ι] in
@[simp] theorem pt_eq_zero {t : ι → ℤ} : pt t = 0 ↔ t = 0 := by simp [funext_iff]

omit [Fintype ι] in
@[simp] theorem pt_single [DecidableEq ι] (i : ι) : pt (Pi.single i 1) = Pi.single i 1 := by
  ext j; simp [Pi.single_apply]

omit [Fintype ι] [Fintype κ] in
@[simp] theorem ofInt_apply (γ : Matrix ι κ ℤ) (i j) : ofInt γ i j = γ i j := rfl

omit [Fintype ι] in
theorem ofInt_mulVec (γ : Matrix ι κ ℤ) (t) : ofInt γ *ᵥ pt t = pt (γ *ᵥ t) := by
  ext; simp [mulVec, dotProduct]

omit [Fintype ι] in
theorem ofInt_mul {μ : Type} (γ : Matrix ι κ ℤ) (γ' : Matrix κ μ ℤ) : ofInt (γ * γ') = ofInt γ * ofInt γ' := by
  ext; simp [Matrix.mul_apply]

omit [Fintype ι] in
@[simp] theorem ofInt_one [DecidableEq ι] : ofInt (1 : Matrix ι ι ℤ) = 1 := by
  ext; simp [Matrix.one_apply]

theorem det_ofInt [DecidableEq ι] (γ : Matrix ι ι ℤ) : (ofInt γ).det = γ.det := (Int.cast_det γ).symm

theorem det_ofInt_sq [DecidableEq ι] (γ : GL ι ℤ) : (ofInt γ.1).det ^ 2 = 1 := by
  rw [det_ofInt]; exact_mod_cast Int.isUnit_sq (isUnits_det_units γ)

theorem dot_nonneg (t : ι → ℝ) : 0 ≤ t ⬝ᵥ t := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_le_dot (t : ι → ℝ) (i) : t i ^ 2 ≤ t ⬝ᵥ t := by
  rw [sq]; exact Finset.single_le_sum (f := fun i => t i * t i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem one_le_dot {t : ι → ℤ} (h : t ≠ 0) : 1 ≤ pt t ⬝ᵥ pt t := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine le_trans ?_ (sq_le_dot _ i)
  have : 0 < t i ^ 2 := sq_pos_of_ne_zero hi
  rw [pt_apply]; exact_mod_cast this

theorem quad_add (A B : Matrix ι ι ℝ) (t) : quad (A + B) t = quad A t + quad B t := by simp [quad, add_mulVec]

theorem quad_sub (A B : Matrix ι ι ℝ) (t) : quad (A - B) t = quad A t - quad B t := by simp [quad, sub_mulVec]

theorem quad_smul (c : ℝ) (A : Matrix ι ι ℝ) (t) : quad (c • A) t = c * quad A t := by simp [quad, smul_mulVec]

@[simp] theorem quad_zero (t : ι → ℝ) : quad 0 t = 0 := by simp [quad]

@[simp] theorem quad_zero_vec (A : Matrix ι ι ℝ) : quad A 0 = 0 := by simp [quad]

@[simp] theorem quad_one [DecidableEq ι] (t : ι → ℝ) : quad 1 t = t ⬝ᵥ t := by simp [quad]

@[simp] theorem quad_single [DecidableEq ι] (A : Matrix ι ι ℝ) (i) : quad A (Pi.single i 1) = A i i := by simp [quad]

theorem quad_smul_vec (A : Matrix ι ι ℝ) (c : ℝ) (t) : quad A (c • t) = c ^ 2 * quad A t := by
  simp only [quad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem quad_conj (A : Matrix ι ι ℝ) (g : Matrix ι κ ℝ) (t) : quad (gᵀ * A * g) t = quad A (g *ᵥ t) := by
  rw [quad, quad, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quad_gram (g : Matrix ι κ ℝ) (t) : quad (gᵀ * g) t = (g *ᵥ t) ⬝ᵥ (g *ᵥ t) := by
  rw [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quad_nonneg (h : A.PosSemidef) (t) : 0 ≤ quad A t := by simpa [quad] using h.dotProduct_mulVec_nonneg t

theorem quad_pos (h : A.PosDef) {t} (ht : t ≠ 0) : 0 < quad A t := by simpa [quad] using h.dotProduct_mulVec_pos ht

theorem posDef_of_quad (h : A.IsHermitian) (p : ∀ t ≠ 0, 0 < quad A t) : A.PosDef :=
  .of_dotProduct_mulVec_pos h fun t ht => by simpa [quad] using p t ht

theorem dot_symm (h : A.IsHermitian) (t u : ι → ℝ) : u ⬝ᵥ A *ᵥ t = t ⬝ᵥ A *ᵥ u := by
  have : Aᵀ = A := by simpa using h.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, this, dotProduct_comm]

theorem quad_add_smul (h : A.IsHermitian) (t u : ι → ℝ) (c : ℝ) :
    quad A (t + c • u) = quad A t + 2 * c * (t ⬝ᵥ A *ᵥ u) + c ^ 2 * quad A u := by
  simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dot_symm h t u]
  ring

theorem two_mul_dot_le (h : A.PosSemidef) (t u : ι → ℝ) : 2 * (t ⬝ᵥ A *ᵥ u) ≤ quad A t + quad A u := by
  have := quad_nonneg h (t + (-1 : ℝ) • u)
  rw [quad_add_smul h.1] at this; linarith

theorem dot_sq_le (h : A.PosSemidef) (t u : ι → ℝ) : (t ⬝ᵥ A *ᵥ u) ^ 2 ≤ quad A t * quad A u := by
  have := discrim_le_zero (a := quad A u) (b := 2 * (t ⬝ᵥ A *ᵥ u)) (c := quad A t) fun c => by
    have := quad_nonneg h (t + c • u)
    rw [quad_add_smul h.1] at this; linarith
  rw [discrim] at this; linarith

theorem dot_sq_le_dot (t u : ι → ℝ) : (t ⬝ᵥ u) ^ 2 ≤ (t ⬝ᵥ t) * (u ⬝ᵥ u) := by
  classical
  simpa using dot_sq_le PosSemidef.one t u

theorem quad_sub_le (h : A.PosSemidef) (t u : ι → ℝ) : quad A (t - u) ≤ 2 * quad A t + 2 * quad A u := by
  have := quad_nonneg h (t + (1 : ℝ) • u)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ u]
  rw [quad_add_smul h.1] at this ⊢; linarith

theorem abs_entry_le (h : A.PosSemidef) (l : ∀ t, quad A t ≤ R * (t ⬝ᵥ t)) (i j) : |A i j| ≤ R := by
  classical
  have d (i) : A i i ≤ R := by simpa using l (Pi.single i 1)
  have e : A i j ^ 2 ≤ A i i * A j j := by simpa using dot_sq_le h (Pi.single i 1) (Pi.single j 1)
  have r : 0 ≤ R := h.diag_nonneg.trans (d i)
  exact abs_le_of_sq_le_sq (e.trans (sq R ▸ mul_le_mul (d i) (d j) h.diag_nonneg r)) r

theorem sum_sum_add (c : ℝ) (a b : ι → ℝ) : ∑ i, ∑ j, c * (a i + b j) = c * Fintype.card ι * (∑ i, a i + ∑ i, b i) := by
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem abs_dot_le {g : Matrix ι ι ℝ} (h : ∀ i j, |g i j| ≤ δ) (t u : ι → ℝ) :
    2 * |t ⬝ᵥ g *ᵥ u| ≤ Fintype.card ι * δ * (t ⬝ᵥ t + u ⬝ᵥ u) := by
  have : |t ⬝ᵥ g *ᵥ u| ≤ ∑ i, ∑ j, δ / 2 * (t i * t i + u j * u j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    have e : |t i| * |u j| ≤ (t i * t i + u j * u j) / 2 := by
      nlinarith [sq_nonneg (|t i| - |u j|), sq_abs (t i), sq_abs (u j)]
    have := mul_le_mul (h i j) e (by positivity) ((abs_nonneg _).trans (h i j))
    rw [abs_mul, abs_mul]; linarith
  rw [sum_sum_add] at this
  simp only [dotProduct] at this ⊢; linarith

theorem quad_le_diag (h : A.PosSemidef) (t : ι → ℝ) : quad A t ≤ Fintype.card ι * ∑ i, A i i * t i ^ 2 := by
  classical
  have : quad A t ≤ ∑ i, ∑ j, 2⁻¹ * (A i i * t i ^ 2 + A j j * t j ^ 2) := by
    simp only [quad, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := two_mul_dot_le h (t i • Pi.single i 1) (t j • Pi.single j 1)
    simp only [quad_smul_vec, quad_single, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    simp at this; linarith
  rw [sum_sum_add] at this
  linarith

theorem quad_le_of_diag (h : A.PosSemidef) (l : ∀ i, A i i ≤ R) (t : ι → ℝ) : quad A t ≤ Fintype.card ι * R * (t ⬝ᵥ t) := by
  refine (quad_le_diag h t).trans ?_
  rw [mul_assoc, dotProduct, Finset.mul_sum _ _ R]
  gcongr _ * ∑ i, ?_ with i
  rw [← sq]; gcongr; exact l i

variable [DecidableEq ι]

open scoped MatrixOrder in
theorem exists_gram (h : A.PosSemidef) : ∃ P : Matrix ι ι ℝ, A = Pᵀ * P := by
  obtain ⟨P, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg
  exact ⟨P, by simpa [star_eq_conjTranspose] using e⟩

theorem exists_diagonal (hA : A.PosDef) (hB : B.IsHermitian) : ∃ (e : (ι → ℝ) → ι → ℝ) (d : ι → ℝ), e.Surjective ∧
    B.det = (∏ i, d i) * A.det ∧ ∀ t, quad A t = ∑ i, e t i ^ 2 ∧ quad B t = ∑ i, d i * e t i ^ 2 := by
  obtain ⟨P, rfl⟩ := exists_gram hA.posSemidef
  have u : IsUnit P.det := by
    have := hA.det_pos; rw [det_mul] at this; exact (right_ne_zero_of_mul this.ne').isUnit
  have hM : (P⁻¹ᵀ * B * P⁻¹).IsHermitian := by simpa using isHermitian_conjTranspose_mul_mul P⁻¹ hB
  obtain ⟨V, d, hV, hd⟩ : ∃ (V : Matrix ι ι ℝ) (d : ι → ℝ), Vᵀ * V = 1 ∧ P⁻¹ᵀ * B * P⁻¹ = Vᵀ * diagonal d * V := by
    refine ⟨hM.eigenvectorUnitary.1ᵀ, hM.eigenvalues, ?_, ?_⟩
    · simpa [star_eq_conjTranspose] using hM.eigenvectorUnitary.2.2
    · simpa [star_eq_conjTranspose] using hM.spectral_theorem
  have a : Pᵀ * P = (V * P)ᵀ * (V * P) := by rw [transpose_mul, mul_assoc, ← mul_assoc Vᵀ, hV, one_mul]
  have b : B = (V * P)ᵀ * diagonal d * (V * P) := calc
    B = (P⁻¹ * P)ᵀ * B * (P⁻¹ * P) := by simp [nonsing_inv_mul _ u]
    _ = Pᵀ * (P⁻¹ᵀ * B * P⁻¹) * P := by simp only [transpose_mul, mul_assoc]
    _ = _ := by rw [hd]; simp only [transpose_mul, mul_assoc]
  have w := hA.det_pos
  rw [a] at w ⊢; rw [b]
  generalize V * P = W at w
  refine ⟨(W *ᵥ ·), d, ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [det_mul] at w
    exact mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul w.ne').isUnit)
  · simp only [det_mul, det_diagonal]; ring
  · simp [quad_gram, dotProduct, sq]
  · rw [quad_conj]; simp only [quad, dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem det_le_of_le (hA : A.PosDef) (hB : B.PosSemidef) (h : ∀ t, quad B t ≤ c * quad A t) :
    B.det ≤ c ^ Fintype.card ι * A.det := by
  obtain ⟨e, d, s, hd, he⟩ := exists_diagonal hA hB.1
  have k (i) : 0 ≤ d i ∧ d i ≤ c := by
    obtain ⟨t, ht⟩ := s (Pi.single i 1)
    simpa [he t, ht, Pi.single_apply] using And.intro (quad_nonneg hB t) (h t)
  rw [hd, ← Finset.card_univ, ← Finset.prod_const]
  have := hA.det_pos
  gcongr with i
  exacts [fun i _ => (k i).1, (k i).2]

theorem quad_mul_det_le (hA : A.PosDef) (hB : B.IsHermitian) (h : ∀ t, quad A t ≤ quad B t) (t) :
    quad B t * A.det ≤ quad A t * B.det := by
  obtain ⟨e, d, s, hd, he⟩ := exists_diagonal hA hB
  have k (i) : 1 ≤ d i := by
    obtain ⟨t, ht⟩ := s (Pi.single i 1)
    simpa [he t, ht, Pi.single_apply] using h t
  rw [hd, ← mul_assoc, (he t).1, (he t).2]
  refine mul_le_mul_of_nonneg_right ?_ hA.det_pos.le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans (k i)) ?_) (sq_nonneg _)
  exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun j _ => k j

def form (g : Matrix ι κ ℝ) (q : Matrix κ κ ℝ) (q' : Matrix ι ι ℝ) : Matrix κ κ ℝ := q + gᵀ * (1 + q')⁻¹ * g

variable {g : Matrix ι κ ℝ} {q p : Matrix κ κ ℝ} {q' p' : Matrix ι ι ℝ} {s s' : ℝ}

theorem form_posSemidef (h : q.PosSemidef) (h' : q'.PosSemidef) : (form g q q').PosSemidef :=
  h.add (by simpa using (PosSemidef.one.add h').inv.conjTranspose_mul_mul_same g)

theorem form_conj {μ : Type} [Fintype μ] (γ : Matrix κ μ ℝ) : form (g * γ) (γᵀ * q * γ) q' = γᵀ * form g q q' * γ := by
  simp only [form, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem quad_form_sharp (g : Matrix ι κ ℝ) (t) : quad (form g 0 0) t = (g *ᵥ t) ⬝ᵥ (g *ᵥ t) := by simp [form, quad_gram]

theorem exists_quad_form (g : Matrix ι κ ℝ) (q) (h : q'.PosSemidef) (t) :
    ∃ ξ, g *ᵥ t = ξ + q' *ᵥ ξ ∧ quad (form g q q') t = quad q t + ξ ⬝ᵥ ξ + quad q' ξ := by
  have u : IsUnit (1 + q').det := (PosDef.one.add_posSemidef h).det_pos.ne'.isUnit
  obtain ⟨ξ, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (g *ᵥ t)
  refine ⟨ξ, by rw [← e, add_mulVec, one_mulVec], ?_⟩
  rw [form, quad_add, quad_conj, ← e, add_assoc]
  congr 1
  rw [quad, mulVec_mulVec, nonsing_inv_mul _ u, dotProduct_comm]
  simp [add_mulVec, quad]

theorem le_quad_form (g : Matrix ι κ ℝ) (q) (h : q'.PosSemidef) (t ξ) :
    quad q t + 2 * (ξ ⬝ᵥ g *ᵥ t) - ξ ⬝ᵥ ξ - quad q' ξ ≤ quad (form g q q') t := by
  obtain ⟨η, e, f⟩ := exists_quad_form g q h t
  have a := two_mul_dot_le h ξ η
  have b := two_mul_dot_le PosSemidef.one ξ η
  simp only [one_mulVec, quad_one] at b
  rw [e, f, dotProduct_add]; linarith

theorem quad_form_le (g : Matrix ι κ ℝ) (q) (h : q'.PosSemidef) (t w) :
    quad (form g q q') t ≤ quad q t + (g *ᵥ t - q' *ᵥ w) ⬝ᵥ (g *ᵥ t - q' *ᵥ w) + quad q' w := by
  obtain ⟨η, e, f⟩ := exists_quad_form g q h t
  have a := two_mul_dot_le h η w
  have b := two_mul_dot_le PosSemidef.one η (g *ᵥ t - q' *ᵥ w)
  have c : η ⬝ᵥ (g *ᵥ t - q' *ᵥ w) = η ⬝ᵥ η + quad q' η - η ⬝ᵥ q' *ᵥ w := by simp [e, quad]
  simp only [one_mulVec, quad_one] at b
  linarith

theorem quad_le_form (g : Matrix ι κ ℝ) (q) (h : q'.PosSemidef) (t) : quad q t ≤ quad (form g q q') t := by
  simpa using le_quad_form g q h t 0

theorem form_le_length (g : Matrix ι κ ℝ) (q) (h : q'.PosSemidef) (t) :
    quad (form g q q') t ≤ quad q t + (g *ᵥ t) ⬝ᵥ (g *ᵥ t) := by
  simpa using quad_form_le g q h t 0

theorem length_le_form (g : Matrix ι κ ℝ) (hq : q.PosSemidef) (h : q'.PosSemidef) (hR : 0 ≤ R)
    (l : ∀ ξ, quad q' ξ ≤ R * (ξ ⬝ᵥ ξ)) (t) : quad q t + (g *ᵥ t) ⬝ᵥ (g *ᵥ t) ≤ (1 + R) * quad (form g q q') t := by
  obtain ⟨ξ, e⟩ : ∃ ξ, g *ᵥ t = (1 + R) • ξ := ⟨(1 + R)⁻¹ • (g *ᵥ t), (smul_inv_smul₀ (by positivity) _).symm⟩
  have a := le_quad_form g q h t ξ
  simp only [e, dotProduct_smul, smul_dotProduct, smul_eq_mul] at a ⊢
  have b : quad q t + (1 + R) * (ξ ⬝ᵥ ξ) ≤ quad (form g q q') t := by linarith [l ξ]
  nlinarith [mul_nonneg hR (quad_nonneg hq t)]

theorem form_posDef (hq : q.PosSemidef) (h : q'.PosSemidef) (l : ∀ t ≠ 0, 0 < quad q t + (g *ᵥ t) ⬝ᵥ (g *ᵥ t)) :
    (form g q q').PosDef := by
  refine posDef_of_quad (form_posSemidef hq h).1 fun t ht => ?_
  have r : 0 ≤ Fintype.card ι * ∑ i, q' i i := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => h.diag_nonneg)
  have := length_le_form g hq h r (quad_le_of_diag h fun i =>
    Finset.single_le_sum (f := fun i => q' i i) (fun _ _ => h.diag_nonneg) (Finset.mem_univ i)) t
  exact pos_of_mul_pos_right ((l t ht).trans_le this) (by linarith)

theorem form_flow_le (g : Matrix ι κ ℝ) (hq : q.PosSemidef) (h : q'.PosSemidef) (hs : 1 ≤ s) (t) :
    quad (form g (s⁻¹ • q) (s • q')) t ≤ quad (form g q q') t := by
  obtain ⟨ξ, e, f⟩ := exists_quad_form g (s⁻¹ • q) (h.smul (zero_le_one.trans hs)) t
  have a := le_quad_form g q h t ξ
  rw [e, dotProduct_add, ← quad] at a
  rw [f]; simp only [quad_smul] at a ⊢
  nlinarith [quad_nonneg hq t, quad_nonneg h ξ, inv_le_one_of_one_le₀ hs]

theorem le_form_flow (g : Matrix ι κ ℝ) (q) (h : q'.PosSemidef) (hs : 1 ≤ s) (t) :
    quad (form g q q') t ≤ s * quad (form g (s⁻¹ • q) (s • q')) t := by
  have p : 0 < s := by linarith
  obtain ⟨ξ, e, f⟩ := exists_quad_form g (s⁻¹ • q) (h.smul p.le) t
  have a := quad_form_le g q h t (s • ξ)
  rw [e, smul_mulVec, mulVec_smul, add_sub_cancel_right, quad_smul_vec] at a
  rw [f]; simp only [quad_smul, mul_add, mul_inv_cancel_left₀ p.ne']
  nlinarith [dot_nonneg ξ]

end Grand.Tube
