import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.MiddleUnipotent
set_option autoImplicit false
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitUnipotentCoordinates

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable (Q : QS G) (n r : ℕ)

abbrev SplitUnipotentCoordinates₂ (n r : ℕ) : Type := ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K)

def Tm (z : SplitUnipotentCoordinates₂ Q n r) : SplitUnipotentCoordinates₂ Q n r :=
  ((fun p => (MiddleUnipotentInverse Q n r z.1.1 * Q.splitLocalYElement n r z.1.1 z.1.2) p.1.1 p.1.2,
    fun p => (MiddleUnipotentInverse Q n r z.1.1 * Q.splitLocalYElement n r z.1.1 z.1.2) p.1.1 p.1.2),
   fun p => (MiddleUnipotentInverse Q n r z.1.1 * Q.splitLocalYElement n r (-z.1.1) z.2) p.1.1 p.1.2)

theorem T_one (z : SplitUnipotentCoordinates₂ Q n r) : Q.splitLocalYElement n r (Tm Q n r z).1.1 (Tm Q n r z).1.2 = MiddleUnipotentInverse Q n r z.1.1 * Q.splitLocalYElement n r z.1.1 z.1.2 :=
  repr Q n r _ (Z_diag Q n r _ _ _) (Z_zero Q n r _ _ _)

theorem T_two (z : SplitUnipotentCoordinates₂ Q n r) : Q.splitLocalYElement n r 0 (Tm Q n r z).2 = MiddleUnipotentInverse Q n r z.1.1 * Q.splitLocalYElement n r (-z.1.1) z.2 := by
  have h0 : (0 : QL.InertMiddleCoordinates n r → Q.x.K) = fun p => (MiddleUnipotentInverse Q n r z.1.1 * Q.splitLocalYElement n r (-z.1.1) z.2) p.1.1 p.1.2 := by
    funext p
    obtain ⟨⟨i, j⟩, hij, hi, hj⟩ := p
    simp only
    rw [middleUnipotentInverse_mul_apply_middle Q n r _ _ _ i j hi hj, Pinv_mul_yU1_neg, Matrix.one_apply, if_neg (ne_of_lt hij)]
    rfl
  rw [h0]
  exact repr Q n r _ (Z_diag Q n r _ _ _) (Z_zero Q n r _ _ _)

theorem e_one (z : SplitUnipotentCoordinates₂ Q n r) : Q.splitLocalYElement n r z.1.1 z.1.2 = Q.splitLocalYElement n r (-z.1.1) 0 * Q.splitLocalYElement n r (Tm Q n r z).1.1 (Tm Q n r z).1.2 := by
  rw [T_one, MiddleUnipotentInverse, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [det_y]; exact isUnit_one), Matrix.one_mul]

theorem e_two (z : SplitUnipotentCoordinates₂ Q n r) : Q.splitLocalYElement n r (-z.1.1) z.2 = Q.splitLocalYElement n r (-z.1.1) 0 * Q.splitLocalYElement n r 0 (Tm Q n r z).2 := by
  rw [T_two, MiddleUnipotentInverse, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [det_y]; exact isUnit_one), Matrix.one_mul]

def md (i : Fin n) : Prop := r ≤ i.val ∧ i.val < n - r

theorem comm_mid (A P : Matrix (Fin n) (Fin n) Q.x.K)
    (hA : ∀ i j, (md n r i ∨ md n r j) → A i j = if i = j then 1 else 0)
    (hP : ∀ i j, ¬ (md n r i ∧ md n r j) → P i j = if i = j then 1 else 0) : A * P = P * A := by
  have L : ∀ i j, (A * P) i j = if md n r i ∧ md n r j then P i j else A i j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : md n r i
    · rw [Finset.sum_eq_single i (fun x _ hx => by rw [hA i x (Or.inl hi), if_neg hx.symm, zero_mul]) (by simp),
        hA i i (Or.inl hi), if_pos rfl, one_mul]
      by_cases hj : md n r j
      · rw [if_pos ⟨hi, hj⟩]
      · rw [if_neg (fun h => hj h.2), hP i j (fun h => hj h.2), hA i j (Or.inl hi)]
    · rw [if_neg (fun h => hi h.1)]
      by_cases hj : md n r j
      · rw [hA i j (Or.inr hj), if_neg (by rintro rfl; exact hi hj)]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : md n r x
        · rw [hA i x (Or.inr hx), if_neg (by rintro rfl; exact hi hx), zero_mul]
        · rw [hP x j (fun h => hx h.1), if_neg (by rintro rfl; exact hx hj), mul_zero]
      · rw [Finset.sum_eq_single j (fun x _ hx => by rw [hP x j (fun h => hj h.2), if_neg hx, mul_zero]) (by simp),
          hP j j (fun h => hj h.2), if_pos rfl, mul_one]
  have R : ∀ i j, (P * A) i j = if md n r i ∧ md n r j then P i j else A i j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : md n r j
    · rw [Finset.sum_eq_single j (fun x _ hx => by rw [hA x j (Or.inr hj), if_neg hx, mul_zero]) (by simp),
        hA j j (Or.inr hj), if_pos rfl, mul_one]
      by_cases hi : md n r i
      · rw [if_pos ⟨hi, hj⟩]
      · rw [if_neg (fun h => hi h.1), hP i j (fun h => hi h.1), hA i j (Or.inr hj)]
    · rw [if_neg (fun h => hj h.2)]
      by_cases hi : md n r i
      · rw [hA i j (Or.inl hi), if_neg (by rintro rfl; exact hj hi)]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : md n r x
        · rw [hA x j (Or.inl hx), if_neg (by rintro rfl; exact hj hx), mul_zero]
        · rw [hP i x (fun h => hx h.2), if_neg (by rintro rfl; exact hx hi), zero_mul]
      · rw [Finset.sum_eq_single i (fun x _ hx => by rw [hP i x (fun h => hi h.1), if_neg hx.symm, zero_mul]) (by simp),
          hP i i (fun h => hi h.1), if_pos rfl, one_mul]
  exact Matrix.ext fun i j => by rw [L, R]

theorem P_mid (a : QL.InertMiddleCoordinates n r → Q.x.K) (i j : Fin n) (h : ¬ (md n r i ∧ md n r j)) :
    Q.splitLocalYElement n r a 0 i j = if i = j then 1 else 0 :=
  P_supp Q n r a i j (fun h' => h ⟨⟨h'.1, by omega⟩, ⟨by omega, h'.2.2⟩⟩)

theorem upperLeftBlockEmbed_apply_of_middle (a : Matrix (Fin r) (Fin r) Q.x.K) (i j : Fin n) (h : md n r i ∨ md n r j) :
    upperLeftBlockEmbed n a i j = if i = j then 1 else 0 := by
  unfold md at h
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  rw [dif_neg (by omega)]

theorem s0_mid (i j : Fin n) (h : md n r i ∨ md n r j) :
    (blockSwapMatrix n r : Matrix (Fin n) (Fin n) Q.x.K) i j = if i = j then 1 else 0 := by
  unfold md at h
  simp only [blockSwapMatrix, Matrix.of_apply]
  by_cases e : i = j
  · subst e; split_ifs <;> first | rfl | omega
  · have e' : i.val ≠ j.val := Fin.val_ne_of_ne e
    rw [if_neg e]
    split_ifs <;> first | rfl | omega

theorem key_mat (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (m : QL.InertMiddleCoordinates n r → Q.x.K) (Z1 Z2 : Matrix (Fin n) (Fin n) Q.x.K) :
    (upperLeftBlockEmbed n a₁ * (Q.splitLocalYElement n r (-m) 0 * Z1))⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂ * (Q.splitLocalYElement n r (-m) 0 * Z2)) =
      (upperLeftBlockEmbed n a₁ * Z1)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂ * Z2) := by
  have hP := P_mid Q n r (-m)
  have c1 := comm_mid Q n r (upperLeftBlockEmbed n a₁) _ (upperLeftBlockEmbed_apply_of_middle Q n r a₁) hP
  have c2 := comm_mid Q n r (upperLeftBlockEmbed n a₂) _ (upperLeftBlockEmbed_apply_of_middle Q n r a₂) hP
  have cs := comm_mid Q n r (blockSwapMatrix n r) _ (s0_mid Q n r) hP
  have hi : (Q.splitLocalYElement n r (-m) 0)⁻¹ * Q.splitLocalYElement n r (-m) 0 = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [det_y]; exact isUnit_one)
  have h1 : upperLeftBlockEmbed n a₁ * (Q.splitLocalYElement n r (-m) 0 * Z1) = Q.splitLocalYElement n r (-m) 0 * (upperLeftBlockEmbed n a₁ * Z1) := by
    rw [← Matrix.mul_assoc, c1, Matrix.mul_assoc]
  have h2 : upperLeftBlockEmbed n a₂ * (Q.splitLocalYElement n r (-m) 0 * Z2) = Q.splitLocalYElement n r (-m) 0 * (upperLeftBlockEmbed n a₂ * Z2) := by
    rw [← Matrix.mul_assoc, c2, Matrix.mul_assoc]
  have h3 : (Q.splitLocalYElement n r (-m) 0)⁻¹ * blockSwapMatrix n r * (Q.splitLocalYElement n r (-m) 0 * (upperLeftBlockEmbed n a₂ * Z2)) = blockSwapMatrix n r * (upperLeftBlockEmbed n a₂ * Z2) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockSwapMatrix n r), cs, Matrix.mul_assoc, ← Matrix.mul_assoc (Q.splitLocalYElement n r (-m) 0)⁻¹, hi,
      Matrix.one_mul]
  rw [h1, h2, Matrix.mul_inv_rev, Matrix.mul_assoc _ (Q.splitLocalYElement n r (-m) 0)⁻¹ (blockSwapMatrix n r), Matrix.mul_assoc _ (_ * _) _, h3]
  simp only [Matrix.mul_assoc]

theorem sd_mul (A B : Matrix (Fin n) (Fin n) Q.x.K) (hA : ∀ i j : Fin n, j.val < i.val → A i j = 0) (hA1 : ∀ i, A i i = 1)
    (hB : ∀ i j : Fin n, j.val < i.val → B i j = 0) (hB1 : ∀ i, B i i = 1) (i j : Fin n) (h : i.val + 1 = j.val) :
    (A * B) i j = A i j + B i j := by
  have hij : i ≠ j := fun e => by rw [e] at h; omega
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij (fun x _ hx => ?_) (by simp) (by simp), hA1, hB1, one_mul, mul_one,
    add_comm]
  have h1 : x.val ≠ i.val := Fin.val_ne_of_ne hx.1
  have h2 : x.val ≠ j.val := Fin.val_ne_of_ne hx.2
  rcases Nat.lt_or_gt_of_ne h1 with h3 | h3
  · rw [hA i x h3, zero_mul]
  · rw [hB x j (by omega), mul_zero]

theorem psi_mul (a a' : QL.InertMiddleCoordinates n r → Q.x.K) (b b' : QL.OffBlockIndex n r → Q.x.K) :
    Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r a b * Q.splitLocalYElement n r a' b') = Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r a b) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r a' b') := by
  unfold QS.splitSuperdiagonalCharacter
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 3
  funext i
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact sd_mul Q n _ _ (y_low Q n r a b) (y_diag Q n r a b) (y_low Q n r a' b') (y_diag Q n r a' b') i j h
  · simp

theorem conj_c (c : Circle) : conj (c : ℂ) * c = 1 := by
  rw [Complex.conj_mul', Circle.norm_coe]
  simp

def Hint (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r) (b : SplitUnipotentCoordinates₂ Q n r) : ℂ :=
  Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r b.1.1 b.1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 b.2)) *
      conj (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r b.1.1 b.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 b.2)

theorem splitLocalIntegrand_eq_coordinateChange (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r) (z : SplitUnipotentCoordinates₂ Q n r) :
    ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.SplitLocalIntegrand Q n r Φ a₁ a₂ z = Hint Q n r Φ a₁ a₂ (Tm Q n r z) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.SplitLocalIntegrand Hint
  rw [e_one Q n r z, e_two Q n r z, key_mat, psi_mul, psi_mul, map_mul]
  have := conj_c (Q.D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then Q.splitLocalYElement n r (-z.1.1) 0 i j else 0))
  unfold QS.splitSuperdiagonalCharacter at *
  linear_combination (conj (↑(Q.D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then Q.splitLocalYElement n r (Tm Q n r z).1.1 (Tm Q n r z).1.2 i j else 0)) : ℂ) *
    ↑(Q.D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then Q.splitLocalYElement n r 0 (Tm Q n r z).2 i j else 0)) *
    Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r (Tm Q n r z).1.1 (Tm Q n r z).1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 (Tm Q n r z).2))) * this

end ArtinGaloisProofs.SplitUnipotentCoordinates
