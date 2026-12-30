import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.ChainRule

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG

section
variable {ι : Type} {g : ℕ}

def JetVariableDegree : ChainRuleVariable ι g → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
def DerivativeCountWeight : ChainRuleVariable ι g → ℕ := Sum.elim (fun x => x.2.degree) (fun _ => 0)

theorem isWeightedHomogeneous_coordinateDerivation (j : Fin (g + g)) (v : ChainRuleVariable ι g) :
    IsWeightedHomogeneous JetVariableDegree (CoordinateDerivation j v) (JetVariableDegree v) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [CoordinateDerivation, Fin.addCases_left]
    rcases v with x | k'
    · simpa [JetVariableDegree] using isWeightedHomogeneous_X ℤ (JetVariableDegree (ι := ι) (g := g)) (Sum.inl (x.1, x.2 + Finsupp.single k 1))
    · exact isWeightedHomogeneous_zero _ _ _
  · rw [CoordinateDerivation, Fin.addCases_right]
    rcases v with x | k'
    · exact isWeightedHomogeneous_zero _ _ _
    · simp only [Sum.elim_inr, JetVariableDegree]
      split_ifs
      · exact isWeightedHomogeneous_one _ _
      · exact isWeightedHomogeneous_zero _ _ _

theorem monomialWeightLe_coordinateDerivation (w : ChainRuleVariable ι g → ℕ) (c : ℕ) (hw : ∀ x k, w (Sum.inl (x.1, x.2 + Finsupp.single k 1)) ≤ w (Sum.inl x) + c)
    (j : Fin (g + g)) (v : ChainRuleVariable ι g) : MonomialWeightLe w (w v + c) (CoordinateDerivation j v) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [CoordinateDerivation, Fin.addCases_left]
    rcases v with x | k'
    · exact monomialWeightLe_mono (hw x k) (monomialWeightLe_X _)
    · exact monomialWeightLe_zero _
  · rw [CoordinateDerivation, Fin.addCases_right]
    rcases v with x | k'
    · exact monomialWeightLe_zero _
    · simp only [Sum.elim_inr]
      split_ifs
      · exact monomialWeightLe_mono (Nat.zero_le _) (by simpa using monomialWeightLe_C (w := w) 1)
      · exact monomialWeightLe_zero _

theorem l1Norm_coordinateDerivation_le_one (j : Fin (g + g)) (v : ChainRuleVariable ι g) : MvPolynomialL1Norm (CoordinateDerivation j v) ≤ 1 := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [CoordinateDerivation, Fin.addCases_left]
    rcases v with x | k'
    · exact (mvPolynomialL1Norm_X _).le
    · simp [MvPolynomialL1Norm]
  · rw [CoordinateDerivation, Fin.addCases_right]
    rcases v with x | k'
    · simp [MvPolynomialL1Norm]
    · simp only [Sum.elim_inr]
      split_ifs
      · simpa using (mvPolynomialL1Norm_C (V := ChainRuleVariable ι g) 1).le
      · simp [MvPolynomialL1Norm]

theorem monomialWeightLe_one_coordinateDerivation (j : Fin (g + g)) (v : ChainRuleVariable ι g) : MonomialWeightLe 1 ((1 : ChainRuleVariable ι g → ℕ) v + 0) (CoordinateDerivation j v) :=
  monomialWeightLe_coordinateDerivation 1 0 (fun _ _ => by simp) j v

theorem derivativeCountWeight_coordinateDerivation_le (j : Fin (g + g)) (v : ChainRuleVariable ι g) : MonomialWeightLe DerivativeCountWeight (DerivativeCountWeight v + 1) (CoordinateDerivation j v) :=
  monomialWeightLe_coordinateDerivation DerivativeCountWeight 1 (fun x k => by simp [DerivativeCountWeight, map_add, Finsupp.degree_single]) j v

theorem iteratedDerivativeNumerator_weight_le (o : ι) (N₀ : MvPolynomial (ChainRuleVariable ι g) ℤ) (m b₁ b₂ : ℕ)
    (h0 : IsWeightedHomogeneous JetVariableDegree N₀ m) (h1 : MonomialWeightLe 1 b₁ N₀) (h2 : MonomialWeightLe DerivativeCountWeight b₂ N₀)
    (L : List (Fin (g + g))) :
    IsWeightedHomogeneous JetVariableDegree (IteratedDerivativeNumerator o N₀ m L) (m + L.length) ∧
      MonomialWeightLe 1 (b₁ + L.length) (IteratedDerivativeNumerator o N₀ m L) ∧
      MonomialWeightLe DerivativeCountWeight (b₂ + L.length) (IteratedDerivativeNumerator o N₀ m L) := by
  induction L with
  | nil => simpa [IteratedDerivativeNumerator] using ⟨h0, h1, h2⟩
  | cons j L ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    have hT : JetVariableDegree (BaseJetVariable o : ChainRuleVariable ι g) = 1 := rfl
    have hT2 : DerivativeCountWeight (BaseJetVariable o : ChainRuleVariable ι g) = 0 := by simp [DerivativeCountWeight, BaseJetVariable]
    refine ⟨?_, ?_, ?_⟩
    · have a1 := (isWeightedHomogeneous_X ℤ JetVariableDegree (BaseJetVariable o)).mul
        (isWeightedHomogeneous_mkDerivation (CoordinateDerivation j) (isWeightedHomogeneous_coordinateDerivation j) i0)
      have a2 := ((isWeightedHomogeneous_C JetVariableDegree (((m + L.length : ℕ) : ℤ))).mul i0).mul
        (isWeightedHomogeneous_coordinateDerivation j (BaseJetVariable o))
      rw [hT] at a1 a2
      rw [show 1 + (m + L.length) = m + (j :: L).length by simp; omega] at a1
      rw [show 0 + (m + L.length) + 1 = m + (j :: L).length by simp; omega] at a2
      exact a1.sub a2
    · have a1 := monomialWeightLe_mul (monomialWeightLe_X (w := 1) (BaseJetVariable o))
        (monomialWeightLe_mkDerivation (CoordinateDerivation j) (monomialWeightLe_one_coordinateDerivation j) i1)
      have a2 := monomialWeightLe_mul (monomialWeightLe_mul (monomialWeightLe_C (w := 1) (((m + L.length : ℕ) : ℤ))) i1)
        (monomialWeightLe_one_coordinateDerivation j (BaseJetVariable o))
      refine monomialWeightLe_sub (monomialWeightLe_mono ?_ a1) (monomialWeightLe_mono ?_ a2) <;> simp <;> omega
    · have a1 := monomialWeightLe_mul (monomialWeightLe_X (w := DerivativeCountWeight) (BaseJetVariable o))
        (monomialWeightLe_mkDerivation (CoordinateDerivation j) (derivativeCountWeight_coordinateDerivation_le j) i2)
      have a2 := monomialWeightLe_mul (monomialWeightLe_mul (monomialWeightLe_C (w := DerivativeCountWeight) (((m + L.length : ℕ) : ℤ))) i2)
        (derivativeCountWeight_coordinateDerivation_le j (BaseJetVariable o))
      rw [hT2] at a1 a2
      refine monomialWeightLe_sub (monomialWeightLe_mono ?_ a1) (monomialWeightLe_mono ?_ a2) <;> simp <;> omega

theorem l1Norm_iteratedDerivativeNumerator_le (o : ι) (N₀ : MvPolynomial (ChainRuleVariable ι g) ℤ) (m b₁ b₂ : ℕ)
    (h0 : IsWeightedHomogeneous JetVariableDegree N₀ m) (h1 : MonomialWeightLe 1 b₁ N₀) (h2 : MonomialWeightLe DerivativeCountWeight b₂ N₀) (B : ℤ) (hB : MvPolynomialL1Norm N₀ ≤ B) (K : ℕ) (L : List (Fin (g + g)))
    (hK : b₁ + m + 2 * L.length ≤ K) : MvPolynomialL1Norm (IteratedDerivativeNumerator o N₀ m L) ≤ B * (K : ℤ) ^ L.length := by
  induction L with
  | nil => simpa [IteratedDerivativeNumerator] using hB
  | cons j L ih =>
    have hK' : b₁ + m + 2 * L.length ≤ K := by simp at hK; omega
    have i0 := ih hK'
    have i1 := (iteratedDerivativeNumerator_weight_le o N₀ m b₁ b₂ h0 h1 h2 L).2.1
    simp only [IteratedDerivativeNumerator]
    set N := IteratedDerivativeNumerator o N₀ m L
    have n0 := mvPolynomialL1Norm_nonneg N
    have s1 : MvPolynomialL1Norm (X (BaseJetVariable o) * mkDerivation ℤ (CoordinateDerivation j) N) ≤
        ((b₁ + L.length : ℕ) : ℤ) * MvPolynomialL1Norm N := by
      refine (mvPolynomialL1Norm_mul_le _ _).trans ?_
      rw [mvPolynomialL1Norm_X, one_mul]
      exact mvPolynomialL1Norm_mkDerivation_le _ (l1Norm_coordinateDerivation_le_one j) i1
    have s2 : MvPolynomialL1Norm (C ((m + L.length : ℕ) : ℤ) * N * CoordinateDerivation j (BaseJetVariable o)) ≤
        ((m + L.length : ℕ) : ℤ) * MvPolynomialL1Norm N := by
      refine (mvPolynomialL1Norm_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (mvPolynomialL1Norm_mul_le _ _) (mvPolynomialL1Norm_nonneg _)).trans ?_
      rw [mvPolynomialL1Norm_C, abs_of_nonneg (Nat.cast_nonneg _)]
      have h4 := l1Norm_coordinateDerivation_le_one j (BaseJetVariable o)
      have h5 := mvPolynomialL1Norm_nonneg (CoordinateDerivation j (BaseJetVariable o))
      have h3 : 0 ≤ ((m + L.length : ℕ) : ℤ) * MvPolynomialL1Norm N := mul_nonneg (Nat.cast_nonneg _) n0
      nlinarith
    have hK2 : ((b₁ + L.length : ℕ) : ℤ) + ((m + L.length : ℕ) : ℤ) ≤ K := by
      simp at hK; push_cast; omega
    calc MvPolynomialL1Norm (X (BaseJetVariable o) * mkDerivation ℤ (CoordinateDerivation j) N -
          C ((m + L.length : ℕ) : ℤ) * N * CoordinateDerivation j (BaseJetVariable o))
        ≤ ((b₁ + L.length : ℕ) : ℤ) * MvPolynomialL1Norm N + ((m + L.length : ℕ) : ℤ) * MvPolynomialL1Norm N :=
          (mvPolynomialL1Norm_sub_le _ _).trans (add_le_add s1 s2)
      _ ≤ (K : ℤ) * MvPolynomialL1Norm N := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hK2 n0
      _ ≤ K * (B * (K : ℤ) ^ L.length) := mul_le_mul_of_nonneg_left i0 (Nat.cast_nonneg _)
      _ = B * (K : ℤ) ^ (j :: L).length := by rw [List.length_cons, pow_succ]; ring

theorem factorial_le_succ_pow_self (W : ℕ) : W.factorial ≤ (W + 1) ^ W := by
  induction W with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) _))

theorem mul_pow_mul_pow_le_succ_pow (W c B A K₀ D : ℕ) (hW : 1 ≤ W) (hc : c ≤ W.factorial) (hA : A ≤ W) (hD : D ≤ W) :
    c * (B ^ A * (K₀ * W) ^ D) ≤ (W + 1) ^ ((B + K₀ + 2) * W) := by
  have t2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hb : B + 1 ≤ (W + 1) ^ B := (t2 B).trans (Nat.pow_le_pow_left (by omega) B)
  have hk : K₀ * W ≤ (W + 1) ^ (K₀ + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul ((Nat.le_succ K₀).trans ((t2 K₀).trans (Nat.pow_le_pow_left (by omega) K₀)))
      (Nat.le_succ W)
  have e1 : c ≤ (W + 1) ^ W := hc.trans (factorial_le_succ_pow_self W)
  have e2 : B ^ A ≤ (W + 1) ^ (B * W) := by
    calc B ^ A ≤ (B + 1) ^ A := Nat.pow_le_pow_left (Nat.le_succ B) A
      _ ≤ (B + 1) ^ W := Nat.pow_le_pow_right (Nat.succ_pos B) hA
      _ ≤ ((W + 1) ^ B) ^ W := Nat.pow_le_pow_left hb W
      _ = (W + 1) ^ (B * W) := by rw [← pow_mul]
  have e3 : (K₀ * W) ^ D ≤ (W + 1) ^ ((K₀ + 1) * W) := by
    calc (K₀ * W) ^ D ≤ ((W + 1) ^ (K₀ + 1)) ^ D := Nat.pow_le_pow_left hk D
      _ ≤ ((W + 1) ^ (K₀ + 1)) ^ W := Nat.pow_le_pow_right (pow_pos (by omega) _) hD
      _ = (W + 1) ^ ((K₀ + 1) * W) := by rw [← pow_mul]
  calc c * (B ^ A * (K₀ * W) ^ D) ≤ (W + 1) ^ W * ((W + 1) ^ (B * W) * (W + 1) ^ ((K₀ + 1) * W)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 e3)
    _ = (W + 1) ^ ((B + K₀ + 2) * W) := by rw [← pow_add, ← pow_add]; ring_nf

end

end MumfordTateTateForms.LG
