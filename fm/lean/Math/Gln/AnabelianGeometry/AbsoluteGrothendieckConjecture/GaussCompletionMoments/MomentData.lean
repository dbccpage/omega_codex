import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.ClosedSubfields

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

def constantsToExtension (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] : K →+* HH :=
  (algebraMap (GaussCompletion K d) HH).comp (gaussCompletionConst K d)

def ratFuncToExtension (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] : MvRationalFunctionField K d →+* HH :=
  (algebraMap (GaussCompletion K d) HH).comp (toGaussCompletion K d)

def isMomentData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1)) : Prop :=
  (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) ∧
  Function.Injective u ∧ (∀ y, u y a = 1) ∧ (∀ y j, u y j ≠ 0) ∧ (∀ y, M y ≠ 0) ∧
  (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm Y,
    ∀ y, (∀ j, σ (u y j) = u (π y) j) ∧ σ (M y) = M (π y)) ∧
  (∀ y i k, D' i (M y * u y k) = D' k (M y * u y i)) ∧
  (∀ y i j k, D' i (u y j) * u y k = D' k (u y j) * u y i) ∧
  (∀ c j, x c j ≠ 0) ∧
  (∀ j k, ∑ y, M y * u y j * u y k = algebraMap _ HH
    (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l))

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]

theorem extended_derivation_const_eq_zero (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (hD' : ∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f))
    (j : Fin (d + 1)) (c : K) : D' j (constantsToExtension K d HH c) = 0 := by
  show D' j (algebraMap _ HH (gaussCompletionConst K d c)) = 0
  rw [hD', gaussCompletionPderiv_κ, map_zero]

theorem closed_form_eval_mul_of_mvPolynomial (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (hD' : ∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f))
    (v : Fin (d + 1) → HH) (m : HH) (hM : ∀ i k, D' i (m * v k) = D' k (m * v i))
    (hdu : ∀ i j k, D' i (v j) * v k = D' k (v j) * v i)
    (μ : MvPolynomial (Fin (d + 1)) K) (i k : Fin (d + 1)) :
    D' i (MvPolynomial.eval₂ (constantsToExtension K d HH) v μ * m * v k) =
      D' k (MvPolynomial.eval₂ (constantsToExtension K d HH) v μ * m * v i) := by
  revert i k
  induction μ using MvPolynomial.induction_on with
  | C a =>
    intro i k
    simp only [MvPolynomial.eval₂_C]
    have h0 : ∀ j, D' j (constantsToExtension K d HH a) = 0 := fun j => extended_derivation_const_eq_zero D' hD' j a
    have hc : ∀ j z, D' j (constantsToExtension K d HH a * z) = constantsToExtension K d HH a * D' j z := by
      intro j z
      rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    rw [mul_assoc, mul_assoc, hc, hc, hM i k]
  | add p q hp hq =>
    intro i k
    simp only [MvPolynomial.eval₂_add, add_mul, map_add, hp i k, hq i k]
  | mul_X p n hp =>
    intro i k
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    set E := MvPolynomial.eval₂ (constantsToExtension K d HH) v p
    have e1 : ∀ l, E * v n * m * v l = v n * (E * m * v l) := fun l => by ring
    rw [e1 k, e1 i, Derivation.leibniz (D' i) (v n), Derivation.leibniz (D' k) (v n),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (v n) * hp i k + (E * m) * hdu i n k

theorem galois_inv [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (hperm : ∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm Y,
      ∀ y, (∀ j, σ (u y j) = u (π y) j) ∧ σ (M y) = M (π y))
    (μ : MvPolynomial (Fin (d + 1)) (GaussCompletion K d)) :
    ∃ t : GaussCompletion K d,
      ∑ y, M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ = algebraMap _ HH t := by
  classical
  have hfix : ∀ σ : HH ≃ₐ[GaussCompletion K d] HH,
      σ (∑ y, M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ) =
        ∑ y, M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ := by
    intro σ
    obtain ⟨π, hπ⟩ := hperm σ
    have hc : (σ : HH →+* HH).comp (algebraMap (GaussCompletion K d) HH) = algebraMap _ HH := by
      ext c; simp
    have he : ∀ y, σ (MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ) =
        MvPolynomial.eval₂ (algebraMap _ HH) (u (π y)) μ := by
      intro y
      have := MvPolynomial.eval₂_comp_left (σ : HH →+* HH) (algebraMap (GaussCompletion K d) HH) (u y) μ
      rw [hc] at this
      have e2 : (σ : HH →+* HH) ∘ u y = u (π y) := funext fun k => (hπ y).1 k
      rw [e2] at this
      exact this
    rw [map_sum]
    simp only [map_mul, he, (hπ _).2]
    exact Equiv.sum_comp π (fun y => M y * MvPolynomial.eval₂ (algebraMap _ HH) (u y) μ)
  obtain ⟨t, ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  exact ⟨t, ht.symm⟩

theorem momentData_normalise_coordinate (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type} [Fintype Y]
    (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K)
    (h : isMomentData K d HH D' u M x 0) (a : Fin (d + 1)) :
    isMomentData K d HH D' (fun y k => u y k / u y a) (fun y => M y * u y a ^ 2) x a := by
  obtain ⟨hD', hinj, hu0, hne, hM0, hperm, hM, hdu, hx, hAb⟩ := h
  have hua : ∀ y, u y a ≠ 0 := fun y => hne y a
  refine ⟨hD', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hx, ?_⟩
  · intro y y' hyy
    have h0 := congrFun hyy 0
    simp only [hu0, one_div] at h0
    have ha : u y a = u y' a := inv_inj.mp h0
    apply hinj
    funext k
    have hk := congrFun hyy k
    simp only at hk
    rw [ha] at hk
    exact (div_left_inj' (hua y')).mp hk
  · intro y
    exact div_self (hua y)
  · intro y j
    exact div_ne_zero (hne y j) (hua y)
  · intro y
    exact mul_ne_zero (hM0 y) (pow_ne_zero 2 (hua y))
  · intro σ
    obtain ⟨π, hπ⟩ := hperm σ
    refine ⟨π, fun y => ⟨fun j => ?_, ?_⟩⟩
    · show σ (u y j / u y a) = u (π y) j / u (π y) a
      rw [map_div₀, (hπ y).1, (hπ y).1]
    · show σ (M y * u y a ^ 2) = M (π y) * u (π y) a ^ 2
      rw [map_mul, map_pow, (hπ y).2, (hπ y).1]
  · intro y i k
    show D' i (M y * u y a ^ 2 * (u y k / u y a)) = D' k (M y * u y a ^ 2 * (u y i / u y a))
    have e : ∀ l, M y * u y a ^ 2 * (u y l / u y a) =
        MvPolynomial.eval₂ (constantsToExtension K d HH) (u y)
          (MvPolynomial.X a : MvPolynomial (Fin (d + 1)) K) * M y * u y l := by
      intro l
      rw [MvPolynomial.eval₂_X]
      field_simp
    rw [e k, e i]
    exact closed_form_eval_mul_of_mvPolynomial D' hD' (u y) (M y) (hM y) (hdu y) _ i k
  · intro y i j k
    show D' i (u y j / u y a) * (u y k / u y a) = D' k (u y j / u y a) * (u y i / u y a)
    set q := u y j / u y a with hq
    have hqa : q * u y a = u y j := div_mul_cancel₀ _ (hua y)
    have hd : ∀ l, D' l q * u y a = D' l (u y j) - q * D' l (u y a) := by
      intro l
      have := congrArg (D' l) hqa
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    have key : D' i q * u y k = D' k q * u y i := by
      apply mul_right_cancel₀ (hua y)
      linear_combination (u y k) * hd i - (u y i) * hd k + hdu y i j k - q * hdu y i a k
    calc D' i q * (u y k / u y a) = (D' i q * u y k) / u y a := by ring
      _ = (D' k q * u y i) / u y a := by rw [key]
      _ = D' k q * (u y i / u y a) := by ring
  · intro j k
    rw [← hAb j k]
    refine Finset.sum_congr rfl fun y _ => ?_
    show M y * u y a ^ 2 * (u y j / u y a) * (u y k / u y a) = M y * u y j * u y k
    have := hua y
    field_simp

end
