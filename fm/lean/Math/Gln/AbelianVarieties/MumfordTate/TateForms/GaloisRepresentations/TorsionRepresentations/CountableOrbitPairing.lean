import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.ThetaPairingDefs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem isAlgebraic_of_countable_orbit {x : ℂ} (h : (Set.range fun σ : ℂ ≃+* ℂ => σ x).Countable) :
    IsAlgebraic ℚ x := by
  by_contra hx
  have hx' : Transcendental ℚ x := hx
  haveI := aut_poly_countable ℚ
  have sub : {y : ℂ | Transcendental ℚ y} ⊆ Set.range fun σ : ℂ ≃+* ℂ => σ x := by
    intro y hy
    obtain ⟨σ, hσ⟩ := aut_dom (Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] ℂ).toRingHom
      (Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] ℂ).toRingHom
      (transcendental_iff_injective.1 hx') (transcendental_iff_injective.1 hy)
    refine ⟨σ, ?_⟩
    simpa using hσ Polynomial.X
  apply not_countable_complex
  have cover : (Set.univ : Set ℂ) ⊆ {y : ℂ | IsAlgebraic ℚ y} ∪ {y : ℂ | Transcendental ℚ y} := by
    intro y _
    by_cases hy : IsAlgebraic ℚ y
    · exact Or.inl hy
    · exact Or.inr hy
  exact ((Algebraic.countable ℚ ℂ).union (h.mono sub)).mono cover

theorem expTwoPiI_int_div_eq_zpow (M : ℕ) (a : ℤ) : ee ((a : ℝ) / M) = ee (1 / M) ^ a := by
  simp only [ee]
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem isPrimitiveRoot_expTwoPiI_one_div₂ {M : ℕ} (hM : M ≠ 0) : IsPrimitiveRoot (ee (1 / M)) M := by
  have h := Complex.isPrimitiveRoot_exp M hM
  convert h using 1
  simp only [ee]
  congr 1
  push_cast
  ring

theorem exists_chi (σ : ℂ ≃+* ℂ) {M : ℕ} (hM : M ≠ 0) : ∃ χ : ℤ, σ (ee (1 / M)) = ee (χ / M) := by
  haveI : NeZero M := ⟨hM⟩
  have hζ := isPrimitiveRoot_expTwoPiI_one_div₂ hM
  have h1 : (σ (ee (1 / M))) ^ M = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨i, ?_⟩
  rw [← hi, expTwoPiI_int_div_eq_zpow]
  simp

theorem symplecticForm_real_apply_eq_intCast (i j : Fin (g + g)) : StandardAlternatingMatrix₂ ℝ g i j = ((StandardAlternatingMatrix₂ ℤ g i j : ℤ) : ℝ) := by
  simp only [StandardAlternatingMatrix₂, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm i = a
  generalize finSumFinEquiv.symm j = b
  rcases a with a | a <;> rcases b with b | b <;> by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

theorem symplecticPairing_torsion_eq_div_sq (N : ℕ) (m m' : Fin (g + g) → ℤ) :
    RealAlternatingForm (rr N m) (rr N m') = ((m ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m' : ℤ) : ℝ) / ((N : ℝ) ^ 2) := by
  simp only [RealAlternatingForm, rr, dotProduct, mulVec, symplecticForm_real_apply_eq_intCast]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem expTwoPiI_half_symplecticPairing (N : ℕ) (m m' : Fin (g + g) → ℤ) :
    ee (RealAlternatingForm (rr N m) (rr N m') / 2) = ee (1 / ((2 * N ^ 2 : ℕ) : ℝ)) ^ (m ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m') := by
  rw [← expTwoPiI_int_div_eq_zpow, symplecticPairing_torsion_eq_div_sq]
  congr 1
  push_cast
  ring

theorem single_dotProduct_mulVec_single (A : Mat ℤ (g + g)) (i j : Fin (g + g)) :
    (Pi.single i 1 : Fin (g + g) → ℤ) ⬝ᵥ A *ᵥ (Pi.single j 1 : Fin (g + g) → ℤ) = A i j := by
  simp [dotProduct, mulVec, Pi.single_apply]

theorem mulVec_single_dotProduct_eq_conj_apply (A U : Mat ℤ (g + g)) (i j : Fin (g + g)) :
    (U *ᵥ (Pi.single i 1 : Fin (g + g) → ℤ)) ⬝ᵥ A *ᵥ (U *ᵥ (Pi.single j 1 : Fin (g + g) → ℤ)) =
      (Uᵀ * A * U) i j := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, single_dotProduct_mulVec_single]

theorem conj_of_pairing {σ : ℂ ≃+* ℂ} {N : ℕ} (hN : N ≠ 0) {F F' : (Fin (g + g) → ℝ) → ℂ}
    {U : Mat ℤ (g + g)} (h : ∀ m, σ (F (rr N m)) = F' (rr N (U *ᵥ m)))
    (k : ∀ m m', σ (ee (RealAlternatingForm (rr N m) (rr N m') / 2)) = ee (RealAlternatingForm (rr N (U *ᵥ m)) (rr N (U *ᵥ m')) / 2)) :
    ∃ χ, Conj σ N F F' U χ := by
  have hK : (2 * N ^ 2 : ℕ) ≠ 0 := by positivity
  obtain ⟨χ, hχ⟩ := exists_chi σ hK
  have hζ := isPrimitiveRoot_expTwoPiI_one_div₂ hK
  have hne : ee (1 / ((2 * N ^ 2 : ℕ) : ℝ)) ≠ 0 := hζ.ne_zero hK
  have hχ' : σ (ee (1 / ((2 * N ^ 2 : ℕ) : ℝ))) = ee (1 / ((2 * N ^ 2 : ℕ) : ℝ)) ^ χ := by
    rw [hχ, expTwoPiI_int_div_eq_zpow]
  refine ⟨χ, h, ?_, ?_⟩
  · have h2 := hχ
    push_cast at h2
    exact h2
  · intro i j
    have kij := k (Pi.single i 1) (Pi.single j 1)
    rw [expTwoPiI_half_symplecticPairing, expTwoPiI_half_symplecticPairing, map_zpow₀, hχ', ← _root_.zpow_mul, mulVec_single_dotProduct_eq_conj_apply, single_dotProduct_mulVec_single] at kij
    have h1 : ee (1 / ((2 * N ^ 2 : ℕ) : ℝ)) ^ ((Uᵀ * StandardAlternatingMatrix₂ ℤ g * U) i j - χ * StandardAlternatingMatrix₂ ℤ g i j) = 1 := by
      rw [zpow_sub₀ hne, ← kij, div_self (zpow_ne_zero _ hne)]
    have h3 := (hζ.zpow_eq_one_iff_dvd _).1 h1
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact_mod_cast h3

theorem exists_forall_level {C : Type} {S : Set C} (hS : S.Finite) {P : ℕ → C → Prop}
    (mono : ∀ M N c, N ≠ 0 → M ∣ N → P N c → P M c) (h : ∀ N, N ≠ 0 → ∃ c ∈ S, P N c) :
    ∃ c ∈ S, ∀ N, N ≠ 0 → P N c := by
  classical
  by_contra hne
  push_neg at hne
  choose f hf0 hfP using hne
  have hL : (∏ c ∈ hS.toFinset.attach, f c.1 (hS.mem_toFinset.1 c.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ => hf0 _ _
  obtain ⟨c, hc, hPc⟩ := h _ hL
  have hdvd : f c hc ∣ ∏ c ∈ hS.toFinset.attach, f c.1 (hS.mem_toFinset.1 c.2) :=
    Finset.dvd_prod_of_mem (fun c : hS.toFinset => f c.1 (hS.mem_toFinset.1 c.2))
      (Finset.mem_attach hS.toFinset ⟨c, hS.mem_toFinset.2 hc⟩)
  exact hfP c hc (mono _ _ _ hL hdvd hPc)

end MumfordTateTateForms
