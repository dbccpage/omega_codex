import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.CharacterOrthogonality

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

theorem two_dvd_dotProduct_mulVec_of_even_entries {D : Mat ℤ (g + g)} (hD : ∀ i j, (2 : ℤ) ∣ D i j) (a c : Fin (g + g) → ℤ) :
    (2 : ℤ) ∣ a ⬝ᵥ (D *ᵥ c) := by
  simp only [dotProduct, mulVec]
  apply Finset.dvd_sum; intro i _
  apply Dvd.dvd.mul_left
  apply Finset.dvd_sum; intro j _
  exact Dvd.dvd.mul_right (hD i j) _

theorem integerVectorSign_add_mul_mulVec_add {U : Mat ℤ (g + g)} {χ : ℤ} (hχ : Odd χ)
    (hD : ∀ i j, (2 : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j) (a c : Fin (g + g) → ℤ) :
    integerVectorSign (a + c) * integerVectorSign (U *ᵥ (a + c)) =
      integerVectorSign a * integerVectorSign (U *ᵥ a) * (integerVectorSign c * integerVectorSign (U *ᵥ c)) := by
  rw [mulVec_add, integerVectorSign_add, integerVectorSign_add]
  have e1 : fs a ⬝ᵥ sn c + fs c ⬝ᵥ sn a = a ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ c) + 2 * (fs c ⬝ᵥ sn a) := by
    rw [dotProduct_standardSymplectic_mulVec, dotProduct_comm (sn a)]; ring
  have e2 : fs (U *ᵥ a) ⬝ᵥ sn (U *ᵥ c) + fs (U *ᵥ c) ⬝ᵥ sn (U *ᵥ a) =
      (U *ᵥ a) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ (U *ᵥ c)) + 2 * (fs (U *ᵥ c) ⬝ᵥ sn (U *ᵥ a)) := by
    rw [dotProduct_standardSymplectic_mulVec, dotProduct_comm (sn (U *ᵥ a))]; ring
  have e3 : (U *ᵥ a) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ (U *ᵥ c)) = a ⬝ᵥ ((Uᵀ * StandardAlternatingMatrix₂ ℤ g * U) *ᵥ c) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a Uᵀ,
      Matrix.vecMul_transpose]
  have e4 : a ⬝ᵥ ((Uᵀ * StandardAlternatingMatrix₂ ℤ g * U) *ᵥ c) =
      χ * (a ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ c)) + a ⬝ᵥ ((Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) *ᵥ c) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  obtain ⟨d, hd⟩ := two_dvd_dotProduct_mulVec_of_even_entries hD a c
  obtain ⟨r, hr⟩ := hχ
  have hev : (-1 : ℂ) ^ (fs a ⬝ᵥ sn c + fs c ⬝ᵥ sn a) *
      (-1 : ℂ) ^ (fs (U *ᵥ a) ⬝ᵥ sn (U *ᵥ c) + fs (U *ᵥ c) ⬝ᵥ sn (U *ᵥ a)) = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_one_zpow_eq_of_even_sub (k' := 0), zpow_zero]
    refine ⟨a ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ c) + fs c ⬝ᵥ sn a + r * (a ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ c)) + d +
      fs (U *ᵥ c) ⬝ᵥ sn (U *ᵥ a), ?_⟩
    linear_combination e1 + e2 + e3 + e4 + hd + (a ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ c)) * hr
  rw [show ∀ x y z w p q : ℂ, x * y * p * (z * w * q) = x * z * (y * w) * (p * q) from
    fun _ _ _ _ _ _ => by ring, hev, mul_one]

theorem exists_mulVec_eq_add_smul_of_isCoprime_det {U : Mat ℤ (g + g)} {m K : ℕ} (hU : IsCoprime U.det (2 * ((m * K : ℕ) : ℤ)))
    (j : Fin (g + g) → ℤ) : ∃ j' t : Fin (g + g) → ℤ, U *ᵥ j' = j + m • t := by
  obtain ⟨a, b, hab⟩ := hU
  refine ⟨a • (U.adjugate *ᵥ j), -(b * 2 * K) • j, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  push_cast at hab
  linear_combination (j i) * hab

theorem odd_of_isCoprime_two_mul {χ : ℤ} {K : ℕ} (h : IsCoprime χ (2 * (K : ℤ))) : Odd χ := by
  by_contra hne
  rw [Int.not_odd_iff_even] at hne
  obtain ⟨c, hc⟩ := hne
  obtain ⟨a, b, hab⟩ := h
  rw [hc] at hab
  have h2 : (2 : ℤ) ∣ 1 := ⟨a * c + b * K, by linarith⟩
  norm_num at h2

theorem conj_sum_smul {ι : Type} (s : Finset ι) {σ : ℂ ≃+* ℂ} {N : ℕ} {U : Mat ℤ (g + g)}
    {χ : ℤ} {F0 F0' : (Fin (g + g) → ℝ) → ℂ} (h0 : Conj σ N F0 F0' U χ) (c : ι → ℂ)
    (hc : ∀ i, σ (c i) = c i) (F F' : ι → (Fin (g + g) → ℝ) → ℂ)
    (h : ∀ i, Conj σ N (F i) (F' i) U χ) :
    Conj σ N (∑ i ∈ s, c i • F i) (∑ i ∈ s, c i • F' i) U χ := by
  simp only [Conj] at h0 h ⊢
  refine ⟨fun k => ?_, h0.2.1, h0.2.2⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hc, (h _).1 k]

theorem ringEquiv_apply_integerVectorSign (σ : ℂ ≃+* ℂ) (l : Fin (g + g) → ℤ) : σ (integerVectorSign l) = integerVectorSign l := by
  unfold integerVectorSign; simp [map_zpow₀]

theorem ratVector_mul_smul {m N : ℕ} (hm : m ≠ 0) (hN : N ≠ 0) (v : Fin (g + g) → ℤ) :
    rr (m * N) ((N : ℤ) • v) = rr m v := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  funext i; simp only [rr, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp

theorem ratVector_smul_self {K : ℕ} (hK : K ≠ 0) (v : Fin (g + g) → ℤ) :
    rr K ((K : ℤ) • v) = zr v := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  funext i; simp only [rr, zr, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp

end MumfordTateTateForms
