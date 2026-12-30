import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairCauchyLocalFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem last_eq_apply_pred₂ {m : ℕ} (hm : 0 < m) (l : Fin m → ℤ) : lastEntry l = l ⟨m - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
  · rw [if_pos]; show m - 1 + 1 = m; omega
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    ext
    show b.val = m - 1
    omega
  · simp

def cs {m : ℕ} (μ : Fin m → ℕ) : Fin m → ℤ := fun i => (μ i : ℤ)

theorem pad_self {m : ℕ} (μ : Fin m → ℕ) : pad m μ = cs μ := by
  funext i
  simp [pad, cs, i.2]

theorem padInt_natCast (n : ℕ) {m : ℕ} (μ : Fin m → ℕ) : padWithZeros n (cs μ) = pad n μ := by
  funext i
  simp only [padWithZeros, pad, cs]

theorem cs_inj {m : ℕ} : Function.Injective (cs (m := m)) := fun μ ν h => by
  funext i
  have := congrFun h i
  simpa [cs] using this

theorem twoRho_padInt (m d : ℕ) (l : Fin m → ℤ) : twoRhoPairing (padWithZeros (m + d) l) = twoRhoPairing l + d * ∑ j, l j := by
  unfold twoRhoPairing
  rw [Fin.sum_univ_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  have : ∑ j : Fin d, (((m + d : ℕ) : ℤ) - 1 - 2 * ((Fin.natAdd m j : Fin (m + d)).val : ℤ)) * padWithZeros (m + d) l (Fin.natAdd m j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [padWithZeros]
  rw [this, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : padWithZeros (m + d) l (Fin.castAdd d i) = l i := by simp [padWithZeros, i.2]
  rw [this]
  simp only [Fin.val_castAdd]
  push_cast
  ring

theorem sqrt_pow (Q : ℝ) (hQ : 0 < Q) (m d : ℕ) :
    ((Q ^ ((((m + d : ℕ) : ℝ) - m) / 2) : ℝ) : ℂ) = (√Q : ℂ) ^ d := by
  rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 2
  push_cast
  ring

theorem term (r s t e X : ℂ) (hr : r ≠ 0) (R : ℤ) (d N : ℕ) :
    s / r ^ (R + d * (N : ℤ)) * (t / r ^ R) * e ^ (N : ℤ) * (r ^ 2) ^ R * (r ^ d * X) ^ (N : ℤ) = s * t * (e * X) ^ N := by
  have h1 : r ^ (R + d * (N : ℤ)) = r ^ R * (r ^ d) ^ N := by
    rw [zpow_add₀ hr, _root_.zpow_mul, zpow_natCast, zpow_natCast]
  have h2 : (r ^ 2) ^ R = r ^ R * r ^ R := by
    rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hr]; congr 1; push_cast; ring
  have hA : r ^ R ≠ 0 := zpow_ne_zero _ hr
  have hB : (r ^ d) ^ N ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hr)
  rw [h1, h2, zpow_natCast, zpow_natCast, mul_pow, mul_pow]
  field_simp

theorem main : SymmetricFunctions.St_cauchy → PairLocalPieriSeries := by
  intro hC m n a b s t Q e X L hm hmn hQ hs ht hs0 ht0 hsum
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hr : (√Q : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hQ).ne'
  have hQ2 : (Q : ℂ) = (√Q : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hQ.le]
  rw [← cs_inj.hasSum_iff] at hsum
  · have := hC (m + d) m a b s t (e * X) L hmn hs ht ?_
    · rw [this, hs0, ht0, mul_one]
    · convert hsum using 1
      funext μ
      have hl : 0 ≤ lastEntry (cs μ) := by rw [last_eq_apply_pred₂ hm]; simp [cs]
      have hN : ∑ j, cs μ j = ((∑ j, μ j : ℕ) : ℤ) := by simp [cs]
      simp only [Function.comp]
      rw [if_pos (Or.inl hl), twoRho_padInt, hN, sqrt_pow Q hQ, hQ2, padInt_natCast, pad_self]
      exact (term _ _ _ _ _ hr _ d _).symm
  · intro l hl
    obtain ⟨i, hi⟩ : ∃ i, l i < 0 := by
      by_contra hc
      push Not at hc
      exact hl ⟨fun i => (l i).toNat, funext fun i => Int.toNat_of_nonneg (hc i)⟩
    by_cases ha : Antitone l
    · have hlast : l ⟨m - 1, by omega⟩ < 0 := lt_of_le_of_lt (ha (show i ≤ ⟨m - 1, by omega⟩ from by
        show i.val ≤ m - 1
        have := i.2
        omega)) hi
      by_cases hd : m < m + d
      · have : s (padWithZeros (m + d) l) = 0 := by
          refine hs.zero _ fun hp => ?_
          have h1 := hp (show (⟨m - 1, by omega⟩ : Fin (m + d)) ≤ ⟨m, hd⟩ from by show m - 1 ≤ m; omega)
          have h2 : padWithZeros (m + d) l ⟨m, hd⟩ = 0 := by simp [padWithZeros]
          have h3 : padWithZeros (m + d) l ⟨m - 1, by omega⟩ = l ⟨m - 1, by omega⟩ := by
            simp only [padWithZeros]; rw [dif_pos (by omega)]
          rw [h2, h3] at h1
          omega
        simp [this]
      · rw [if_neg]
        · simp
        · rw [last_eq_apply_pred₂ hm]
          push Not
          exact ⟨hlast, by omega⟩
    · simp [ht.zero l ha]

end GeneralLinearForms.Proofs₂.PairCauchyLocalFactor
