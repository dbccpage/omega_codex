import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace LatticeCharacterShift

theorem pow_le_of {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} {k : ℕ} (hk : k ≠ 0)
    (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hc
  exact absurd h (not_le.2 (pow_lt_pow_left₀ (lt_of_not_ge hc) zero_le' hk))

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem thetaMultiplier_ne_zero₄ (T : ThetaVarietyData K Ω) (y : T.M) : T.cx y ≠ 0 := by
  unfold ThetaVarietyData.cx; split_ifs <;> simp

theorem χx_ne (T : ThetaVarietyData K Ω) (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx ThetaVarietyData.χv; split_ifs <;> simp

theorem q_ne {p : ℕ} {T : ThetaVarietyData K Ω} {X : T.M} {q : Ω} (h : IsNormalisingRoot p T X q) : q ≠ 0 := by
  obtain ⟨n, hn, -, hq⟩ := h
  rintro rfl
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  rw [zero_pow (pow_ne_zero 2 hn0)] at hq
  exact thetaMultiplier_ne_zero₄ T _ hq.symm

theorem val_q_eq {p : ℕ} {T : ThetaVarietyData K Ω}
    (hcx : ∀ (a : ℕ) (y : T.M), y ∈ T.Λ → T.cx (a • y) = T.cx y ^ (a ^ 2))
    (w : ValuationSubring Ω) {X : T.M} {q q' : Ω} (h1 : IsNormalisingRoot p T X q) (h2 : IsNormalisingRoot p T X q') :
    w.valuation q = w.valuation q' := by
  obtain ⟨n, hn, hnX, hq⟩ := h1
  obtain ⟨n', hn', hnX', hq'⟩ := h2
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have hn0' : n' ≠ 0 := by rintro rfl; exact hn' (dvd_zero p)
  have a1 : q ^ (n ^ 2 * n' ^ 2) = T.cx (n' • n • X) := by rw [hcx n' _ hnX, ← hq, ← pow_mul]
  have a2 : q' ^ (n' ^ 2 * n ^ 2) = T.cx (n • n' • X) := by rw [hcx n _ hnX', ← hq', ← pow_mul]
  have a3 : n' • n • X = n • n' • X := by rw [← mul_smul, ← mul_smul, mul_comm]
  rw [mul_comm (n' ^ 2)] at a2
  rw [a3] at a1
  have e := a1.trans a2.symm
  have hk : n ^ 2 * n' ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn0) (pow_ne_zero 2 hn0')
  have ev : w.valuation q ^ (n ^ 2 * n' ^ 2) = w.valuation q' ^ (n ^ 2 * n' ^ 2) := by
    rw [← map_pow, ← map_pow, e]
  exact le_antisymm (pow_le_of hk ev.le) (pow_le_of hk ev.ge)

theorem exists_isNormalisingRoot {p : ℕ} [IsAlgClosed Ω] {T : ThetaVarietyData K Ω} {X : T.M} {m : ℕ} (hm : ¬ p ∣ m)
    (hX : m • X ∈ T.Λ) : ∃ q, IsNormalisingRoot p T X q := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (T.cx (m • X)) (Nat.pos_of_ne_zero (pow_ne_zero 2 hm0))
  exact ⟨z, m, hm, hX, hz⟩

theorem shift {p : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω}
    (o1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X)
    (hQ : ∀ (a : ℕ) (X b : T.M) (q q' : Ω), IsNormalisingRoot p T X q → IsNormalisingRoot p T b q' → a • b ∈ T.Λ →
      IsNormalisingRoot p T (a • X + b) (q ^ (a ^ 2) * q' * T.χx (a • b) X))
    {X y : T.M} (hy : y ∈ T.Λ) {q : Ω} (hq : IsNormalisingRoot p T X q) :
    IsNormalisingRoot p T (X + y) (q * T.cx y * T.χx y X) ∧
      T.ϑ (X + y) / (q * T.cx y * T.χx y X) = T.ϑ X / q := by
  have hy1 : IsNormalisingRoot p T y (T.cx y) := ⟨1, hp.not_dvd_one, by simpa using hy, by simp⟩
  have h := hQ 1 X y q (T.cx y) hq hy1 (by simpa using hy)
  simp only [one_smul, one_pow, pow_one] at h
  refine ⟨h, ?_⟩
  have e : T.ϑ (X + y) = T.c ⟨y, hy⟩ * T.χv ⟨y, hy⟩ X * T.ϑ X := o1 X ⟨y, hy⟩
  have hc : T.cx y = (T.c ⟨y, hy⟩ : Ω) := by simp [ThetaVarietyData.cx, hy]
  have hχ : T.χx y X = T.χv ⟨y, hy⟩ X := by simp [ThetaVarietyData.χx, hy]
  rw [e, hc, hχ]
  have hq0 := q_ne hq
  have h1 : (T.c ⟨y, hy⟩ : Ω) ≠ 0 := Units.ne_zero _
  have h2 : T.χv ⟨y, hy⟩ X ≠ 0 := by simp [ThetaVarietyData.χv]
  field_simp

end LatticeCharacterShift

end PadicSections.G.ZarhinThetaJacobians
