import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.QuasiPeriodicity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.LatticePointOperator

noncomputable section

open Classical

namespace PadicSections.G.WeilPairingGaloisEquivariance

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

def secondDifferenceUnits {M : Type} [AddCommGroup M] (Q : M → Ωˣ) (a b : M) : Ω :=
  (Q (a + b) : Ω) * Q 0 / (Q a * Q b)

theorem bet_add_left {M : Type} [AddCommGroup M] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (a a' b : M) :
    secondDifferenceUnits Q (a + a') b = secondDifferenceUnits Q a b * secondDifferenceUnits Q a' b := by
  have E := congrArg (fun u : Ωˣ => (u : Ω)) (hQ 0 a a' b)
  simp only [zero_add, Units.val_mul] at E
  simp only [secondDifferenceUnits]
  have h1 := Units.ne_zero (Q a)
  have h2 := Units.ne_zero (Q a')
  have h3 := Units.ne_zero (Q b)
  have h4 := Units.ne_zero (Q (a + a'))
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h4 h3)
    (mul_ne_zero (mul_ne_zero h1 h3) (mul_ne_zero h2 h3))]
  linear_combination ((Q 0 : Ω) * Q b) * E

theorem bet_nsmul_left {M : Type} [AddCommGroup M] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (n : ℕ) (a b : M) :
    secondDifferenceUnits Q (n • a) b = secondDifferenceUnits Q a b ^ n := by
  induction n with
  | zero =>
    simp only [zero_smul, zero_add, pow_zero, secondDifferenceUnits]
    have h1 := Units.ne_zero (Q 0)
    have h3 := Units.ne_zero (Q b)
    field_simp
  | succ n ih => rw [succ_nsmul, bet_add_left hQ, ih, pow_succ]

theorem bet_symm {M : Type} [AddCommGroup M] (Q : M → Ωˣ) (a b : M) :
    secondDifferenceUnits Q a b = secondDifferenceUnits Q b a := by
  simp only [secondDifferenceUnits, add_comm a b, mul_comm (Q a : Ω)]

theorem gal_pt {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) (Q : T.M → Ωˣ)
    (hQ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) (hΛ : ∀ y ∈ T.Λ, σ • y ∈ T.Λ)
    {y : T.M} (hy : y ∈ T.Λ) {Z : T.M} (hZ : T.ϑ Z ≠ 0) :
    σ (T.χx y Z) * σ (T.cx y) * Q (Z + y) = T.cx (σ • y) * T.χx (σ • y) (σ • Z) * Q Z := by
  have h1 := hQ (Z + y)
  rw [smul_add, theta_add hT (hΛ y hy), hQ Z, theta_add hT hy, map_mul, map_mul] at h1
  have h2 : σ (T.ϑ Z) ≠ 0 := (map_ne_zero σ).mpr hZ
  apply mul_right_cancel₀ h2
  linear_combination (-1 : Ω) * h1

theorem gal_all {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hp : p.Prime) (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) (Q : T.M → Ωˣ) (hQd : IsQuadraticUnitsFunction Q)
    (hQ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) (hΛ : ∀ y ∈ T.Λ, σ • y ∈ T.Λ)
    {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    σ (T.χx y X) * Q (X + y) * Q 0 = T.χx (σ • y) (σ • X) * Q X * Q y := by
  obtain ⟨A, -, hA⟩ := hT.o11 {0, X} {1} (by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact_mod_cast hp.not_dvd_one)
  have hA0 := hA 0 (by simp) 1 (by simp)
  have hXA := hA X (by simp) 1 (by simp)
  simp only [one_smul, zero_add] at hA0 hXA
  have P1 := gal_pt hT σ Q hQ hΛ hy hXA
  have P2 := gal_pt hT σ Q hQ hΛ hy hA0
  rw [chi_add_right T hy, smul_add, chi_add_right T (hΛ y hy), map_mul] at P1
  have E := congrArg (fun u : Ωˣ => (u : Ω)) (hQd 0 X A y)
  simp only [zero_add, Units.val_mul] at E
  have ha : σ (T.χx y A) ≠ 0 := (map_ne_zero σ).mpr (chi_ne_zero T y A)
  have hc : σ (T.cx y) ≠ 0 := (map_ne_zero σ).mpr (PadicSections.G.ThetaTranslationOperators.c_ne_zero T y)
  have hN : σ (T.χx y A) * σ (T.cx y) * (Q (X + A + y) : Ω) * (Q A : Ω) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) (Units.ne_zero _)) (Units.ne_zero _)
  apply mul_left_cancel₀ hN
  linear_combination ((Q A : Ω) * Q (X + y) * Q 0) * P1
    - (T.χx (σ • y) (σ • X) * Q (X + A) * Q (X + y) * Q 0) * P2
    - (T.χx (σ • y) (σ • X) * σ (T.χx y A) * σ (T.cx y)) * E

theorem weilPairing_galois_equivariant {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hp : p.Prime) (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) {n : ℕ} {A B : T.M}
    (hA : n • A ∈ T.Λ) (hB : n • B ∈ T.Λ) :
    σ (T.ee n A B) = T.ee n (σ • A) (σ • B) := by
  obtain ⟨hΛ, -, Q, hQd, hQ⟩ := hT.o4 σ
  have G1 := gal_all hp hT σ Q hQd hQ hΛ hA B
  have G2 := gal_all hp hT σ Q hQd hQ hΛ hB A
  have Hb : secondDifferenceUnits Q (n • A) B = secondDifferenceUnits Q (n • B) A := by
    rw [bet_nsmul_left hQd, bet_nsmul_left hQd, bet_symm]
  simp only [secondDifferenceUnits] at Hb
  rw [add_comm (n • A) B, add_comm (n • B) A] at Hb
  have q1 := Units.ne_zero (Q A)
  have q2 := Units.ne_zero (Q B)
  have q3 := Units.ne_zero (Q (n • A))
  have q4 := Units.ne_zero (Q (n • B))
  rw [div_eq_div_iff (mul_ne_zero q3 q2) (mul_ne_zero q4 q1)] at Hb
  simp only [ThetaVarietyData.ee]
  rw [map_div₀, smul_comm n σ A, smul_comm n σ B]
  have s2 : σ (T.χx (n • B) A) ≠ 0 := (map_ne_zero σ).mpr (chi_ne_zero T _ _)
  rw [div_eq_div_iff s2 (chi_ne_zero T _ _)]
  have hN : (Q (B + n • A) : Ω) * Q 0 * (Q (A + n • B) * Q 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
      (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  apply mul_left_cancel₀ hN
  linear_combination (T.χx (σ • n • B) (σ • A) * Q (A + n • B) * Q 0) * G1
    - (T.χx (σ • n • A) (σ • B) * Q (B + n • A) * Q 0) * G2
    - (T.χx (σ • n • A) (σ • B) * T.χx (σ • n • B) (σ • A)) * Hb

end PadicSections.G.WeilPairingGaloisEquivariance
