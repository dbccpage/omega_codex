import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace ThetaTorsionNonvanishing

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem χv_add (T : ThetaVarietyData K Ω) (y : T.Λ) (A B : T.M) : T.χv y (A + B) = T.χv y A * T.χv y B := by
  simp [ThetaVarietyData.χv, map_add, toMul_add]

theorem χv_zero (T : ThetaVarietyData K Ω) (y : T.Λ) : T.χv y 0 = 1 := by
  simp [ThetaVarietyData.χv]

theorem χv_nsmul (T : ThetaVarietyData K Ω) (y : T.Λ) (n : ℕ) (A : T.M) : T.χv y (n • A) = T.χv y A ^ n := by
  simp [ThetaVarietyData.χv, map_nsmul, toMul_nsmul]

theorem χv_ne (T : ThetaVarietyData K Ω) (y : T.Λ) (A : T.M) : T.χv y A ≠ 0 := by
  simp [ThetaVarietyData.χv]

theorem eps_ne (ε : ℤˣ) : ((ε : ℤ) : Ω) ≠ 0 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

theorem csq {p : ℕ} (hp : p.Prime) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (y : T.Λ) :
    (T.c y : Ω) ^ 2 = T.χv y y := by
  have hN : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
    intro n hn
    simp only [Finset.mem_singleton] at hn
    subst hn
    intro hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 (by simpa using hd))
  obtain ⟨X0, -, hX0⟩ := hT.o11 {0} {1} hN
  have h0 : T.ϑ X0 ≠ 0 := by
    have := hX0 0 (by simp) 1 (by simp)
    rwa [zero_add, one_zsmul] at this
  obtain ⟨ε, hε⟩ := hT.o3
  have e1 : T.ϑ ((-X0 - y) + y) = T.c y * T.χv y (-X0 - y) * T.ϑ (-X0 - y) := hT.o1 _ y
  have e1' : (-X0 - (y : T.M)) + y = -X0 := by abel
  rw [e1'] at e1
  have e2 : T.ϑ (-X0 - y) = ((ε : ℤ) : Ω) * T.ϑ (X0 + y) := by
    rw [show -X0 - (y : T.M) = -(X0 + y) by abel, hε]
  have e3 : T.ϑ (X0 + y) = T.c y * T.χv y X0 * T.ϑ X0 := hT.o1 _ y
  have e4 := hε X0
  have hχ : T.χv y (-X0 - y) * T.χv y X0 = T.χv y (-(y : T.M)) := by
    rw [← χv_add]; congr 1; abel
  have hχ2 : T.χv y (-(y : T.M)) * T.χv y y = 1 := by
    rw [← χv_add, neg_add_cancel, χv_zero]
  have hε0 := eps_ne (Ω := Ω) ε
  have key : (T.c y : Ω) ^ 2 * T.χv y (-(y : T.M)) = 1 := by
    rw [e4, e2, e3] at e1
    have : ((ε : ℤ) : Ω) * T.ϑ X0 * ((T.c y : Ω) ^ 2 * (T.χv y (-X0 - y) * T.χv y X0)) =
        ((ε : ℤ) : Ω) * T.ϑ X0 * 1 := by
      rw [mul_one]; nth_rewrite 2 [e1]; ring
    rw [hχ] at this
    exact mul_left_cancel₀ (mul_ne_zero hε0 h0) this
  calc (T.c y : Ω) ^ 2 = (T.c y : Ω) ^ 2 * (T.χv y (-(y : T.M)) * T.χv y y) := by rw [hχ2, mul_one]
    _ = T.χv y y := by rw [← mul_assoc, key, one_mul]

theorem ident {p : ℕ} (hp : p.Prime) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {X : T.M} {n : ℕ}
    (hy : n • X ∈ T.Λ) {q : Ω} (hq0 : q ≠ 0) (hq : q ^ (n ^ 2) = T.cx (n • X)) :
    (T.ϑ X / q) ^ (n ^ 2 * (n + 2)) * T.ϑ ((n + 1) • X) ^ n = T.ϑ X ^ (n * (n + 1) ^ 2) := by
  have hc : T.cx (n • X) = (T.c ⟨n • X, hy⟩ : Ω) := by simp [ThetaVarietyData.cx, hy]
  set C : Ω := (T.c ⟨n • X, hy⟩ : Ω) with hCdef
  have hC0 : C ≠ 0 := Units.ne_zero _
  have e3 : T.ϑ ((n + 1) • X) = C * T.χv ⟨n • X, hy⟩ X * T.ϑ X := by
    rw [succ_nsmul']; exact hT.o1 X ⟨n • X, hy⟩
  have hχn : T.χv ⟨n • X, hy⟩ X ^ n = C ^ 2 := by
    rw [← χv_nsmul, hCdef, csq hp hT]
  have hq' : q ^ (n ^ 2 * (n + 2)) = C ^ (n + 2) := by rw [pow_mul, hq, hc]
  have hexp : n * (n + 1) ^ 2 = n ^ 2 * (n + 2) + n := by ring
  rw [e3, div_pow, mul_pow, mul_pow, hχn, hq', hexp, pow_add]
  field_simp
  ring

theorem ne_succ {p : ℕ} {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {X : T.M} {n : ℕ}
    (hy : n • X ∈ T.Λ) (h0 : T.ϑ X ≠ 0) : T.ϑ ((n + 1) • X) ≠ 0 := by
  have e3 : T.ϑ ((n + 1) • X) = T.c ⟨n • X, hy⟩ * T.χv ⟨n • X, hy⟩ X * T.ϑ X := by
    rw [succ_nsmul']; exact hT.o1 X ⟨n • X, hy⟩
  rw [e3]
  exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (χv_ne T _ X)) h0

end ThetaTorsionNonvanishing

end PadicSections.G.ZarhinThetaJacobians
