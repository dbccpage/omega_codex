import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.Evenness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

namespace PadicSections.G.CharacterRelation

open PadicSections.G.ThetaVarieties PadicSections.G.SecondDifference PadicSections.G.QuadraticScaling PadicSections.G.GaloisMultiplierEven

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem step1 {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    {Q : T.M → Ωˣ} (hϑ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) {y : T.M} (hy : y ∈ T.Λ)
    (hσy : σ • y ∈ T.Λ) (Z : T.M) (hZ : T.ϑ Z ≠ 0) :
    T.χv ⟨σ • y, hσy⟩ (σ • Z) * ((T.c ⟨σ • y, hσy⟩ : Ω) * Q 0) =
      (bt Q Z y : Ω) * σ (T.χv ⟨y, hy⟩ Z) * ((Q y : Ω) * σ (T.c ⟨y, hy⟩)) := by
  have h1 : T.ϑ (σ • Z + σ • y) = T.c ⟨σ • y, hσy⟩ * T.χv ⟨σ • y, hσy⟩ (σ • Z) * T.ϑ (σ • Z) :=
    hT.o1 (σ • Z) ⟨σ • y, hσy⟩
  have h2 := hϑ (Z + y)
  rw [smul_add] at h2
  have h3 := congrArg σ (hT.o1 Z ⟨y, hy⟩)
  rw [map_mul, map_mul] at h3
  have h4 := hϑ Z
  have h5 := secondDifference_mul_eq Q Z y
  have hs : σ (T.ϑ Z) ≠ 0 := by simpa using hZ
  apply mul_right_cancel₀ (mul_ne_zero (Q Z).ne_zero hs)
  have h3' : σ (T.ϑ (Z + y)) = σ (T.c ⟨y, hy⟩) * σ (T.χv ⟨y, hy⟩ Z) * σ (T.ϑ Z) := h3
  linear_combination ((Q 0 : Ω)) * (-(T.c ⟨σ • y, hσy⟩ * T.χv ⟨σ • y, hσy⟩ (σ • Z)) * h4 - h1 + h2
      + (Q (Z + y) : Ω) * h3')
    - (σ (T.c ⟨y, hy⟩) * σ (T.χv ⟨y, hy⟩ Z) * σ (T.ϑ Z)) * h5

theorem chi_rel {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    {Q : T.M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hϑ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) {y : T.M} (hy : y ∈ T.Λ)
    (X : T.M) : T.χx (σ • y) (σ • X) = (bt Q X y : Ω) * σ (T.χx y X) := by
  classical
  have hσy : σ • y ∈ T.Λ := (hT.o4 σ).1 y hy
  simp only [ThetaVarietyData.χx, dif_pos hσy, dif_pos hy]
  obtain ⟨A, -, hA⟩ := exists_galoisFixed_theta_add_ne_zero hp hT {X, 0}
  have k1 := step1 hT σ hϑ hy hσy (X + A) (hA X (by simp))
  have k2 := step1 hT σ hϑ hy hσy A (by simpa using hA 0 (by simp))
  have e1 : T.χv ⟨σ • y, hσy⟩ (σ • X) * T.χv ⟨σ • y, hσy⟩ (σ • A) = T.χv ⟨σ • y, hσy⟩ (σ • (X + A)) := by
    simp only [ThetaVarietyData.χv, smul_add, map_add, toMul_add, Units.val_mul]
  have e2 : (bt Q (X + A) y : Ω) = (bt Q X y : Ω) * (bt Q A y : Ω) := by
    rw [secondDifference_add_left hQ, Units.val_mul]
  have e3 : σ (T.χv ⟨y, hy⟩ (X + A)) = σ (T.χv ⟨y, hy⟩ X) * σ (T.χv ⟨y, hy⟩ A) := by
    simp only [ThetaVarietyData.χv, map_add, toMul_add, Units.val_mul, map_mul]
  have n1 : σ (T.χv ⟨y, hy⟩ A) ≠ 0 := by simp [ThetaVarietyData.χv]
  have nC : ((T.c ⟨σ • y, hσy⟩ : Ω) * Q 0) ≠ 0 := by simp
  have nD : ((Q y : Ω) * σ (T.c ⟨y, hy⟩)) ≠ 0 := by simp
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero nC (bt Q A y).ne_zero) n1) nD)
  linear_combination (-(T.χv ⟨σ • y, hσy⟩ (σ • X) * ((T.c ⟨σ • y, hσy⟩ : Ω) * Q 0))) * k2
    + ((T.c ⟨σ • y, hσy⟩ : Ω) * Q 0) ^ 2 * e1 + ((T.c ⟨σ • y, hσy⟩ : Ω) * Q 0) * k1
    + (((T.c ⟨σ • y, hσy⟩ : Ω) * Q 0) * ((Q y : Ω) * σ (T.c ⟨y, hy⟩)) * σ (T.χv ⟨y, hy⟩ (X + A))) * e2
    + (((T.c ⟨σ • y, hσy⟩ : Ω) * Q 0) * ((Q y : Ω) * σ (T.c ⟨y, hy⟩)) * (bt Q X y : Ω) * (bt Q A y : Ω)) * e3

end PadicSections.G.CharacterRelation
