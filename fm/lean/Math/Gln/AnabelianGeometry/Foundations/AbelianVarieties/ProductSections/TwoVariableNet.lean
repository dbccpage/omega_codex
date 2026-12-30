import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.WeightLift

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def TwoVariableNet (T : ThetaVarietyData K Ω) {r : ℕ} (ν : (Fin (r + 2) → ℤ) →₀ ℤ) (B : Fin r → T.M)
    (X : T.M × T.M) : Ω :=
  ν.prod fun v n => T.ϑ (T.intLinearCombination v (Fin.cons X.1 (Fin.cons X.2 B))) ^ n

def SwapFirstTwo {r : ℕ} (v : Fin (r + 2) → ℤ) : Fin (r + 2) → ℤ :=
  Fin.cons (v 1) (Fin.cons (v 0) fun j => v j.succ.succ)

theorem swapFirstTwo_inj {r : ℕ} : Function.Injective (SwapFirstTwo (r := r)) := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  funext j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => ?_) i) j
  · simpa [SwapFirstTwo] using h1
  · simpa [SwapFirstTwo] using h0
  · have := congrFun h l.succ.succ
    simpa [SwapFirstTwo] using this

theorem intLinearCombination_swapFirstTwo (T : ThetaVarietyData K Ω) {r : ℕ} (v : Fin (r + 2) → ℤ) (X1 X2 : T.M) (B : Fin r → T.M) :
    T.intLinearCombination (SwapFirstTwo v) (Fin.cons X2 (Fin.cons X1 B)) = T.intLinearCombination v (Fin.cons X1 (Fin.cons X2 B)) := by
  simp only [ThetaVarietyData.intLinearCombination, Fin.sum_univ_succ, SwapFirstTwo, Fin.cons_zero, Fin.cons_succ]
  rw [show ((0 : Fin (r + 1)).succ : Fin (r + 2)) = 1 from rfl]
  abel

theorem twoVariableNet_add_period_left (T : ThetaVarietyData K Ω) (o1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X)
    (o2 : ∀ y y' : T.Λ, T.χ y y' = T.χ y' y ∧
      T.c (y + y') = T.c y * T.c y' * Additive.toMul (T.χ y y'))
    {r : ℕ} (B : Fin r → T.M) (ν : (Fin (r + 2) → ℤ) →₀ ℤ)
    (a0 : (ν.sum fun v n => n * v 0) = 0)
    (b00 : (ν.sum fun v n => n * v 0 ^ 2) = 0)
    (b01 : (ν.sum fun v n => n * (v 0 * v 1)) = 0)
    (c0 : ∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ.succ)) = 0)
    (X1 X2 y : T.M) (hy : y ∈ T.Λ) :
    TwoVariableNet T ν B (X1 + y, X2) = TwoVariableNet T ν B (X1, X2) := by
  have H := PadicSections.G.ThetaQuotientsPart02.thetaQuotient_lambda_holds K Ω T o1 o2 (r + 1) (Fin.cons X2 B) ν a0 b00 (fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact b01
    · exact c0 i) X1 y hy
  exact H

theorem twoVariableNet_add_period_right (T : ThetaVarietyData K Ω) (o1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X)
    (o2 : ∀ y y' : T.Λ, T.χ y y' = T.χ y' y ∧
      T.c (y + y') = T.c y * T.c y' * Additive.toMul (T.χ y y'))
    {r : ℕ} (B : Fin r → T.M) (ν : (Fin (r + 2) → ℤ) →₀ ℤ)
    (a1 : (ν.sum fun v n => n * v 1) = 0)
    (b11 : (ν.sum fun v n => n * v 1 ^ 2) = 0)
    (b01 : (ν.sum fun v n => n * (v 0 * v 1)) = 0)
    (c1 : ∀ j : Fin r, (ν.sum fun v n => n * (v 1 * v j.succ.succ)) = 0)
    (X1 X2 y : T.M) (hy : y ∈ T.Λ) :
    TwoVariableNet T ν B (X1, X2 + y) = TwoVariableNet T ν B (X1, X2) := by
  have hs : ∀ (φ : (Fin (r + 2) → ℤ) → ℤ), ((ν.mapDomain SwapFirstTwo).sum fun w n => n * φ w) =
      ν.sum fun v n => n * φ (SwapFirstTwo v) := fun φ =>
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)
  have H := PadicSections.G.ThetaQuotientsPart02.thetaQuotient_lambda_holds K Ω T o1 o2 (r + 1) (Fin.cons X1 B) (ν.mapDomain SwapFirstTwo)
    (by rw [hs (fun w => w 0)]; simpa [SwapFirstTwo] using a1)
    (by rw [hs (fun w => w 0 ^ 2)]; simpa [SwapFirstTwo] using b11)
    (fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hs (fun w => w 0 * w (Fin.succ 0))]
        simp only [SwapFirstTwo, Fin.cons_zero, Fin.cons_succ]
        simpa [mul_comm] using b01
      · rw [hs (fun w => w 0 * w i.succ.succ)]
        simpa [SwapFirstTwo] using c1 i) X2 y hy
  have e : ∀ Z : T.M, PadicSections.G.ThetaQuotientsDefs.gf T (ν.mapDomain SwapFirstTwo) (Fin.cons X1 B) Z =
      TwoVariableNet T ν B (X1, Z) := by
    intro Z
    unfold PadicSections.G.ThetaQuotientsDefs.gf TwoVariableNet
    rw [Finsupp.prod_mapDomain_index_inj swapFirstTwo_inj]
    simp only [intLinearCombination_swapFirstTwo]
  rw [← e, ← e]; exact H

end PadicSections.G.ZarhinThetaJacobians
