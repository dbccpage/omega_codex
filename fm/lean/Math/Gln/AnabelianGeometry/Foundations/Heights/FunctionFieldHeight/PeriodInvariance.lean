import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.AlgebraicSubfield

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem thetaMultiplier_pow_mul_thetaCharacter_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (n : ℕ) (l X : T.M)
    (hl : l ∈ T.Λ) : T.cx l ^ n * T.χx l X ≠ 0 := by
  unfold ThetaVarietyData.cx ThetaVarietyData.χx ThetaVarietyData.χv
  rw [dif_pos hl, dif_pos hl]
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (Units.ne_zero _)

theorem height_period_invariant_of (hC0 : C0) (hS0c : S0c) : HtL := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT τ hτ y y' hy hy' hyy x hx
  have hl : y' - y ∈ T.Λ := by
    have := T.Λ.neg_mem hyy
    rwa [neg_sub] at this
  set l := y' - y with hl_def
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  intro E hE hτE hfl n A N ψ c a D hBf hψ hPD
  have hfly : ∀ b ∈ T.fl y, b ∈ E := by
    intro b hb
    have e1 : y = y' - l := by rw [hl_def]; abel
    have h1 := hT.o5d y' l
    rw [hT.o5c l hl, sup_bot_eq, ← e1] at h1
    exact hfl b (h1 hb)
  have hS := hS0c p K k Ω hp hU h T hT (k0 K k Ω) hCl
  set e := T.cx l ^ n * T.χx l (n • y + A) with he
  have hshift : ∀ j, ψ j y' = e * ψ j y := by
    intro j
    have := ((hS.1 n A A (ψ j) hBf.1 hBf.2.1 hBf.2.1 (hBf.2.2.1 j)).2.2.2) y l hl
    have e2 : y + l = y' := by rw [hl_def]; abel
    rw [e2] at this
    rw [this, he]
  have hne : e ≠ 0 := thetaMultiplier_pow_mul_thetaCharacter_ne_zero T n l _ hl
  apply hx E hE hτE hfly n A N ψ (e⁻¹ * c) a D hBf _ hPD
  intro j
  have := hψ j
  rw [hshift j] at this
  rw [mul_assoc, ← this, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end PadicSections.G.ZarhinThetaJacobians
