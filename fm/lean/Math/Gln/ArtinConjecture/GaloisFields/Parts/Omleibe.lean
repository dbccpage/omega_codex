import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaWedgeDecay.ClosedFormGrowth
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizDecay
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy ArtinGaloisProofs.OmegaIntegrability ArtinGalois.ThetaKernelLeibniz
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ThetaWedgeTerm (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a a' : FiniteAdelicGeneralLinear₂ K N) (x : X.H)
    (W : X.ι ⊕ Fin X.q → X.H × X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) (d s t : X.δ) (y : X.H) : ℂ :=
  cw X η a' W τ d s t y * Θf X (αf X P φ a a' s t) (wl X W τ) y x

lemma k_le (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) (d s : X.δ) :
    ‖(cst X)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ) * sg X * (Pi.single d 1 : X.δ → ℂ) s‖ ≤ ‖(cst X)⁻¹‖ := by
  have h1 : ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have h2 : ‖sg X‖ = 1 := by simp [sg]
  have h3 : ‖(Pi.single d 1 : X.δ → ℂ) s‖ ≤ 1 := by
    by_cases h : s = d
    · subst h; simp
    · simp [h]
  rw [norm_mul, norm_mul, norm_mul, h1, h2, mul_one, mul_one]
  calc ‖(cst X)⁻¹‖ * ‖(Pi.single d 1 : X.δ → ℂ) s‖ ≤ ‖(cst X)⁻¹‖ * 1 := by gcongr
    _ = _ := mul_one _

lemma arith {cη cθ s t m Pr Pl Pw : ℝ} {n q M : ℕ} (hcη : 0 ≤ cη) (hcθ : 0 ≤ cθ) (hm : 0 ≤ m)
    (hPl : 0 ≤ Pl) (hPr : 0 ≤ Pr) (hab : s ^ n * t ^ (q + 1) * m ^ (M + n + (q + 1)) ≤ m ^ M)
    (hP : Pl * Pr ≤ Pw) :
    (cη * t ^ q * Pr) * (cθ * (s ^ n * t) * m ^ (M + n + (q + 1)) * Pl) ≤ cη * cθ * m ^ M * Pw := by
  calc (cη * t ^ q * Pr) * (cθ * (s ^ n * t) * m ^ (M + n + (q + 1)) * Pl)
      = cη * cθ * (s ^ n * t ^ (q + 1) * m ^ (M + n + (q + 1))) * (Pl * Pr) := by ring
    _ ≤ cη * cθ * m ^ M * Pw := by gcongr

end ArtinGaloisProofs.OmegaLeibnizDecay
