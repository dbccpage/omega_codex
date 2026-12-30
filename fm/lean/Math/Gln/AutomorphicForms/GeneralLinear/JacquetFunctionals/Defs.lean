import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Statement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev Sm (f : GL (Fin n) 𝕜 → ℂ) : Prop := SmoothAt (MonoidHom.id _) f
abbrev li (X : Matrix (Fin n) (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := lie (MonoidHom.id _) X f
abbrev dH (a b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := elementaryLieDerivative (MonoidHom.id _) a b f
def holomorphicFieldWord (w : List (Fin n × Fin n)) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := w.foldr (fun p h => dH p.1 p.2 h) f
def tau (𝕜 : Type) [RCLike 𝕜] : CharacterEntry := (1, 1 / (dd 𝕜 : ℂ))
def sh1 (L : List CharacterEntry) (k : ℕ) (e : CharacterEntry) : List CharacterEntry := List.ofFn fun i : Fin (k + 1) => L.getD i 0 + if i.val = k then e else 0
def IsNearExponentList (n : ℕ) (L : List CharacterEntry) (R : ℝ) (M : List CharacterEntry) : Prop := ∀ i < n, (M.getD i 0).1 = (L.getD i 0).1 ∧ ‖(M.getD i 0).2 - (L.getD i 0).2‖ ≤ R
def c0 (c : 𝕜) : ℂ := 2 * Real.pi * I * cc c
def kap (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) : ℂ := rA 𝕜 (L.getD n 0) - n / 2
def vv (k : Fin (n + 1)) (g : GL (Fin (n + 1)) 𝕜) : ℂ := cc (g.val (Fin.last n) k)
def nv (g : GL (Fin (n + 1)) 𝕜) : ℝ := ∑ k, ‖g.val (Fin.last n) k‖ ^ 2
def ub (k : Fin (n + 1)) (g : GL (Fin (n + 1)) 𝕜) : ℂ := conj (vv k g) / nv g
def ur (x : Fin n → 𝕜) : GL (Fin (n + 1)) 𝕜 := gm fun a b => (if a = b then 1 else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0
def uc (x : Fin n → 𝕜) : GL (Fin (n + 1)) 𝕜 := gm fun a b => (if a = b then 1 else 0) + if b = Fin.last n then Fin.lastCases (motive := fun _ => 𝕜) 0 x a else 0
def dlo (y : GL (Fin n) 𝕜) : GL (Fin (n + 1)) 𝕜 := (sg (n + 1))⁻¹ * up (Nat.le_succ n) y * sg (n + 1)
def nx (x : Fin n → 𝕜) : ℝ := 1 + ∑ i, ‖x i‖ ^ 2
def res (F : GL (Fin (n + 1)) 𝕜 → ℂ) (x : Fin n → 𝕜) (h : GL (Fin n) 𝕜) : ℂ := F (up (Nat.le_succ n) h * sg (n + 1) * ur x) * mp h.val.det (-1 / 2)
def PolynomialDifferentialOperatorSum {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (κ : ℂ)
    (f : GL (Fin (n + 1)) 𝕜 → ℂ) : GL (Fin (n + 1)) 𝕜 → ℂ := ∑ i, (p i).eval κ • holomorphicFieldWord (w i) fun g => ub (k i) g * f g
section
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ)
def FirstRowIntegral (F : GL (Fin (n + 1)) 𝕜 → ℂ) : ℂ := ∫ x, l (res F x) * ek (-(c * sup 0 (ur x))) ∂Measure.pi fun _ => μ
end

end GeneralLinearForms.JacquetFunctionals
