import Gln.AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Defs

open Matrix Filter Topology MvPolynomial MeasureTheory Complex Laplacian
noncomputable section
namespace MumfordTateTateForms.AE
open MumfordTateTateForms.V (UniversalCover₂)
abbrev U {σ : Type} (s : MvPolynomial σ ℤ) := {y : σ → ℂ // aeval y s ≠ 0}
def o {Z : Type} [TopologicalSpace Z] (x : Z) : UniversalCover₂ x := ⟨x, .mk (.refl x)⟩
def Sz {σ : Type} (P : MvPolynomial σ ℤ) (T : ℝ) : Prop := (P.totalDegree : ℝ) ≤ T ∧ ∀ m, |(P.coeff m : ℝ)| ≤ Real.exp T
def Free {σ : Type} (x : σ → ℂ) (T r : ℝ) : Prop := ∀ P : MvPolynomial σ ℤ, P ≠ 0 → Sz P T → Real.exp (-r) ≤ ‖aeval x P‖
def Hol {σ : Type} [Fintype σ] {s : MvPolynomial σ ℤ} {x : U s} (f : UniversalCover₂ x → ℂ) : Prop :=
  ∀ y : UniversalCover₂ x, ∃ g : (σ → ℂ) → ℂ, AnalyticAt ℂ g y.1.1 ∧ ∀ᶠ y' in 𝓝 y, f y' = g y'.1.1
structure Pv (n t : ℕ) where
  s : MvPolynomial (Fin n) ℤ
  x : U s
  ρ : FundamentalGroup (U s) x →* GL (Fin t) ℤ
  Q : Matrix (Fin t) (Fin t) ℤ
  Q_symm : Qᵀ = Q
  Q_inv : ∀ g, (ρ g).1ᵀ * Q * (ρ g).1 = Q
  h : Fin t → ℤ
  π : UniversalCover₂ x → ℤ → Matrix (Fin t) (Fin t) ℂ
  π_mul : ∀ y i j, π y i * π y j = if i = j then π y i else 0
  π_sum : ∀ y, ∑ j ∈ Finset.univ.image h, π y j = 1
  π_conj : ∀ y j, (π y j).map star = π y (-j)
  π_Q : ∀ y j, (π y j)ᵀ * Q.map (↑) = Q.map (↑) * π y (-j)
  pos : ∀ y j (a : Fin t → ℂ), π y j *ᵥ a = a → a ≠ 0 → 0 < ((-1 : ℂ) ^ j * (a ⬝ᵥ Q.map (↑) *ᵥ star a)).re
  mon : ∀ g y j, π (g • y) j * (ρ g).1.map (↑) = (ρ g).1.map (↑) * π y j
  frame : ∀ y : UniversalCover₂ x, ∃ g : (Fin n → ℂ) → Matrix (Fin t) (Fin t) ℂ, (∀ a b, AnalyticAt ℂ (g · a b) y.1.1) ∧ ∀ᶠ y' in 𝓝 y, IsUnit (g y'.1.1) ∧
    (∀ j b, j < h b → π y' j *ᵥ (g y'.1.1 · b) = 0) ∧ (∀ j, (π y' j).rank = Fintype.card {b // h b = j}) ∧
    ∀ j b v, j + 1 < h b → π y' j *ᵥ (fun a => fderiv ℂ (g · a b) y'.1.1 v) = 0
namespace Pv
variable {n t : ℕ} (V : Pv n t)
def Hdg (y : UniversalCover₂ V.x) (a : Fin t → ℝ) : Prop := V.π y 0 *ᵥ (fun i => (a i : ℂ)) = fun i => (a i : ℂ)
def nj (y : UniversalCover₂ V.x) (a : Fin t → ℝ) (j : ℤ) : ℝ := ((-1 : ℂ) ^ j * ((V.π y j *ᵥ fun i => (a i : ℂ)) ⬝ᵥ V.Q.map (↑) *ᵥ fun i => (a i : ℂ))).re
def ψ (ε : ℝ) (a : Fin t → ℝ) (y : UniversalCover₂ V.x) : ℝ := Real.log ((1 + ε) * ∑ j ∈ Finset.univ.image V.h, V.nj y a j - ε * V.nj y a 0)
def co (y : UniversalCover₂ V.x) : Option (Fin n) → ℂ := fun i => i.elim (aeval y.1.1 V.s)⁻¹ y.1.1
end Pv
def PartsDef8 : Prop := ∀ n t (V : Pv n t), ∃ ε > 0, ∃ C : ℝ, ε ≤ 1 ∧ ∀ a ≠ 0, Continuous (V.ψ ε a) ∧
  (∀ x y, V.Hdg x a → V.ψ ε a x ≤ V.ψ ε a y ∧ (V.ψ ε a y = V.ψ ε a x → V.Hdg y a)) ∧ ∀ (κ : ℂ → UniversalCover₂ V.x) z R, 0 < R → ContinuousOn κ (Metric.ball z R) →
    (∀ i, DifferentiableOn ℂ (fun w => (κ w).1.1 i) (Metric.ball z R)) → ContDiffAt ℝ 2 (V.ψ ε a ∘ κ) z ∧
      ε * ‖fderiv ℝ (V.ψ ε a ∘ κ) z‖ ^ 2 ≤ Δ (V.ψ ε a ∘ κ) z ∧ Δ (V.ψ ε a ∘ κ) z ≤ C / R ^ 2
def PartsDef21 : Prop := ∀ n t (V : Pv n t), ∃ C : ℝ, ∀ y (H : ℝ) (a : Fin t → ℤ), 2 ≤ H → ‖V.co y‖ ≤ Real.exp H → a ≠ 0 → -C * Real.log H ≤ V.ψ 0 (a ·) y
def CarStmt : Prop := ∀ d, ∃ C : ℝ, ∀ (g : (Fin d → ℂ) → ℂ) (A m ε : ℝ), 0 ≤ A → 0 ≤ m → 0 < ε → ε ≤ 1 → DifferentiableOn ℂ g (Metric.ball 0 4) →
  (∀ u ∈ Metric.ball 0 4, ‖g u‖ ≤ Real.exp A) → (∃ u ∈ Metric.ball 0 1, Real.exp (-m) ≤ ‖g u‖) →
  volume {u ∈ Metric.ball (0 : Fin d → ℂ) 1 | ‖g u‖ < Real.exp (-(A + m + 1) * (C * Real.log (2 / ε)) ^ d)} ≤ ENNReal.ofReal ε
def Tr {d : ℕ} (W : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → ℂ) : Prop := IsOpen W ∧ IsConnected W ∧ DifferentiableOn ℂ φ W ∧
  ∀ P : MvPolynomial (Option (Fin d)) ℤ, P ≠ 0 → ∃ u ∈ W, aeval (fun i : Option (Fin d) => i.elim (φ u) u) P ≠ 0
def TowStmt : Prop := ∀ n r (y : Fin n → ℂ) (g : Fin r → (Fin n → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (g i) y ∧ g i y = 0) → (∃ᶠ z in 𝓝 y, ∃ i, g i z ≠ 0) →
  AlgebraicIndependent ℚ y → ∀ O ∈ 𝓝 y, ∃ (d e : ℕ) (T : Matrix (Fin n) (Fin d ⊕ Fin (e + 1)) ℤ) (T' : Matrix (Fin d ⊕ Fin (e + 1)) (Fin n) ℤ) (W : _) (K : Set (Fin (e + 1) → ℂ)) (φ : _),
    T * T' = 1 ∧ T' * T = 1 ∧ Tr (d := d) W φ ∧ IsCompact K ∧ ∀ u ∈ W, (∀ s ∈ K, T.map (↑) *ᵥ Sum.elim u s ∈ O) ∧
      (∀ s ∈ frontier K, ∃ i, g i (T.map (↑) *ᵥ Sum.elim u s) ≠ 0) ∧ ∃ s ∈ K, s 0 = φ u ∧ ∀ i, g i (T.map (↑) *ᵥ Sum.elim u s) = 0
def Good {d : ℕ} (u : Fin d → ℂ) (z : ℂ) : Prop := (∃ c : ℕ, ∀ᶠ T : ℕ in atTop, Free u T (T ^ c)) ∧
  ∀ a b : ℕ, 0 < a → (d * (d + 2) + 5) * a ≤ b → ∃ᶠ T : ℕ in atTop, Free (fun i : Option (Fin d) => i.elim z u) (T ^ a) (T ^ b)
def PartsDef35 : Prop := ∀ d W φ, Tr (d := d) W φ → ∃ u ∈ W, Good u (φ u)
end MumfordTateTateForms.AE
