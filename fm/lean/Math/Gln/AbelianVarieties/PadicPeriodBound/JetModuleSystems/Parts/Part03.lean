import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part08

open Matrix Fintype MvPolynomial Complex
noncomputable section
namespace JetModuleSystems.G
open AbcFoundations HeightLimitLattices FiniteLengthSystem MumfordTateTateForms.AE

variable {ι κ : Type} [Fintype ι] [Fintype κ]
def Lam (Q : Form ι) (k : ℝ) : Prop := ∀ x : ι → ℤ, x ≠ 0 → Real.exp (2 * k) ≤ Q fun i => x i
def cq (t : Matrix κ ι ℂ) : Form ι := normSqForm fun (p : κ × Bool) a => realOrImaginaryPart p.2 (t p.1 a)
def Len {A : Arith} (dg : Degree A) (S : A.M.Sub ι) (Q q : Form ι) (R : ℝ) : ℝ := HeightForForm dg S (Q + Real.exp (2 * R) • q) - HeightForForm dg S Q
def Deg {e : ℕ} (x : Fin e → ℂ) (t : Matrix κ ι ℂ) (d : ℕ) : Prop :=
  ∃ K : IntermediateField (IntermediateField.adjoin ℚ (Set.range x)) ℂ,
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) K ∧ Module.finrank (IntermediateField.adjoin ℚ (Set.range x)) K ≤ d ∧ ∀ k a, t k a ∈ K
def gv {e : ℕ} (x : Fin e → ℂ) (P : Bool → MvPolynomial (Fin e) ℤ) : ℂ := aeval x (P false) + I * aeval x (P true)

def LowStmt : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (Q : Form ι) (k : ℝ),
  A.Word S → Q.PosDef → Lam Q k → k * lg S - C * mu (card ι) ≤ HeightForForm dg S Q
def PartsDef36 : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (Q q : Form ι) (v R : ℝ),
  A.Word S → Q.PosDef → (∀ y, 0 ≤ q y ∧ q y ≤ Q y) → 0 ≤ v → v ≤ R →
  Len dg S Q q v + Len dg S Q q (R - v) ≤ Len dg S Q q R + C * mu (card ι) ∧
  (R - v) * Len dg S Q q v ≤ v * Len dg S Q q R + R * (C * mu (card ι))
def UpStmt : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℝ, ∀ (e d : ℕ) (ι κ ν β D : Type) [Fintype ι] [Fintype κ] [Fintype ν] [Fintype β]
  (S : A.M.Sub ι) (Q : Form ι) (x : Fin e → ℂ) (t : Matrix κ ι ℂ) (R : ℝ) (u : ν → D → ℂ) (π : β → D → ℂ) (m : ν → Matrix (κ × β) ι ℚ)
  (S' : A.M.Sub (κ × β)), A.Word S → Q.PosDef → (∀ y, cq t y ≤ Q y) → 0 ≤ R → AlgebraicIndependent ℚ x → Deg x t d →
  LinearIndependent ℚ u → (∀ n k a j, ∑ b, (m n (k, b) a : ℂ) * π b j = t k a * u n j) → (∀ n, S.map (m n) ≤ S') →
  card ν * Len dg S Q (cq t) R ≤ 2 * R * lg S' + card ν * (C * mu (card ι + 2 * d * card κ))
structure Fib {e : ℕ} (x : Fin e → ℂ) (Q : Form ι) {Ω : Type} [Fintype Ω] (t : Ω → Matrix κ ι ℂ) (s : ℕ) where
  b : Matrix Ω Ω ℂ
  unit : Function.Injective b.mulVec
  ind : ∀ w (P : Ω → Bool → MvPolynomial (Fin e) ℤ), ∑ l, gv x (P l) * b l w = 0 → P = 0
  b_le : ∀ l w, ‖b l w‖ ≤ Real.exp s
  card_le : card Ω ≤ s
  deg : ∀ w, Deg x (t w) s
  T : Ω → Ω → κ → ι → Bool → MvPolynomial (Fin e) ℤ
  T_eq : ∀ i l k a, gv x (T i l k a) = ∑ w, b i w * b l w * t w k a
  T_deg : ∀ i l k a c, (T i l k a c).totalDegree ≤ s
  T_le : ∀ i l k c μ (y : ι → ℝ), (∑ a, ((T i l k a c).coeff μ : ℝ) * y a) ^ 2 ≤ Real.exp (2 * s) * Q y
def GenStmt : Prop := ∀ {A : Arith} (dg : Degree A) (e : ℕ), ∃ c : ℕ, ∀ (s : ℕ) (k₀ ϱ R : ℝ) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Fintype Ω]
  (S : A.M.Sub ι) (Q : Form ι) (J : Matrix ι ι ℚ) (x : Fin e → ℂ) (t : Ω → Matrix κ ι ℂ) (_ : Fib x Q t s),
  2 ≤ s → A.Word S → Q.PosDef → Lam Q (-s) → HeightForForm dg S Q ≤ s * (card ι + card κ) → (card ι + card κ : ℝ) ≤ Real.exp s →
  S.map J ≤ S → (∀ y, Q (HeightLimitLattices.re J *ᵥ y) ≤ Real.exp (2 * s) * Q y) → (∀ w, t w * J.map (↑) = I • t w) → (∀ w y, cq (t w) y ≤ Q y) →
  AlgebraicIndependent ℚ x → ‖x‖ ≤ Real.exp s → Free x k₀ ϱ → 1 ≤ R → (s + Real.log R) ^ c ≤ k₀ → s ^ c * (ϱ + k₀) ≤ R →
  ∀ w w', Len dg S Q (cq (t w)) R ≤ Len dg S Q (cq (t w')) R + R * (card ι + card κ) / s

end JetModuleSystems.G
