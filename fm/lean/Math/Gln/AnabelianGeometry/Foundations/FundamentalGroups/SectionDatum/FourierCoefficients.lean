import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.CyclotomicField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.UltrametricLemma
import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.SectionFourierCoefficients
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]
def up (E : PruferCharEmbedding l) {r : ℕ} (V : PruferNode l r → ℂ_[l]) (T : Fin r → ℂ_[l]) : ℂ_[l] := V fun j => Function.invFun E.1 (T j)
def Fit (E : PruferCharEmbedding l) (E' : CyclotomicNodeFunctions.Cy l ℂ_[l]) : Prop := ∀ (m x : ℕ) (y : PruferGroup l), x < l ^ m →
  (E.1 y = E'.ε m ^ x ↔ fr y = x / (l : ℝ) ^ m) ∧ ∃ y' : PruferGroup l, E.1 y' = E'.ε m ^ x
def IsPadicScalarEnd (A : PruferGroup l →+ PruferGroup l) (α : ℤ_[l]) : Prop :=
  ∀ (m : ℕ) (u : ℤ) (y : PruferGroup l), (l : ℤ_[l]) ^ m ∣ α - u → l ^ m • y = 0 → A y = u • y
def RealizesAction (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (φ : Au l → PruferNode l 2 → ℂ_[l]) (𝒜 : CyclotomicNodeFunctions.Act l ℂ_[l]) : Prop := ∃ ι : 𝒜.G → Au l,
  (∀ g, IsIsometryFixingField k (ι g) ∧ (∀ z, 𝒜.σ g z = ι g z) ∧ 𝒜.ψ g = up E (φ (ι g))) ∧ ∀ σ, IsIsometryFixingField k σ → ∃ g, ι g = σ
def Br : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l), (∃ E', Fit E E') ∧
  (∀ (r m : ℕ) (K : ℝ) (V : PruferNode l r → ℂ_[l]), Lam E m K V ↔ CyclotomicNodeFunctions.IsBoundedPolynomialOnRoots (l ^ m) (up E V) K) ∧
  (∀ E' V, Fit E E' → IsOrderOneVanishingOnSimplex E V → CyclotomicNodeFunctions.IsOrderOneVanishingBelowLine E' (up E V)) ∧
  ∀ k φ, (∀ σ, IsIsometryFixingField k σ → Bd E 1 (φ σ)) → ∃ 𝒜, RealizesAction E k φ 𝒜
def PruferEndomorphismScalar : Prop := ∀ (l : ℕ) [Fact l.Prime] (A : PruferGroup l →+ PruferGroup l), ∃ α, IsPadicScalarEnd A α ∧
  ∀ (B : PruferGroup l →+ PruferGroup l) β (n p : ℤ), IsPadicScalarEnd B β → ((∀ y, n • A y = p • B y) ↔ n * α = p * β)
def LLb : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) ψ A B, JD E k ψ A B →
  JD E k (fun σ x => ψ σ ![x 1, x 0]) B A ∧ ∀ s c j p σ, IsIsometryFixingField k σ → Bd E 1 (LL E ψ s c j p σ)
def NodeWeightComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) E', Fit E E' → ∀ (m x y : ℕ) (z : PruferNode l 2) (s : ℤ) (pr : Bool),
  x < l ^ m → y < l ^ m → l ^ m < x + y → E.1 (z 0) = E'.ε m ^ x → E.1 (z 1) = E'.ε m ^ y →
  CyclotomicNodeFunctions.lp l (s * PP z) * (if pr then ‖S E (z 0 + z 1)‖ else 1) =
    CyclotomicNodeFunctions.lp l (s * CyclotomicNodeFunctions.pp l 1 + CyclotomicNodeFunctions.wt l (CyclotomicNodeFunctions.nodeWeight₂ (-s) false pr) m x y) ∧
  CyclotomicNodeFunctions.lp l (s * PP (-z)) * (if pr then ‖S E (z 0 + z 1)‖ else 1) = CyclotomicNodeFunctions.lp l (CyclotomicNodeFunctions.wt l (CyclotomicNodeFunctions.nodeWeight₂ s true pr) m x y)
def PeB : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) E' (k : FinitePadicSubfield l) ψ A B α β, Fit E E' → JD E k ψ A B → IsPadicScalarEnd A α → IsPadicScalarEnd B β →
  ∃ e : ℕ, 0 < e ∧ ∀ (s c j : ℤ) (p : ℕ) 𝒜, c ^ 2 = 1 → p ≤ 1 → RealizesAction E k (LL E ψ s c j p) 𝒜 →
    CyclotomicNodeFunctions.NodeEigenvalueCondition E' 𝒜 (s * c * (α : ℚ_[l]) / e) (s * c * (β : ℚ_[l]) / e) (CyclotomicNodeFunctions.nodeWeight₂ (-(s * c)) (decide (c = -1)) (decide (p = 1)))
def CyclotomicPowerEigenvalueCondition : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) E' (k : FinitePadicSubfield l) (j : ℤ) 𝒜,
  RealizesAction E k (fun σ _ => chi σ ^ j) 𝒜 → CyclotomicNodeFunctions.NodeEigenvalueCondition E' 𝒜 0 0 0
def KuB : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) ψ A B, JD E k ψ A B →
  ∀ (s c j : ℤ) (p : ℕ) 𝒜, s ^ 2 = 1 → c ^ 2 = 1 → RealizesAction E k (LL E ψ s c j p) 𝒜 → CyclotomicNodeFunctions.HasKummerDatum 𝒜
def KuM : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ 𝒜 : CyclotomicNodeFunctions.Act l ℂ_[l], CyclotomicNodeFunctions.HasKummerDatum 𝒜 ∧ ∀ T, CyclotomicNodeFunctions.IsPrimePowerTorsionFamily l T →
  ∃ y : ℂ_[l], y ≠ 0 ∧ ∀ g, 𝒜.ψ g T * 𝒜.σ g y = y
def HighLevelNodeEstimate : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (m₀ : ℕ) (ζ η η' : ℝ) (x₀ : PruferGroup l), 0 < ζ → 0 < η → η < η' →
  ∃ m₁, ∀ m ≥ m₁, ∀ (V : PruferNode l 1 → ℂ_[l]) (K : ℝ), Lam E m K V →
    (∀ u : PruferGroup l, l ^ m • u = 0 → fr u < ζ → ‖V ![x₀ + u]‖ ≤ K * η) → Lam E m₀ (K * η') V
def FourierCoefficientStatement : Prop := ∀ (l r m : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l), ∃ (F : Finset (PruferNode l r)), (∀ x, x ∈ F ↔ l ^ m • x = 0) ∧
  ∀ (V : PruferNode l r → ℂ_[l]) (a : (Fin r → ℕ) → ℂ_[l]),
    (∀ y, a y = ((l : ℂ_[l]) ^ (m * r))⁻¹ * ∑ x ∈ F, V x * ∏ j, (E.1 (x j))⁻¹ ^ y j) →
    (∀ x ∈ F, V x = ∑ y ∈ Fintype.piFinset fun _ => Finset.range (l ^ m), a y * ∏ j, E.1 (x j) ^ y j) ∧
    (∀ K, Lam E m K V ↔ ∀ y, ‖a y‖ ≤ K) ∧
    ((∃ P : MvPolynomial (Fin r) ℤ_[l], ∀ x ∈ F, V x = MvPolynomial.eval₂ zc (fun j => E.1 (x j)) P) ↔
      ∀ y, a y ∈ Set.range (zc (l := l)))
end PadicSections.G.SectionFourierCoefficients
