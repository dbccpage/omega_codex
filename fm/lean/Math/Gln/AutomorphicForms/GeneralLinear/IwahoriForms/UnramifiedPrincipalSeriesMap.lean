import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.EigenvectorApproximation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def chU {k : Type} [Field k] [NumberField k] (v : Pl k) (α : List ℂ) (i : ℕ) (t : (v.adicCompletion k)ˣ) : ℂ := α.getD i 1 ^ ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ)

def JointEigenvalueAnisotropicForm : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (b : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (ι : Type) (T : ι → Module.End ℂ E) (c : ι → ℂ) (x : E), (∀ y, b y y = 0 → y = 0) → (∀ i j, Commute (T i) (T j)) → x ≠ 0 →
  (∀ i, T i x = c i • x) → ∃ ξ : E, ξ ≠ 0 ∧ ∀ i y, b (T i y) ξ = c i * b y ξ
def RationalProductRootMultiplicity : Prop := ∀ (P Q : ℂ[X]) (α : List ℂ) (C : ℂ) (a : ℤ) (q₀ σ : ℝ), 1 < q₀ → P ≠ 0 → Q ≠ 0 → C ≠ 0 → (0 : ℂ) ∉ α →
  (∀ s : ℂ, σ < s.re → P.eval ((q₀ : ℂ) ^ (-s)) * (α.map fun z => 1 - z * (q₀ : ℂ) ^ (-s)).prod = C * ((q₀ : ℂ) ^ (-s)) ^ a * (α.map fun z => 1 - (q₀ * z * (q₀ : ℂ) ^ (-s))⁻¹).prod * Q.eval ((q₀ : ℂ) ^ (-s))) →
  ∀ z : ℂ, z ≠ 0 → (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹ = (α.count z : ℤ) - α.count (z / q₀)

def St_g1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (κ : GL (Fin n) (v.adicCompletion k)), ‖t‖ < 1 → κ ∈ KO v n → (∀ a b : Fin n, b < a → ‖κ.val a b‖ ≤ ‖t‖) →
  ∃ y d l, y ∈ KO v n ∧ Uni y ∧ (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) ∧ l ∈ KO v n ∧ Uni (transposeInverse₃ l) ∧ (∀ a b : Fin n, b < a → ‖l.val a b‖ ≤ ‖t‖) ∧ κ = y * dg d * l
def TateCharacterIntegralOverShells : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (χ : v.adicCompletion k → ℂ) (ρ : ℝ), Chr χ ρ → ∃ (d : ℤ) (c₀ : ℝ), 0 < c₀ ∧
  ∀ (u : v.adicCompletion k) (e : ℤ), ‖u‖ = 1 → ∫ x in {x | Valued.v x = WithZero.exp (-e)}, χ (u * x) ∂μ = c₀ * (q v : ℂ) ^ (-e) * (if d ≤ e then 1 - (q v : ℂ)⁻¹ else if e + 1 = d then -(q v : ℂ)⁻¹ else 0)
def UnramifiedPrincipalSeriesZeta : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) (α : List ℂ) (f : GL (Fin n) (v.adicCompletion k) → ℂ) (t : v.adicCompletion k), α.length = n → (0 : ℂ) ∉ α → t ≠ 0 → ‖t‖ < 1 →
  Ind (chU v α) f → HasLevelAlong v (MonoidHom.id _) t f → ∀ᶠ R : ℝ in atTop, ∃ (C : ℂ) (a : ℤ) (σ : ℝ), C ≠ 0 ∧ ∀ s : ℂ, σ < s.re →
    HasSum (fun e : ℤ => exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) f 1)
      (C * qs v s ^ a * (α.map fun z => (1 - (q v * z * qs v s)⁻¹) / (1 - z * qs v s)).prod * f 1)

structure Ell {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (α : List ℂ) (ξ : G k f.n → ℂ) (F : GL (Fin f.n) (v.adicCompletion k) → ℂ) : Prop where
  cl : InCuspidalClass f ξ
  iw : IsIwahoriFixed v ξ
  ind : Ind (chU v α) F
  rt : ∀ κ ∈ KO v f.n, (∀ a b, b < a → Valued.v (κ.val a b) < 1) → ∀ g, F (g * κ) = F g
  ne : F 1 ≠ 0
  rel : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * ξ (g * finitePlaceEmbedding v x)) = 0) → m.sum (fun x a => a * F x) = 0
  fix : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, IsIwahoriFixed v (fun g => m.sum fun x a => a * ξ (g * finitePlaceEmbedding v x)) → m.sum (fun x a => a * F x) = ip (fun g => m.sum fun x a => a * ξ (g * finitePlaceEmbedding v x)) ξ
def St_ell : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (α : List ℂ), HasIwahoriExponents v f α → ∃ ξ F, Ell v f α ξ F
def St_emb : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (α : List ℂ) ξ F, Ell v f α ξ F → ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * F (g * x)) = 0) →
  ∀ g, m.sum (fun x a => a * ξ (g * finitePlaceEmbedding v x)) = 0

end GeneralLinearForms.IwahoriForms
