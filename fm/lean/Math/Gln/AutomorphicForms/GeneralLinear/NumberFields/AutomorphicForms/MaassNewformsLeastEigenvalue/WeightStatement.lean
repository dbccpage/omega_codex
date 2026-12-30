import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Statement

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms
open GeneralLinearForms.ArchimedeanWhittaker (IsUnitaryGL)
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)

variable {n m k : ℕ} {H : Type} [Group H]
abbrev Fam (H : Type) (n k : ℕ) := AlternatingMap ℝ (Fin n → ℝ) (H → ℂ) (Fin k)
def IsFam (j : GL (Fin n) ℝ →* H) (Φ : Fam H n k) : Prop := ∀ o x g, IsUnitaryGL o → Φ x (g * j o) = Φ (fun a => o.val *ᵥ x a) g
def Forms (F : CuspEigenformOfRank ℚ m) (k : ℕ) (𝔫 : Pl ℚ →₀ ℕ) : Set (Fam (G ℚ (m + 1)) (m + 1) k) := {Φ | (∀ τ (e : CompletionRealEquiv τ), IsFam (infinitePlaceEmbedding _ e) Φ) ∧ ∀ x, F.V (Φ x) ∧ Level 𝔫 (Φ x)}
def HasWeight (F : CuspEigenformOfRank ℚ m) (𝔠 : Pl ℚ →₀ ℕ) (k : ℕ) : Prop := (∀ j, Set.finrank ℂ (Forms F k (𝔠 + j)) = Newforms.count m j) ∧ ∀ k' 𝔫, ∀ Φ ∈ Forms F k' 𝔫, Φ ≠ 0 → k' = k ∧ 𝔠 ≤ 𝔫
def Weights : Prop := ∀ [AdeleTopologyProperties ℚ], ∀ m > 0, ∀ (F : CuspEigenformOfRank ℚ m) 𝔠 β w τ l, Full F 𝔠 β w → HasInfinitesimalCharacter τ F.φ l → (∀ z ∈ l, z.re = 0) → ∃ k, HasWeight F 𝔠 k ∧ (AdelicTransferComparison.Transfers →
  (∀ μ N ε, EpsilonFactors₂.HasFunctionalEquation q β μ N ε → μ.countP (·.re = 1) = k) ∧ (l = Multiset.replicate (m + 1) 0 →
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ), IsArtin r 𝔠 β → ClassicalNewforms.AtInfinity r (m + 1 - 2 * k)))
def OfShifts : Prop := ∀ m > 0, ∀ (F : CuspEigenformOfRank ℚ m) (l : Multiset ℂ) N ε, ∀ e ≤ 1, (∀ z ∈ l, z.re = 0) → l.sum = 0 → EpsilonFactors₂.HasFunctionalEquation q (Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f)) (l.map (((e : ℕ) : ℂ) + ·)) N ε →
  ∃ x, IsSystem m l x ∧ x.f = N ∧ x.e = e ∧ ∀ (p : ℕ) v, q v = p → x.β p = Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f) v
def MaassPowers : Prop := ∀ t N f b e η, Squarefree N → ClassicalNewforms.Normal (.maass t) (1 : DirichletCharacter ℂ N) f b e η → ∀ k > 0, ∃ x,
  IsSystem k ((Multiset.range (k + 1)).map fun j : ℕ => ((k : ℂ) - 2 * j) * t * Complex.I) x ∧ x.f = N ^ k ∧ x.e = e * k % 2 ∧ HasDeterminantCharacter (1 : DirichletCharacter ℂ x.f) x.β ∧
    ∀ p : ℕ, p.Prime → x.β p = ClassicalNewforms.sym k (ClassicalNewforms.roots (1 : DirichletCharacter ℂ N) b p)

def WithWeights : Prop := Result ∧ Weights ∧ (AdelicTransferComparison.Transfers → OfShifts ∧ MaassPowers)

end GeneralLinearForms.Least
