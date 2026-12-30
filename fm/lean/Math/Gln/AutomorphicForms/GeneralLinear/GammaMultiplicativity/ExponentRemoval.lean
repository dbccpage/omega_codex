import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemovalDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms

def MinimalEventualRecurrence : Prop := ∀ (ι : Type) (a : ι → ℕ → ℂ) (p : ℂ[X]), p ≠ 0 → (∀ i, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform p (a i) j = 0) → (∀ i, ∃ k₀, ∀ j ≥ k₀, a i j = 0) ∨
  ∃ (P : ℂ[X]) (ρ : ℂ), ρ ≠ 0 ∧ (∀ i, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform (P * (X - C ρ)) (a i) j = 0) ∧ ¬ ∀ i, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform P (a i) j = 0
def St_p0 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ c₀, InCuspidalClass f φ → HasScalarZetaCoefficients v μ f c₀ → ∃ F, ExponentRemovalStage v μ f φ c₀ 0 f.n (zero_add _) [] F c₀
def St_p1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ (f : Form k) φ c₀ i l h α F c, Unif v ϖ → InCuspidalClass f φ → ExponentRemovalStage v μ f φ c₀ i (l + 1) h α F c →
  ∃ p : ℂ[X], p ≠ 0 ∧ Evk v μ ϖ i F p
def St_p2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ (f : Form k) φ c₀ i l (h : i + (l + 1) = f.n) α F c (P : ℂ[X]) (ρ : ℂ), Unif v ϖ → InCuspidalClass f φ → ExponentRemovalStage v μ f φ c₀ i (l + 1) h α F c →
  ρ ≠ 0 → Evk v μ ϖ i F (P * (X - C ρ)) → ¬ Evk v μ ϖ i F P → ∃ F' : GL (Fin f.n) (v.adicCompletion k) → ℂ, (∃ g, F' g ≠ 0) ∧ (∀ y g, Uni y → F' (y * g) = psi (ev v (sup (i + 1) y)) * F' g) ∧
  (∀ (t : Fin f.n → (v.adicCompletion k)ˣ) g, (∀ j, i + 1 ≤ j.val → t j = 1) → F' (dg t * g) = (∏ j : Fin f.n, chU v (α ++ [ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ)]) j (t j) * ((‖(t j).val‖ ^ (((f.n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F' g) ∧
  (∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F' (g * x)) = 0) ∧
  ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F' g) x = c e * NormalizedBlockRestriction v h F' g x
def St_row : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (z : ℂ) (t : v.adicCompletion k), z ≠ 0 → t ≠ 0 → ‖t‖ < 1 → ∀ᶠ R : ℝ in atTop, ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧
  ∀ f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t f → (∀ (x : Blk (m + 1) 1 → v.adicCompletion k) τ g, f (uni x * blockScalarDiagonal 1 τ * g) = chU v [z] 0 τ * ((‖τ.val‖ ^ ((m : ℝ) / 2) : ℝ) : ℂ) * f g) →
    sr v μ R f 1 = HahnSeries.single a C * invGammaLaurentSeries (q v) z * sr v μ R (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1
def St_p3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ (f : Form k) φ c₀ i l (h : i + (l + 1) = f.n) (h' : i + 1 + l = f.n) α F c (P : ℂ[X]) (ρ : ℂ), Unif v ϖ → InCuspidalClass f φ →
  ExponentRemovalStage v μ f φ c₀ i (l + 1) h α F c → ρ ≠ 0 → Evk v μ ϖ i F (P * (X - C ρ)) → ¬ Evk v μ ϖ i F P → ∃ F' c', ExponentRemovalStage v μ f φ c₀ (i + 1) l h' (α ++ [ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ)]) F' c'
def St_p4 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ (f : Form k) φ c₀ i l h α F c, Unif v ϖ → InCuspidalClass f φ → ExponentRemovalStage v μ f φ c₀ i (l + 1) h α F c →
  (∀ g, ∃ k₀, ∀ j ≥ k₀, ak v μ ϖ i F g j = 0) → ∃ e₁ : ℤ, ∀ e > e₁, c e = 0
def LastStageCoefficientsVanish : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ c₀ i h α F c, ExponentRemovalStage v μ f φ c₀ i 0 h α F c → ∀ e ≠ 0, c e = 0
def St_p5 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ c₀ h α F c, InCuspidalClass f φ → ExponentRemovalStage v μ f φ c₀ f.n 0 h α F c → HasIwahoriExponents v f α
def LaurentIdentityOfConvergentSums : Prop := ∀ (q₀ σ : ℝ) (n : ℕ) (c : ℤ → ℂ) (P Q : ℂ[X]), 1 < q₀ → (∃ e₀ : ℤ, ∀ e < e₀, c e = 0) → (∀ s : ℂ, σ < s.re → HasSum (fun e : ℤ => Q.eval ((q₀ : ℂ) ^ (-s)) * (exp (-(s - (n + 1) / 2) * e * Real.log q₀) * c e)) (P.eval ((q₀ : ℂ) ^ (-s)))) →
  ((Q : PowerSeries ℂ) : LaurentSeries ℂ) * ls (fun e => ((q₀ ^ ((e : ℝ) * (n + 1) / 2) : ℝ) : ℂ) * c e) = ((P : PowerSeries ℂ) : LaurentSeries ℂ)
def PolynomialQuotientOrderGamma : Prop := ∀ (q₀ : ℝ) (P Q : ℂ[X]) (α : List ℂ) (G : LaurentSeries ℂ) (c' : ℤ → ℂ) (C : ℂ) (a e₀ e₁ : ℤ), 1 < q₀ → P ≠ 0 → Q ≠ 0 → (0 : ℂ) ∉ α → C ≠ 0 → (∀ e, e < e₀ ∨ e₁ < e → c' e = 0) → ((Q : PowerSeries ℂ) : LaurentSeries ℂ) * G = ((P : PowerSeries ℂ) : LaurentSeries ℂ) →
  G = HahnSeries.single a C * (α.map (invGammaLaurentSeries q₀)).prod * ls c' → ∃ p : Multiset ℂ, (0 : ℂ) ∉ p ∧ ∀ t ≠ 0, (Q.rootMultiplicity t⁻¹ : ℤ) - P.rootMultiplicity t⁻¹ = (α.count t : ℤ) - α.count (t / q₀) - p.count t

end GeneralLinearForms.GammaMultiplicativity
