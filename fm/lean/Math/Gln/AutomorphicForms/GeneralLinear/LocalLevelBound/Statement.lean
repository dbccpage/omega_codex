import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions

def Ord (c : ℤ → ℂ) (a : ℤ) : Prop := c (-a) ≠ 0 ∧ ∀ e < -a, c e = 0
section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {m : ℕ} (t : v.adicCompletion k)
def Row (x : Mx (m + 1) (v.adicCompletion k)) : Prop := ∀ b, ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ ‖t‖
def IsFixedByLastRowCongruence {H : Type} [Group H] (j : GL (Fin (m + 1)) (v.adicCompletion k) →* H) (Φ : H → ℂ) : Prop := ∀ κ ∈ KO v (m + 1), Row v t κ.val → ∀ g, Φ (g * j κ) = Φ g
def IR (x : Mx (m + 1) (v.adicCompletion k)) : ℂ := if ‖x‖ ≤ 1 ∧ Row v t x then 1 else 0
def TruncatedCornerCharacter (ρ : ℝ) (y : Mx (m + 1) (v.adicCompletion k)) : ℂ := if ∀ a b, ‖y a b‖ ≤ if b = Fin.last m then ρ / ‖t‖ else ρ then psi (ev v (y (Fin.last m) (Fin.last m))) else 0
def Top {H : Type} [Group H] (μ : Measure (v.adicCompletion k)) (j : GL (Fin (m + 1)) (v.adicCompletion k) →* H) (Φ : H → ℂ) : Prop :=
  ∀ g, ∫ x, ex0 (fun y => if y ∈ KO v (m + 1) then conj (psi (ev v (t * y.val (Fin.last m) (Fin.last m)))) * Φ (g * j y⁻¹) else 0) x ∂muM μ (m + 1) (m + 1) = 0
def IsWhittakerNormalForm [AdeleTopologyProperties k] (ϖ : (v.adicCompletion k)ˣ) (c : k) (Φ : G k (m + 1) → ℂ) : Prop := EigenvectorFromZeros.IsSmallerCompactInvariant v Φ ∧
  ∀ y (l : Fin m → ℤ), gv v y = 1 → l ≠ 0 → co c 0 Φ (y * up m.le_succ (finitePlaceEmbedding v (dg fun i => ϖ ^ l i))) = 0
end
def St_irr : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → ∀ ψ ∈ spn {v} φ, ψ ≠ 0 → φ ∈ spn {v} ψ
def LocalFunctionalEquationAtLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) c φ (S : Finset (Pl k)) M Pg Qg, InCuspidalClass f φ → IsModulus₂ S M → Lev Set.univ M φ →
  ‖pv v M.val‖ < 1 → IsSimpleVector v M φ → HasScalarZetaCoefficients v μ f c → Rep v f.n c Pg Qg → ∃ C : ℂ, C ≠ 0 ∧ ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ → ∀ P Q P' Q', Rep v f.n (tc v μ Ψ ψ) P Q →
    Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ Ψ) ψ) P' Q' → ∀ X : ℂ, X ≠ 0 → C * P.eval X * Qg.eval X * conj (Q'.eval (conj (1 / (q v * X)))) = Pg.eval X * Q.eval X * conj (P'.eval (conj (1 / (q v * X))))
def St_pol : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) c φ M (κ : ℂ), InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → HasScalarZetaCoefficients v μ f c →
  ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, ∀ ψ ∈ spn {v} φ, ∀ ψ' ∈ spn {v} φ, (∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ Ψ)) ψ' g = if e = 0 then κ * ψ' g else 0) →
  ∃ C : ℂ, C ≠ 0 ∧ ∀ e, C * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ψ) ψ' 1 = conj κ * c e * TranslatedInnerProduct ψ ψ' 1
def St_nf : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (M : (Ad k)ˣ) ϖ, IsUnramifiedCharacterOff c {v}ᶜ → Unif v ϖ → ∃ ν : G k (m + 1) →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces {v} y) ∧
  ∀ Φ, Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → Lev {v} M Φ → IsWhittakerNormalForm v ϖ c (act ν Φ) ∧ ∀ y, gv v y = 1 → co c 0 (act ν Φ) y = co c 0 Φ y
def St_inj : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) h φ₀ h₀ φ, c ≠ 0 → InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ → ∀ Θ ∈ spn {v} φ,
  (∀ y x, gv v y = 1 → co c 0 Θ (y * up m.le_succ (finitePlaceEmbedding v x)) = 0) → Θ = 0
def St_k1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) ϖ t h φ₀ h₀ Φ, IsUnramifiedCharacterOff c {v}ᶜ → Unif v ϖ → ‖t‖ < 1 → InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ → IsWhittakerNormalForm v ϖ c Φ →
  HasLevelAlong v (finitePlaceEmbedding v) t Φ → IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) Φ
def HeckeActionOnLevelVector : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (c : k) ϖ t h φ₀ h₀ Φ, IsUnramifiedCharacterOff c {v}ᶜ → Unif v ϖ → t ≠ 0 → ‖t‖ < 1 →
  InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ → IsWhittakerNormalForm v ϖ c Φ → IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) Φ → ∃ V : ℝ, 0 < V ∧ ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (IR v t)) Φ g = if e = 0 then V * Φ g else 0
def LevelTestFunctionTransforms : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (t δ : v.adicCompletion k), Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖δ‖ → t ≠ 0 → ‖t‖ < 1 →
  IR (m := m) v t ∈ TsF _ (m + 1) ∧ TruncatedCornerCharacter (m := m) v t ‖δ‖ ∈ TsF _ (m + 1) ∧ (∃ κ : ℝ, 0 < κ ∧ ConjTransposeFourierTransform v μ (TruncatedCornerCharacter (m := m) v t ‖δ‖) = fun x => κ * IR v t x) ∧
  ∀ e : ℤ, Valued.v (δ ^ (m + 1) / t) < WithZero.exp (-e) → restrictToDetValuation e (TruncatedCornerCharacter (m := m) v t ‖δ‖) = 0
def St_top : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (t δ : v.adicCompletion k) (e : ℤ) h φ₀ h₀ Φ,
  Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖δ‖ → t ≠ 0 → ‖t‖ < 1 → Valued.v (δ ^ (m + 1) / t) = WithZero.exp (-e) → InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ →
  (∀ ψ ∈ spn {v} Φ, TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedCornerCharacter v t ‖δ‖)) ψ) Φ 1 = 0) → Top v (δ / t) μ (finitePlaceEmbedding v) Φ
def St_drop : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (t' δ : v.adicCompletion k) ϖ (H : Type) [Group H] (j : GL (Fin (m + 1)) _ →* H) Φ,
  Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖δ‖ → Unif v ϖ → t' ≠ 0 → ‖t'‖ ≤ 1 → IsFixedByLastRowCongruence v (ϖ.val * t') j Φ → Top v (δ / (ϖ.val * t')) μ j Φ → IsFixedByLastRowCongruence v t' j Φ ∧ (‖t'‖ = 1 → Φ = 0)
def St_one : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m d : ℕ) (c₀ : k) ϖ h φ₀ h₀ φ M c, IsUnramifiedCharacterOff c₀ {v}ᶜ → Unif v ϖ →
  Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖(ϖ.val ^ d)⁻¹‖ → InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → HasScalarZetaCoefficients v μ ⟨m + 1, h, φ₀, h₀⟩ c → ∀ Φ ∈ spn {v} φ, Φ ≠ 0 → IsWhittakerNormalForm v ϖ c₀ Φ →
  ∃ N : ℕ, 1 ≤ N ∧ IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ ∧ Ord c (N + (m + 1) * d)
def St_adm : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ ψ M (ν : G k f.n →₀ ℂ), InCuspidalClass f φ → InCuspidalClass f ψ → (∀ y ∈ ν.support, IsTrivialOffPlaces {v} y) →
  (∀ φ' ∈ LevelPartOfTranslateSpan v M φ, act ν φ' = 0) → Lev {v} M ψ → act ν ψ = 0
def OrderBoundsLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) c ϖ, Eigen f → HasScalarZetaCoefficients v μ f c → Unif v ϖ → ∃ a : ℕ, Ord c a ∧
  (∃ φ, InCuspidalClass f φ ∧ HasLevelAlong v (finitePlaceEmbedding v) (ϖ.val ^ a) φ) ∧ ∀ (ε : ℤ) (M : (Ad k)ˣ), ε = 1 ∨ ε = -1 → ∃ ν : G k f.n →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces {v} y) ∧ ∀ φ, InCuspidalClass f φ → Lev {v} M φ →
    HasLevelAlong v (finitePlaceEmbedding v) (ϖ.val ^ a) (act ν φ) ∧ ∀ y, gv v y = 1 → co (ε : k) 0 (act ν φ) y = co (ε : k) 0 φ y

end GeneralLinearForms.LocalLevelBound
