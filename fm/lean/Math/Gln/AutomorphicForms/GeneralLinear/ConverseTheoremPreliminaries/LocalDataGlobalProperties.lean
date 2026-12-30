import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.Defs
import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k]

variable (k) in
structure Loc where
  P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)
  B : Form k → Pl k → Multiset (ℕ × ℂ)
  e : Form k → Pl k → ℂ
  c : Form k → Pl k → ℤ
def Same (f g : Form k) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ a
def IsOddCharacterWithParameters (T : Finset (Pl k)) (η : Form k) (κ : Pl k → ℂ) : Prop := Par η T (ch κ) ∧ (∀ τ, HasInfinitesimalCharacter τ η.φ {0}) ∧
  ∀ (w : InfinitePlace k) (e : w.Completion ≃+* ℝ) g, η.φ (g * infinitePlaceEmbedding w e (-1)) = -η.φ g

namespace Loc
variable (Λ : Loc k)
def sup (f : Form k) (v : Pl k) : Multiset ℂ := pF √(q v) (Λ.B f v)
variable (X : LocalParameterData k) (f : Form k) (S : Finset (Pl k)) (s : ℂ)
def PartialTensorEulerProduct : ℂ := ∏' v : {v // v ∉ S}, (eulerFactorPolynomial (ten (X.sup v) (Λ.sup f v)) (qs v.1 s))⁻¹
def DualPartialLFunction : ℂ := ∏' v : {v // v ∉ S}, (eulerFactorPolynomial ((ten (X.sup v) (Λ.sup f v)).map (·⁻¹)) (qs v.1 s))⁻¹
def ell : ℂ := (∏ τ, rg (lR (tR (X.R τ) (Λ.P f τ))) s) * ∏ v ∈ S, eulerFactorPolynomial (lF √(q v) (tF (X.F v) (Λ.B f v))) (qs v s)
def num : ℂ := (∏ τ, rg (pR (tR (X.R τ) (Λ.P f τ))) s) * ∏ v ∈ S, eulerFactorPolynomial (ten (X.sup v) (Λ.sup f v)) (qs v s) *
  ((X.sup v).map fun α => Λ.e f v * (α * qs v s) ^ Λ.c f v).prod
def den : ℂ := (∏ τ, rg ((pR (tR (X.R τ) (Λ.P f τ))).map Neg.neg) s) *
  ∏ v ∈ S, eulerFactorPolynomial ((ten (X.sup v) (Λ.sup f v)).map (·⁻¹)) (qs v s)

variable [IsTotallyReal k]
def Q2 : Prop := ∀ [AdeleTopologyProperties k] (T : Finset (Pl k)) (X : LocalParameterData k) (m : ℕ), X.IsAdmissibleParameterData T (m + 1) → ∃ c : ℂ, c ≠ 0 ∧
  ∀ (h : 0 < m) (φ : G k m → ℂ) (hφ : IsCuspForm φ) (W : G k (m + 1) → ℂ) (a : G k m → ℂ), Pure ⟨m, h, φ, hφ⟩ → IsWhittakerProduct T X W → IsWhittakerTypeWeight T 1 a →
    (∀ g, a g ≠ 0 → ∀ v ∈ T, ‖(gv v g).val.det‖ = 1) → (∀ v ∈ T, ∀ g, φ (g * finitePlaceEmbedding v (-1)) = φ g) → ∃ S₀, ∀ S ⊇ S₀, ∃ E σ, IsEntireFiniteOrderInStrips E ∧
      ∀ s : ℂ, σ < s.re →
        zt (-1) (rs W a) φ (s - 1 / 2) * Λ.ell X ⟨m, h, φ, hφ⟩ (S \ T) s = E s * Λ.PartialTensorEulerProduct X ⟨m, h, φ, hφ⟩ S s ∧
        zt 1 (rs (du W) (du a)) (φ ∘ transposeInverse₃) (s - 1 / 2) * Λ.ell X ⟨m, h, φ, hφ⟩ (S \ T) (1 - s) * Λ.den X ⟨m, h, φ, hφ⟩ (S \ T) s =
          c * Λ.num X ⟨m, h, φ, hφ⟩ (S \ T) (1 - s) * E (1 - s) * Λ.DualPartialLFunction X ⟨m, h, φ, hφ⟩ S s
end Loc

variable (k)
def Spec : Prop := ∀ [AdeleTopologyProperties k] (m : ℕ) (h : 0 < m) (D : G k m → ℂ), Continuous D → IsCuspidalFunction₂ D →
  (∀ a b : ℝ, IntegrableOn D {g | lnd g ∈ Set.Icc a b} (qm k m m)) →
  (∀ φ hφ (a b : ℝ), Pure ⟨m, h, φ, hφ⟩ → ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ g ∂qm k m m = 0) → D = 0
def Theta : Prop := ∀ l : (k →+* ℂ) → ℕ, (∀ τ, 0 < l τ) → ∃ θ : Form k, θ.IsTemperedAtAlmostAllPlaces ∧ ∀ τ, HasInfinitesimalCharacter τ θ.φ {(l τ : ℂ) / 2, -(l τ : ℂ) / 2}

end GeneralLinearForms.ConverseTheoremPreliminaries
