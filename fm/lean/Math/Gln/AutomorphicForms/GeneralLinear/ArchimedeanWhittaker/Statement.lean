import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Defs

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

def St_lam : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 →
  IsLam (n := n) μ c (lam μ c)
def St_wf : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 →
  ∀ L : List CharacterEntry, (∀ f ∈ NormalisedPrincipalSeries (n := n) L, IsWhittakerTypeWithGauges c (Wf μ c L f)) ∧ ∀ R : ℝ, ∃ (r : ℕ) (M K : ℕ → ℕ) (A : ℕ → ℝ), ∀ z : Fin n → ℂ, ‖z‖ ≤ R →
    ∀ f ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L z), ∀ B : ℕ → ℝ, (∀ N, PBk (K N) f (B N)) → ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
      HasGaugeBound r (fun N => A N * B N * C ^ M N) fun x => Wf μ c (auxiliaryItem₄ L z) f (x * g)
def WhittakerFunctionalUniqueness₄ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 →
  ∀ (L : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), Ctk (NormalisedPrincipalSeries L) l →
    (∀ f ∈ NormalisedPrincipalSeries L, ∀ y, Uni y → l (fun x => f (x * y)) = ek (c * sup 0 y) * l f) → ∃ a : ℂ, ∀ f ∈ NormalisedPrincipalSeries L, l f = a * lam μ c L f
def ExistsInducedSectionOfTestFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (m : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 →
  ∀ (x₁ : CharacterEntry) (X : List CharacterEntry), X.length = m → ∀ ρ : (Fin m → 𝕜) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ → HasCompactSupport ρ →
    ∃ (U : Set (GL (Fin (m + 1)) 𝕜)) (S : Set (Fin m → 𝕜)) (cf : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → ℂ) (mu : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → GL (Fin m) 𝕜),
      IsOpen U ∧ 1 ∈ U ∧ IsCompact S ∧ (∀ x ∉ S, ∀ η ∈ U, cf x η = 0) ∧ ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => cf p.1 p.2) (Set.univ ×ˢ U) ∧
      ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => mu p.1 p.2) (S ×ˢ U) ∧ (∀ x, cf x 1 = ρ x) ∧ (∀ x, mu x 1 = 1) ∧
      ∀ f' ∈ NormalisedPrincipalSeries (n := m) X, ∃ f ∈ NormalisedPrincipalSeries (n := m + 1) (x₁ :: X), ∀ (h : GL (Fin m) 𝕜), ∀ η ∈ U,
        Wf μ c (x₁ :: X) f (up (Nat.le_succ m) h * η) = mp h.val.det (1 / 2) *
          ∫ x, cf x η * Wf μ c X f' (h * mu x η) * ek (-(c * ∑ i, lastRow₃ h i * x i)) ∂Measure.pi fun _ => μ
def St_swap : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 →
  ∀ (A B : List CharacterEntry) (x x' : CharacterEntry), ¬ IsLinkedBelow 𝕜 x x' → Sub μ (A.length + B.length + 2) c (A ++ x' :: x :: B) (A ++ x :: x' :: B)
def IsUnlinkedRearrangement (L : List CharacterEntry) (Φ : Multiset CharacterEntry) : Prop := Φ.map (rA ℂ) = (L : Multiset CharacterEntry).map (rA ℂ) ∧ Φ.map (rB ℂ) = (L : Multiset CharacterEntry).map (rB ℂ) ∧
  ∀ x ∈ Φ, ∀ y ∈ Φ, ¬ IsLinkedBelow ℂ x y
def St_sort : Prop := ∀ (μ : Measure ℂ) (c : ℂ), IsSelfDualMeasure μ → c ≠ 0 → ∀ L : List CharacterEntry, ∃ Φ : Multiset CharacterEntry, IsUnlinkedRearrangement L Φ ∧
  ∀ L' : List CharacterEntry, (L' : Multiset CharacterEntry) = Φ → Sub μ L.length c L' L
def UnlinkedRearrangementUnique : Prop := ∀ (L : List CharacterEntry) (Φ Φ' : Multiset CharacterEntry), IsUnlinkedRearrangement L Φ → IsUnlinkedRearrangement L Φ' → Φ = Φ'

end GeneralLinearForms.ArchimedeanWhittaker
