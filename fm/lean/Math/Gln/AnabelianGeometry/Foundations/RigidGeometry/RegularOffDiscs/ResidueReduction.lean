import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.PivotGapReduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def ResidueSumGivenPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Q, IsDiscPlaceParametrization X Q → ∀ a a', IsRegularOffDiscs X a → IsRegularOffDiscs X a' → HasFinitePolarPart X a → HasFinitePolarPart X a' →
    ∑ j, ∑ᶠ i : ℤ, (i : ℂ_[l]) * (X.e a j (-i) * X.e a' j i) = 0
def ResidueFromExpansion : Prop := ∀ (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F] (V : HPlace k F)
  (ρ : KaehlerDifferential k F →ₗ[k] k), PadicSections.V.IsResidueMapAt V ρ → ∀ t : F, IsUnif V t → ∀ (a a' : F) (c c' : ℤ → k) (N : ℕ),
    (∀ M : ℕ, ∃ y ∈ V.1, t ^ N * a - ∑ n ∈ Finset.range M, algebraMap k F (c ((n : ℤ) - N)) * t ^ n = t ^ M * y) →
    (∀ M : ℕ, ∃ y ∈ V.1, t ^ N * a' - ∑ n ∈ Finset.range M, algebraMap k F (c' ((n : ℤ) - N)) * t ^ n = t ^ M * y) →
    (∀ n < -(N : ℤ), c n = 0) → (∀ n < -(N : ℤ), c' n = 0) →
    ρ (a • KaehlerDifferential.D k F a') = ∑ᶠ i : ℤ, (i : k) * (c (-i) * c' i)
def PolesAtDiscCenters : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Q, IsDiscPlaceParametrization X Q →
    Function.Injective (fun j => Q j 0) ∧ ∀ a, IsRegularOffDiscs X a → HasFinitePolarPart X a →
    (∀ P : HPlace Ω F, (∀ j, P ≠ Q j 0) → a ∈ P.1) ∧ ∀ j, ∃ (c : ℤ → Ω) (N : ℕ), (∀ n, b.j (c n) = X.e a j n) ∧
      (∀ n < -(N : ℤ), c n = 0) ∧ ∀ m : ℕ, ∃ y ∈ (Q j 0).1,
        X.ta j ^ N * a - ∑ n ∈ Finset.range m, algebraMap Ω F (c ((n : ℤ) - N)) * X.ta j ^ n = X.ta j ^ m * y
theorem existsGapPolarDatum_of3 (hP : PointsOverDiscs) (hE : ExistsPivotGapEchelonDatum) (hM : ExpansionMultiplicative) (hR : ResidueSumGivenPoints) (hS : RegularOffDiscsEchelonExpansion) (hA : EchelonSumRegularOffDiscs) : ExistsGapPolarDatum := by
  intro l _ Ω κ F _ _ _ _ b M k τ hAc hG
  obtain ⟨k₀, hk₀⟩ := hP l Ω κ F b M k τ hAc hG
  refine ⟨k₀, fun k' hk' r X => ?_⟩
  obtain ⟨Q, hQ⟩ := hk₀ k' hk' r X
  obtain ⟨Γ, fn, h2⟩ := hE l Ω κ F b M k' τ hG r X
  have h := h2.1
  exact ⟨DatumOfEchelon X Γ fn h (fun p p' => hM l Ω κ F b M k' τ hG r X _ _ (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (fun p p' => hR l Ω κ F b M k' τ hG r X Q hQ _ _ (h.1 p) (h.1 p') (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (hS l Ω κ F b M k' τ hG r X Γ fn h2), fn, fun p => rfl,
    fun a => ⟨hA l Ω κ F b M k' τ hG r X Γ fn h2 a, hS l Ω κ F b M k' τ hG r X Γ fn h2 a⟩⟩
end PadicSections.G.LocalCurveModels
