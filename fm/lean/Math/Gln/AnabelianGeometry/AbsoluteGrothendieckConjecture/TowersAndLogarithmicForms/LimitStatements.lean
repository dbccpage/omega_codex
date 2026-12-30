import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.PencilStatements

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def BoundedFamilyUltralimitExists : Prop := ∀ (U : Ultrafilter ℕ) (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (a : ℕ → PadicAlgCl p)
    (B : ℝ), FiniteDimensional ℚ_[p] K → (∀ᶠ t in (U : Filter ℕ), a t ∈ K ∧ ‖a t‖ ≤ B) →
    ∃ a0 ∈ K, Tendsto a (U : Filter ℕ) (𝓝 a0)

def LimitProperties : Prop := ∀ (U : Ultrafilter ℕ) (Ω : Type) [NontriviallyNormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (n δ : ℕ) (Cht : ℕ → BigradedPolynomial p n) (Ch : BigradedPolynomial p n),
    (∀ a, ‖algebraMap ℂ_[p] Ω a‖ = ‖a‖) → (∀ᶠ t in (U : Filter ℕ), SplitsOnHyperplanes p Ω δ (Cht t)) → Ch ≠ 0 →
    (∀ m, Tendsto (fun t => (Cht t).coeff m) (U : Filter ℕ) (𝓝 (Ch.coeff m))) →
    SplitsOnHyperplanes p Ω δ Ch ∧
    (∀ (yt : ℕ → Fin n → Ω) (y : Fin n → Ω), y ≠ 0 → Tendsto yt (U : Filter ℕ) (𝓝 y) →
      (∀ᶠ t in (U : Filter ℕ), Supp p (Cht t) (yt t)) → Supp p Ch y) ∧
    ∀ (θt : ℕ → Fin n → Ω) (θ : Fin n → Ω), Tendsto θt (U : Filter ℕ) (𝓝 θ) → polynomialInSecondVariables p Ch θ ≠ 0 →
      (∀ᶠ t in (U : Filter ℕ), polynomialInSecondVariables p (Cht t) (θt t) ≠ 0) ∧
      (∀ yt : ℕ → Fin n → Ω,
        (∀ᶠ t in (U : Filter ℕ), yt t ≠ 0 ∧ ∑ j, θt t j * yt t j = 0 ∧ Supp p (Cht t) (yt t)) →
        ∃ (la : ℕ → Ω) (y : Fin n → Ω), y ≠ 0 ∧ Tendsto (fun t => la t • yt t) (U : Filter ℕ) (𝓝 y) ∧
          ∑ j, θ j * y j = 0 ∧ Supp p Ch y) ∧
      ∀ y : Fin n → Ω, y ≠ 0 → ∑ j, θ j * y j = 0 → Supp p Ch y →
        ∃ yt : ℕ → Fin n → Ω, Tendsto yt (U : Filter ℕ) (𝓝 y) ∧
          ∀ᶠ t in (U : Filter ℕ), yt t ≠ 0 ∧ ∑ j, θt t j * yt t j = 0 ∧ Supp p (Cht t) (yt t)

end
end AbsoluteGrothendieck.CrossedProductTowers
