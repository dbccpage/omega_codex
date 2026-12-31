import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G G' C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem isOfFinOrder_gauss (F : Model 𝔈 K) {x : Pt K} (h : IsAlg x.χ) : IsOfFinOrder (gauss F x) := FarTwistSite.fin_gauss F h

theorem exists_unit_roots (𝔈 : Curve p) [NormedField C] [NormedAlgebra ℂ_[p] C] (z : Roots p C) :
    ∃ η : ℤ_[p]ˣ, ∀ x : ℚ_[p], (z.e (.ofAdd x) : C) = algebraMap ℂ_[p] C (ex 𝔈 (((η : ℤ_[p]) : ℚ_[p]) * x)) := FarTwistSite.exists_unit 𝔈 z

theorem Site.far_of [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] (S : Site K E) (η₀ : ℤ_[p]ˣ)
    (hS : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = ((η₀ : ℤ_[p]) : ℚ_[p]) * logNorm (u : K))
    {P : Pt K × Chars G C → Prop} (h : ∀ᶠ y in S.far 𝔈 C, P y) :
    E.Far fun n δ => ∀ (z : Roots p C) (η : ℤ_[p]ˣ),
      (∀ x : ℚ_[p], (z.e (.ofAdd x) : C) = algebraMap ℂ_[p] C (ex 𝔈 (((η : ℤ_[p]) : ℚ_[p]) * x))) →
      ∀ χ, IsAlg χ → S.Lifts (E.θ z n * δ) χ → P (⟨n, η * η₀, χ⟩, E.θ z n * δ) := FarTwistSite.far_of S η₀ hS h

end ArtinSoluble.L.Vec
