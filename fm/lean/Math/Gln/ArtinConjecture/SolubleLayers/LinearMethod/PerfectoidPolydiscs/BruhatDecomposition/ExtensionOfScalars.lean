import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}

theorem exists_geoFibre (e : S →ₐ[ℂ_[p]] R) {Z : Set (Pt p R)} (hZ : IsSpace Z) {y : Pt p S} (h : ∀ x ∈ Z, x.comap e = y) :
    ∃ (Ω : Geo p) (φ : S →ₐ[ℂ_[p]] Ω), .of φ = y ∧
      ∀ k ω, deRhamComplex.Closed Z k ω → deRhamComplex.Exact (geoFibre e Z φ) k (AlexanderSpanierDeRhamCochain.map includeLeft ω) → deRhamComplex.Exact Z k ω := by
  have c := y.isCover_bar.baseChange (B := R ⊗[ℂ_[p]] y.Bar) e hZ h includeLeft includeRight
    ⟨⟨fun σ => Algebra.TensorProduct.map (.id _ _) (y.gal σ), by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩ (by simp) (by simp)
    (fun P a b z => z.induction_on (by simpa using a 0 0) (by simpa using a) b) fun _ α β _ => ⟨productMap α β, by simp⟩
  exact ⟨_, _, y.of_bar, fun _ _ => c.exact_of_map⟩
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
