import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.Modulus
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace
namespace ArtinSoluble.X.Fr.LargeSieve₂
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem norm_le (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {h : RamanujanSelberg.G k r → ℂ} (hh : IsTest Sg h) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (a : Fin n → ℂ) (l : Fin n → RamanujanSelberg.Pl k → Fin r → ℤ) (t : Fin n → RamanujanSelberg.G k r) (f : RamanujanSelberg.G k r → ℂ),
      Disjoint T Sg → Function.Injective l → (∀ i v, Antitone (l i v)) → (∀ i, IsTor T (l i) (t i)) →
      (∀ x, f x = ∑ i, a i * (∏ v ∈ T, dl v (-1 / 2) (l i v)) * h ((t i)⁻¹ * x)) →
      ‖∫ g, (∫ u, f (u.1⁻¹ * g) * Z.χ u.1 ∂Z.μU) * star (f g) ∂Z.μ‖ ≤ C * ∑ i, ‖a i‖ ^ 2 := Modulus.norm_le Z hh

end ArtinSoluble.X.Fr.LargeSieve₂
