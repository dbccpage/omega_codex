import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Density
namespace AutomorphicRepComparison
theorem u4 : U4 := fun h1 K _ _ n hn π => by
  obtain ⟨e, st, ne, -⟩ := h1 K n hn π
  have m : ∀ φ, φ ∈ fin π ↔ φ ∈ π.fin := fun φ => Set.ext_iff.1 e φ
  refine ⟨st, ne, fun Q le hQ => or_iff_not_imp_left.2 fun h0 => le_antisymm le fun ψ hψ => ?_⟩
  exact FiniteVectorDecomposition.core π Q (fun φ h => (m φ).1 (le h)) h0 (fun φ h => (hQ φ h).1.1) (fun φ h w => ((hQ φ h).1.2 w).1)
    (fun φ h => (hQ φ h).2.1) (fun φ h => (hQ φ h).2.2) ((m ψ).1 hψ)
end AutomorphicRepComparison
