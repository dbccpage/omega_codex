import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GeometricIrreducibility.MinimalPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_geometric : ST.kisinRingGeometricComponents (p := p) := ArtinAllFieldsProofs.GeometricallyIrreduciblePrime.minimalPrime_geometricallyIrreducible

end ArtinAllFieldsProofs.CrystallinePath
