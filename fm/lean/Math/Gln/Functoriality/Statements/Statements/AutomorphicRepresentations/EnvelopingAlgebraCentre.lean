import Gln.Functoriality.Statements.CentreFiniteness.Statement
open NumberField
namespace AutomorphicRepresentation
def CentralIff : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (z : List (Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) →₀ ℂ),
  Central z ↔ ∀ X (ψ : AdelicFunction F n), IsSmoothAtInfinity ψ → op z (D X ψ) = D X (op z ψ)
end AutomorphicRepresentation
