import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.IntegralParametrisation
noncomputable section
open Filter Topology PowerSeries NumberField IsDedekindDomain
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]}

theorem exists_param (Q : Quad p k 𝔈) (s : Bool) : ∃ Ω, IsParam Q s Ω :=
  (Ser.exists_param Q s).imp fun _ h => ⟨h.1, fun m f q => (h.2 m f q).imp fun _ => And.imp_left Ser.Span.overW⟩

end ArtinSoluble.L.Op.EllipticFunctions
