import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.ActionOnPlaces

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.F
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
section
variable {k F G : Type} [Field k] [Field F] [Algebra k F] [Group G] (ρ : G →* F ≃ₐ[k] F) (z : G → G → k)
def CarriesPlaceTo (s : G) (V V' : Place k F) : Prop := ∀ a, ρ s a ∈ V'.1 ↔ a ∈ V.1
def Fr : Prop := ∀ s V, CarriesPlaceTo ρ s V V → s = 1
def IsCoboundaryInFunctions (θ : G → F) : Prop := ∀ s, θ s ≠ 0 ∧ ∀ t, θ (s * t) = z s t • (θ s * ρ s (θ t))
def HasClassDegree (r : AddCircle (1 : ℚ)) : Prop := ∃ (θ : _) (D : Dv k F), IsCoboundaryInFunctions ρ z θ ∧ (∀ s V V', CarriesPlaceTo ρ s V V' → ord V' (θ s) = D V - D V') ∧ r = (deg D / Nat.card G : ℚ)
end
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.F
