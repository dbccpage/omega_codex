import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
def ShiftsPlane {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (U : Subgroup Q) (x : Q → ℂ_[p]) (a : Q → Polynomial ℂ_[p]) (u : MulAut Q) : Prop := ∃ s, ∀ y ∈ U, x (u y) = x y ∧ a (u y) = a y + .C (s * x y)
def BoundedCoefficientsPlaneShift : Prop := P.ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U x a => (∀ y, x y ∈ (zC p).range) → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ u γ, d = .single u γ → IsUnipotentOnCoset x t u → ShiftsPlane U x a u → ∀ r (b : Fin r → _) μ B, Ba θ d α β (PlaneCharacter x a t) b μ B →
  IsNilpotent (B.map constantCoeff) ∧ ∀ n, HasFiniteRankStableSet α β μ B ((WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b))
def NoOneRootShiftedPlane : Prop := VirtuallySolubleAction.ForAllGroupRingPairs fun p _ _ _ _ _ G θ _ U => ∀ α β x a, α ≠ 0 → OnPositiveRationalLine α β → MulAut.conj.range ≤ G → (∀ y, x y ∈ (zC p).range) →
  ¬ ∀ t ∈ FiniteOrderCharacters₂ p U, ∃ u ∈ G, ∃ γ, IsWeightPlane θ (.single u γ) α β U x a ∧ IsOneWeightModulo (U.map MulAut.conj) θ (.single u γ) α β 1 ∧ IsUnipotentOnCoset x t u ∧ ShiftsPlane U x a u
def OfD : Prop := (LogTranscendentalOverBounded → BoundedCoefficientsPlaneShift) ∧ (RationalLineTwoLeafPoints → InnerErrorsAffine → BoundedCoefficientsPlaneShift → P.L2 → NoOneRootShiftedPlane)
end ProPGrothendieck.SO.A
