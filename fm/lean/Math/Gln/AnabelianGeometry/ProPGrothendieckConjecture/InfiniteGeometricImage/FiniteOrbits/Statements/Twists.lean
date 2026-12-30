import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs

noncomputable section
namespace ProPGrothendieck.SO.N
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
def IsTwistAlongEdge {F : Type} [Group F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n) (e : Fin k) (s : MulAut F) (w : F) : Prop := ∃ a, (∀ d ∈ G.D (G.vt e), s d = a * d * a⁻¹) ∧ ∀ d ∈ G.D (G.vo e), s (G.t e * d * (G.t e)⁻¹) = a * w * G.t e * d * (a * w * G.t e)⁻¹
def ActionsDifferByEdgeTwists : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ k _ G => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (κ κ' : E →* MulAut F) (u : E → ℤ_[p]ˣ), (Continuous fun z : E × F => κ z.1 z.2) → (Continuous fun z : E × F => κ' z.1 z.2) →
  (∀ e, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G ∧ ∀ v, ∃ f, ∀ d ∈ G.D v, (κ' e * (κ e)⁻¹) d = f * d * f⁻¹) → ∃ a : E → Fin k → ℤ_[p], Continuous a ∧ ∀ e, (∀ e', a (e * e') = a e + u e • a e') ∧
    (a e = 0 ↔ κ' e * (κ e)⁻¹ ∈ (MulAut.conj : F →* _).range) ∧ ∀ i, ∃ w, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (G.c i) (a e i) w ∧ IsTwistAlongEdge G i (κ' e * (κ e)⁻¹) w
end ProPGrothendieck.SO.N
