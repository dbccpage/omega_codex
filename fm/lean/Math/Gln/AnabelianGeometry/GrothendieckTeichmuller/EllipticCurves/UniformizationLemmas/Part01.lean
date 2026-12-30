import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14

noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

def IsDiagonalPoint (ε : ℝ) (w : X Unit) : Prop := w.1.1 = I ∧ w.1.2 () = dg ε
def SmallLoopCondition (ε : ℝ) (t : G (X Unit)) : Prop := ∃ γ : C(unitInterval, X Unit),
  (∀ s, (γ s).1.1 = I ∧ (γ s).1.2 () = rot (2 * Real.pi * s) (dg ε)) ∧ t = curveClass₂ γ
def SmallPathCondition (ε : ℝ) (p : G (X Unit)) : Prop := ∃ γ : C(unitInterval, X Unit),
  (∀ s : unitInterval, IsDiagonalPoint ((1 - s) / 2 + s * ε) (γ s)) ∧ p = curveClass₂ γ
def IsSmallScaleCurve {K : Type} (ε : ℝ) (u : unitInterval → K → ℂ) (γ : C(unitInterval, X K)) : Prop :=
  ∀ s, (γ s).1.1 = I ∧ ∀ i, (γ s).1.2 i = v0 + cm (u s i) (dg ε)

def RotationSquareStatement : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ w t, IsDiagonalPoint (1 / 2) w → SmallLoopCondition (1 / 2) t → t ∈ ProfiniteFundamentalGroup w ∧
  ∃ w' t' p, IsDiagonalPoint ε w' ∧ SmallLoopCondition ε t' ∧ SmallPathCondition ε p ∧ p ∈ P w w' ∧ t' ∈ ProfiniteFundamentalGroup w' ∧ t' = p * t * p⁻¹
def TurnIsTwoHalfTurns : Prop := ∀ (e : El) w, IsDiagonalPoint (1 / 2) w → ∃ t T, SmallLoopCondition (1 / 2) t ∧ e.IsHalfTurnLoop 1 w T ∧ e.w t = T ^ 2
def LocalSeparationStatement : Prop := ∀ (e : El) (K : Type) [Finite K] (ρ : K ↪ ℚ) φ, IsRationalMultipleMap ρ φ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
  ∀ w t, IsDiagonalPoint ε w → SmallLoopCondition ε t → IsClusterTwist (Set.range Sum.inr) (e.Wm K (φ w)) (e.w (profinitePathMap φ t))
def SmallScalePathComparison : Prop := ∀ (e : El) (K : Type) [Finite K] (ρ : K ↪ ℚ) (u : Path (cf q0 ρ) (cf q0 ρ)),
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ γ, IsSmallScaleCurve ε (fun s => (u s).1) γ) ∧ ∀ γ δ, IsSmallScaleCurve ε (fun s => (u s).1) γ →
    Ray e ρ ε δ → δ * profinitePathMap (fg .inr) (e.w (curveClass₂ γ)) * δ⁻¹ = profinitePathMap mk (cls u)
def SmallScaleRotationComparison : Prop := ∀ (_ : El) (K : Type) [Finite K] (ρ : K ↪ ℚ) (u : Path (cf q0 ρ) (cf q0 ρ)) φ,
  IsRationalMultipleMap ρ φ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ t, IsSmallScaleCurve ε (fun s => (u s).1) γ → SmallLoopCondition ε t →
    Commute (curveClass₂ γ) (profinitePathMap φ t)
def CurveSubdivision : Prop := ∀ (e : El) (K : Type) [Finite K] (ρ : K ↪ ℚ) φ (ε : ℝ) p δ, IsRationalMultipleMap ρ φ → 0 < ε →
  ε ≤ 1 / 2 → SmallPathCondition ε p → Ray e ρ (1 / 2) δ →
  ∃ δ', Ray e ρ ε δ' ∧ δ = δ' * profinitePathMap (fg .inr) (e.w (profinitePathMap φ p))
def GraphTransportClause (e : El) {K J : Type} [Finite K] [Finite J] (a : RationalFamilyMaps K J) (z : RationalTupleSpace a.ρ) (T : G (MM (Option K)))
    (δ g : G (M (Option K))) (δ' g' : G (M J)) : Prop := ∃ q ∈ e.FibreMapGraph _ (a.ψ z), Commute q.1 T ∧
  δ * profinitePathMap (fg .inr) q.1 * δ⁻¹ = g ∧ δ' * profinitePathMap (fg .inr) q.2 * δ'⁻¹ = g'
def FibreLoopCollisionStatement : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] (a : RationalFamilyMaps K J) φ
  (l : C(PuncturedLine (cf q0 (Function.Embedding.some.trans a.ρ)), M J))
  (x : PuncturedLine (cf q0 (Function.Embedding.some.trans a.ρ))) (b : Path x x), IsRationalMultipleMap a.ρ φ →
  Rep l (fun w j => a.α j * w.1 + a.β j) → x.1 = q0 (a.ρ none) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
  ∀ (z : RationalTupleSpace a.ρ) t δ δ', z.1.2 = φ z.1.1 → IsDiagonalPoint ε z.1.1 → SmallLoopCondition ε t → Ray e a.ρ ε δ → Ray e a.η ε δ' →
    GraphTransportClause e a z (e.w (profinitePathMap φ t)) δ (profinitePathMap (inc _) (cls b)) δ' (profinitePathMap l (cls b))
def SectionCarriesGraph : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] (a : RationalFamilyMaps K J) φ, IsRationalMultipleMap a.ρ φ →
  ∃ σ : C(X Unit, RationalTupleSpace a.ρ), (∀ w, (σ w).1 = (w, φ w)) ∧ IsRationalMultipleMap a.η (a.Ψ.comp σ) ∧
    ∀ w w', ∀ p ∈ P w w', ∀ q ∈ e.FibreMapGraph _ (a.ψ (σ w')),
      (e.pr φ (a.Ψ.comp σ) p)⁻¹ * q * e.pr φ (a.Ψ.comp σ) p ∈ e.FibreMapGraph _ (a.ψ (σ w))
def uniformizationStatement1 : Prop := X.SquarePathsHomotopic → RotationSquareStatement
def uniformizationStatement2 : Prop := BaseFacts → LocalSeparationStatement
def uniformizationThirdPartOne : Prop := X.SquarePathsHomotopic → BU → SmallScalePathComparison
def uniformizationThirdPartTwo : Prop := X.SquarePathsHomotopic → BU → SmallScaleRotationComparison
def kSC : Prop := SmallScalePathComparison → SmallScaleRotationComparison → FibreLoopCollisionStatement
def uniformizationStatement3 : Prop := GraphTransport₂ → SectionCarriesGraph
def kS2 : Prop := RotationSquareStatement → TurnIsTwoHalfTurns → LocalSeparationStatement → CurveSubdivision → FibreLoopCollisionStatement → SectionCarriesGraph → S2

theorem l21_of (sq : X.SquarePathsHomotopic) (sh : TurnIsTwoHalfTurns) (sd : CurveSubdivision) (a : uniformizationStatement1) (b : uniformizationStatement2) (c1 : uniformizationThirdPartOne) (c2 : uniformizationThirdPartTwo) (c : kSC)
    (e : uniformizationStatement3) (s : kS2) : UniformizationLemma21 := fun l _ ry bu =>
  s (a sq) sh (b l) sd (c (c1 sq bu) (c2 sq bu)) (e ry)

end PadicSections.GrothendieckTeichmullerTheory.R
