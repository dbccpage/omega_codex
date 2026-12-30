import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOperator

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
def twistedDifferenceAlong {V R : Type} [Ring R] (τ : R) (κ : V → V) (g : V → R) : V → R := τ • (g ∘ κ) - g
def ForallPointsWithCurve (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (U : Subgroup Q) (_ : ℕ) (_ : Q → ℂ_[p]) (_ : U →* ℂ_[p]⟦X⟧), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (U : Subgroup Q) h (z : Fin h ⊕ Fin h → U) (χ : U →* SurfacePowerSeriesRing p h) (ψ : U →* ℂ_[p]) (x : Q → ℂ_[p])
    (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧), p ≠ 2 → ProP p Q → IsUniversalSurfaceCharacter z χ → (∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ N ≤ O, IsOpenCharacteristicSubgroup N) → Continuous ev → (∀ y, ev (χ y) = ψ y • rescale (x y) (exp ℂ_[p])) → ψ ∈ FiniteOrderCharacters₂ p U → IsZeroExtendedHom U x → x ≠ 0 → (∀ y : U, x y = 0 → ψ y = 1) →
    T p Q U h x (ev.toMonoidHom.comp χ)
def GNl : Prop := ForallPointsWithCurve fun p _ _ _ _ _ U h x Ψ => ∀ (κ : U →* U) (t : U), Continuous κ → (∀ y : U, x (κ y) = x y) →
  (∀ (ψ' : U →* ℂ_[p]) A, Continuous ψ' → (∀ y : U, x y = 0 → ψ' y = 1) → IsActionOnCohomology ψ' κ A → ψ' = 1 ∨ IsNilpotent (A - ψ' t • 1)) → ∀ c ∈ ContinuousTwistedCocycles Ψ, ∀ y ∈ commutator U, (twistedDifferenceAlong (Ψ t⁻¹) κ)^[2 * h] c y = 0
def GLg : Prop := ForallPointsWithCurve fun p _ Q _ _ _ U _ x Ψ => ∀ (k : MulAut Q) (κ : U →* U) (t : U) (M : ℕ), leG p k → (∀ y : U, (κ y : Q) = k y) → ∀ c ∈ ContinuousTwistedCocycles Ψ, (∀ y ∈ commutator U, (twistedDifferenceAlong (Ψ t⁻¹) κ)^[M] c y = 0) → ∀ y ∈ commutator U,
  (mk fun i => lg k (lec c i) y) = x t • (X * c y) + ∑ i ∈ Finset.range M, ((-1) ^ i / (i + 1) : ℂ_[p]) • (twistedDifferenceAlong (Ψ t⁻¹) κ)^[i + 1] c y
def GSg : Prop := ForallPointsWithCurve fun p _ Q _ _ _ U _ x Ψ => ∀ (G : Subgroup (MulAut Q)) (θ d : MulAut Q →₀ ℂ_[p]) (m : ℕ), AdK p G → (∀ k ∈ G, leG p k) → (∀ k ∈ G, ∀ y, k y ∈ U ↔ y ∈ U) → (∀ k ∈ θ.support ∪ d.support, k ∈ G) → lw θ x = -x → lw d x = 0 →
  (∀ c ∈ ContinuousTwistedCocycles Ψ, ∀ i, ∀ y ∈ commutator U, ad θ d 0 1 (m + 1) (lec c i) y = 0) → ∀ (K : Type) [Fintype K] (n : K → Module.End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)) (w : K → ℕ → ℂ_[p]) (M : ℕ) (σ : ℂ_[p]),
  (∀ a c, (∀ y ∈ commutator U, c.1 y = 0) → ∀ y ∈ commutator U, (n a c).1 y = 0) → (∀ a c, ∀ y ∈ commutator U, ((n a ^ M) c).1 y = 0) →
  (∀ c : ContinuousTwistedCocycles Ψ, ∀ y ∈ commutator U, leL d c.1 y = σ • (X * c.1 y) + ∑ a, ∑ i ∈ Finset.range M, w a i • ((n a ^ (i + 1)) c).1 y) → ∀ c : ContinuousTwistedCocycles Ψ, ∀ y ∈ commutator U, σ • (X * c.1 y) = 0
def AX' (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (_ : Set (MulAut Y.Q)) (_ : MulAut Y.Q) (_ : ℂ_[p]) (_ : Subgroup Y.Q), Subgroup (MulAut Y.Q) → (Y.Q → ℂ_[p]) → Prop) : Prop :=
  ForallGeneratorLines fun p _ Y S s e U D x => ∀ G : Subgroup (MulAut Y.Q), IsCompactOverInner G → (∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) → s ∈ G → D ≤ G → T p Y S s e U D x
def GOw : Prop := ForallGeneratorLines fun p _ Y S s e U D x => OnlyWeightsMoveOnAllLayers S s e {0, 1, 2} → ∀ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ D ⊔ U.map MulAut.conj) → ∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → (∀ y : U, x y = 0 → t y = 1) → ∀ c ∈ ContinuousTwistedCocycles t, ∀ c₀ c₁,
  c₀ = Function.extend Subtype.val c (0 : Y.Q → ℂ_[p]) → c₁ = lw d c₀ ∘ Subtype.val → ∀ γ, F.HasGeneralizedWeight s (γ * e) c₀ → γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ c₁ ∈ TwistedCoboundaries t
def GOl : Prop := AX' fun p _ Y _ s e U D x => ∀ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ D ⊔ U.map MulAut.conj) → WeightOneNearLine (.single s e⁻¹) d U x 1 → ∃ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 ∧ (∀ y : U, x y = 0 → t y = 1) ∧ ∀ c ∈ ContinuousTwistedCocycles t,
  lw d (Function.extend Subtype.val c (0 : Y.Q → ℂ_[p])) ∘ Subtype.val ∈ TwistedCoboundaries t → ∃ b ∈ PlaneCocycles (PlaneCharacter x 0 t), ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, cf 0 0 0 ∘ b = c ∧ ActsOnCoefficients (lw d) b (f • (PlaneCharacter x 0 t - 1))
def GO' : Prop := AX' fun p _ Y S s e U D x => OnlyWeightsMoveOnAllLayers S s e {0, 1, 2} → ∀ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ D ⊔ U.map MulAut.conj) → WeightOneNearLine (.single s e⁻¹) d U x 1 → ∃ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 ∧ (∀ y : U, x y = 0 → t y = 1) ∧ ∀ c ∈ ContinuousTwistedCocycles t, ∀ c₀ c₁,
  c₀ = Function.extend Subtype.val c (0 : Y.Q → ℂ_[p]) → c₁ = lw d c₀ ∘ Subtype.val → (∀ γ, F.HasGeneralizedWeight s (γ * e) c₀ → γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ c₁ ∈ TwistedCoboundaries t) ∧ (c₁ ∈ TwistedCoboundaries t → ∃ b ∈ PlaneCocycles (PlaneCharacter x 0 t), ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, cf 0 0 0 ∘ b = c ∧ ActsOnCoefficients (lw d) b (f • (PlaneCharacter x 0 t - 1)))
theorem go_join (w : GOw) (l : GOl) : GO' := fun p _ Y S s e φ U D x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 G g1 g2 g3 g4 mv d sd wn =>
  let ⟨t, a, b, c, g⟩ := l p Y S s e φ U D x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 G g1 g2 g3 g4 d sd wn
  ⟨t, a, b, c, fun z m c₀ c₁ e0 e1 => ⟨w p Y S s e φ U D x x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 mv d sd t a b c z m c₀ c₁ e0 e1, fun q => g z m (by rw [← e0, ← e1]; exact q)⟩⟩
end ProPGrothendieck.SO.F
