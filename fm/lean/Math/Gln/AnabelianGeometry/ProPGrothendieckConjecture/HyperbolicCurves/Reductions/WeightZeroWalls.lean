import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.HyperbolicTarget
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
def W2 : Prop := AT' fun p _ _ Y A O h x => ∀ r i (e : Fin r → Ix h) (N : Set (MulAut Y.Q)) ζ (R : Set Y.Q) (y : ℕ → Y.Q), EnumeratesComplementOfPair₂ i e → MatricesSpanTop (p := p) O x i e N ζ → (∀ n ∈ N, IsTrivialOnHoms p O n ∧ ∀ u ∈ R, n.symm u ∈ R) →
  (∀ u ∈ R, ∀ (ξ : CharacterSpace₂ p O) c, Tr ξ → ξ.1 u = 1 → NodalCurveWithGroup.IsCharacterCocyclePair O ξ.1 c → A.bz ξ.1 c = 0 → c u = 0) → (∀ k, IsSeenByHom p O (y k) ∧ y k ∈ R) → ∃ k m, k ≠ m ∧ IsProportionalOnHoms p O (y k) (y m)
def WeightZeroSeesElements : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q), A.IsProPGroupOfCurve₂ → (∀ V, ¬ A.IsCuspPlace V) → ∀ y : Y.Q, y ≠ 1 →
  ∃ (N : OpenNormalSubgroup Y.Q) (k : ℕ) (m : _), y ^ k ∈ N ∧ NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 m ∧ A.bz 1 m = 0 ∧ m (y ^ k) ≠ 0
def GenericPunctureSpecialization : Prop := ForAllGenericPunctures fun _ P K Ω Ω' _ _ _ _ _ L C _ J M D => ∀ (V : ValuationSubring Ω) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (h : ProPGrothendieck.Ge M →* Q), IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C →
  (∀ W, IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) = V.comap (algebraMap L Ω) → ∃ g ∈ ProPGrothendieck.Ge L, ∀ x, g x ∈ W ↔ x ∈ V) → Continuous h → Function.Surjective h → h.ker = NuS M D P →
  ∃ ρ : ProPGrothendieck.Ge L →* Q, Continuous ρ ∧ Function.Surjective ρ ∧ ρ.ker = NuS L (insert (V.comap (algebraMap L Ω)) C) P ∧ (∀ u v, ρ u = h v → ∀ x, (∀ n ∈ NuS L C P, n.1 x = x) → v.1 (J x) = J (u.1 x)) ∧
    ∀ s : Ω ≃ₐ[L] Ω, (∀ x, s x ∈ V ↔ x ∈ V) → ∃ τ : Ω' ≃+* Ω', (∀ x, τ (algebraMap Ω Ω' x) = algebraMap Ω Ω' (s x)) ∧ (∀ f ∈ L, τ (J f) = J f) ∧
      ∀ (u u' : ProPGrothendieck.Ge L) (v v' : ProPGrothendieck.Ge M), u'.1 = s * u.1 * s⁻¹ → (∀ x, v'.1 (τ x) = τ (v.1 x)) → ρ u = h v → ρ u' = h v'
def P0 : Prop := AW' fun p _ K Ω _ _ _ L C => C = ∅ → HasInfiniteOuterImage₂ {p} L C → ∀ (V W : ValuationSubring Ω) (U : OpenSubgroup (Ω ≃ₐ[L] Ω)), IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K W →
  (∀ s ∈ U, (∀ x, s x ∈ V ↔ x ∈ V) → ∃ n ∈ NuS L C {p}, ∀ x, n.1 (s x) ∈ W ↔ x ∈ W) → ∃ g ∈ ProPGrothendieck.Ge L, ∀ x, g x ∈ W ↔ x ∈ V
def WeightZeroImplications : Prop := (W2 → WeightZeroSeesElements) ∧ (WeightZeroSeesElements → GeometricMapCriterion) ∧ (GenericPunctureSpecialization → P0) ∧ (P0 → PointDeterminedByDecomposition)
end ProPGrothendieck.HyperbolicCurves
