import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
structure Fr (p : ℕ) [Fact p.Prime] where
  P : Type
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : IsTopologicalGroup P] [p4 : CompactSpace P] [p5 : T2Space P] [p6 : TotallyDisconnectedSpace P]
  g : ℕ
  T : BranchedGaloisCover (Qb p) P
  v : AbsoluteValue T.KK ℝ
  D : Derivation (Qb p) T.KK T.KK
  x : T.KK
  odd : p ≠ 2
  auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus g
  sq : Subgroup.center P = ⊥ ∧ ∀ (O : OpenSubgroup P) l, l.Prime → ∃ a b : Fin (O.toSubgroup.index * (g - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup l a b
  gd : IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ D x = 1 ∧ G.Gd v D (fx _ T.af ⊤) x
attribute [instance] Fr.p1 Fr.p2 Fr.p3 Fr.p4 Fr.p5 Fr.p6
namespace Fr
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (w : AbsoluteValue X.T.KK ℝ) (N : Subfield X.T.KK) (θ : RingAut X.T.KK) (c : MulAut X.P)
def TowerInertiaSet : Set X.P := {d | ∀ a, w a ≤ 1 → w (X.T.af d a - a) < 1}
def DecompositionSet₂ : Set X.P := {d | ∀ a, w (X.T.af d a) = w a}
def IsModelOverPadicField : Prop := X.x ∈ N ∧ (∃ B : Finset X.T.KK, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))) ∧ adjoin (Qb p) (N : Set X.T.KK) = fx _ X.T.af ⊤ ∧ Normal N X.T.KK
def ActsWithOrderPrimeToP : Prop := (∀ a ∈ N, θ a = a) ∧ Continuous c ∧ (∀ d, θ * X.T.af d = X.T.af (c d) * θ) ∧ ∀ a, ∃ m, ¬ p ∣ m ∧ (θ ^ m) a = a
def IsTameGenerator : Prop := X.ActsWithOrderPrimeToP N θ c ∧ ∀ a, (X.v a ≤ 1 → X.v (θ a - a) < 1) ∧ (X.v (θ a - a) < X.v a → ∃ k, ∃ b ∈ N, X.v a ^ p ^ k = X.v b)
def IsRamifiedLayerDegreeP (U : OpenNormalSubgroup X.P) : Prop := U.toSubgroup.index = p ∧ ¬ X.TowerInertiaSet X.v ⊆ U
end Fr
def IsOpenNormalOfPrimePowerIndex {P : Type} [Group P] [TopologicalSpace P] (l : ℕ) {U : Subgroup P} (O : Subgroup U) : Prop := IsOpen (O : Set U) ∧ O.Normal ∧ ∃ e, O.index = l ^ e
def ForallSurfaceTower (R : ∀ (p : ℕ) [Fact p.Prime], Fr p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] X, R p X
def InertiaProPTameLayersGood : Prop := ForallSurfaceTower fun p _ X => (∀ d ∈ X.TowerInertiaSet X.v, Tendsto (fun k => d ^ p ^ k) atTop (𝓝 1)) ∧ ∀ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index → G.Gd X.v X.D (fx _ X.T.af V.toSubgroup) X.x ∧ ∀ y, ∃ d ∈ X.DecompositionSet₂ X.v, y * d⁻¹ ∈ V
def TameGeneratorStatement : Prop := ForallSurfaceTower fun _ _ X => ∀ N, X.IsModelOverPadicField N → ∃ θ c, X.IsTameGenerator N θ c
def VanishingCycleExists : Prop := ForallSurfaceTower fun p _ X => ∀ U l, X.IsRamifiedLayerDegreeP U → l.Prime → l ≠ p → ∃ z : U.toSubgroup, z.1 ∈ X.DecompositionSet₂ X.v ∧ Tendsto (fun k => z ^ l ^ k) atTop (𝓝 1) ∧ (∀ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index → z.1 ∈ V) ∧
  ∀ F : Set U.toSubgroup, F = {y | ∀ f : U.toSubgroup →* Multiplicative (ZMod l), Continuous f → f y = 1} → z ∈ F ∧ ∃ O, IsOpenNormalOfPrimePowerIndex l O ∧ z ∉ O ∧ ∀ y ∈ F, ∀ u, y * u * y⁻¹ * u⁻¹ ∈ O
def TwistInfiniteOrder : Prop := ForallSurfaceTower fun p _ X => ∀ N θ c U l, X.IsModelOverPadicField N → X.IsTameGenerator N θ c → X.IsRamifiedLayerDegreeP U → l.Prime → l ≠ p → ∀ m ≠ 0, ∀ d : U.toSubgroup, ∃ (O : Subgroup U.toSubgroup) (y y' : U.toSubgroup), IsOpenNormalOfPrimePowerIndex l O ∧ y'.1 = (c ^ (m : ℕ)) y ∧ y'⁻¹ * (d * y * d⁻¹) ∉ O
def OfT : Prop := (InertiaProPTameLayersGood → VanishingCycleExists) ∧ (InertiaProPTameLayersGood → VanishingCycleExists → TwistInfiniteOrder)
end ProPGrothendieck.MotivicMarkedExtensions.T1
