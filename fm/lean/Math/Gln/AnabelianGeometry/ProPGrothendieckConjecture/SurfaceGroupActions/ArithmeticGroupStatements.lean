import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteCurveProPGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T T' : BranchedGaloisCover k Q) (N : Subgroup Q)
def L2 (θ : fx k T.af N ≃ₐ[k] fx k T'.af N) : Prop := ∀ q (y z : fx k T.af N), z.1 = T.af q y → (θ z).1 = T'.af q (θ y)
end
def A2 (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), BranchedGaloisCover (Qb p) Y.Q → BranchedGaloisCover (Qb p) Y.Q → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) T T', T.IsFreeOnPlacesWithGenus Y.g → T'.IsFreeOnPlacesWithGenus Y.g → S p Y T T'
def I1 : Prop := A2 fun p _ Y T T' => ∀ (G : Type) [Group G] [Fintype G] (r : Y.Q →* G) h (ω : Fin h → T.KK) ω' ρ F, 2 ≤ h → IsLinearSystemWithForm T r ω ρ F → IsLinearSystemWithForm T' r ω' ρ F →
  rt T ω = fx (Qb p) T.af r.ker → rt T' ω' = fx (Qb p) T'.af r.ker → ∃ θ, L2 T T' r.ker θ
def I2 : Prop := A2 fun p _ Y T T' => ∀ (G : ℕ → Type) [∀ l, Group (G l)] (r : ∀ l, Y.Q →* G l), C.KernelsFormBasis r → (∀ᶠ l in atTop, ∃ θ, L2 T T' (r l).ker θ) → ∃ θ : T.KK ≃ₐ[Qb p] T'.KK, T.Mor T' θ
def IsMarkedCurveIso {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S S' : NodalCurveWithGroup p Y.Q Y.g) (θ : S'.X.Ω ≃ₐ[Qb p] S.X.Ω) : Prop := (∀ x, θ x ∈ S.M 0 ↔ x ∈ S'.M 0) ∧
  ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), ∀ s' ∈ S'.X.PointwiseFixingSubgroup (S'.M 0), (∀ x, s (θ x) = θ (s' x)) → S.π 0 s = S'.π 0 s'
def T2 : Prop := ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (Y : ClosedProPSurfaceGroup p) (S S' : NodalCurveWithGroup p Y.Q Y.g), S.k = 0 → S'.k = 0 →
  (∀ O h (x : Ix h → _), Y.IsSurfaceSystemOf O x → Dim p (S.CocycleValueSpan O x) ∧ ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, S.CocycleValueSpan O x ζ = S'.CocycleValueSpan O x ζ) → ∃ θ, IsMarkedCurveIso S S' θ
def A1 (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (X : ClosedCurveField p) (M : IntermediateField (Qb p) X.Ω), (ProPGrothendieck.Ge M →* Y.Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (X : ClosedCurveField p) M h, IsCompleteCurveProPGroup p h → R p Y X M h
def T0 : Prop := A1 fun p _ Y X M h => ∃ (S : NodalCurveWithGroup p Y.Q Y.g) (i : X.Ω ≃ₐ[Qb p] S.X.Ω), S.k = 0 ∧ (∀ x, i x ∈ S.M 0 ↔ x ∈ M) ∧ ∀ (u : ProPGrothendieck.Ge M) (s : S.X.Au), (∀ x, s (i x) = i (u.1 x)) → S.π 0 s = h u
def T1 : Prop := A1 fun _ _ Y X M h => ∃ (Z : Ac Y) (B : Set X.Ω) (π : X.PointwiseFixingSubgroup B →* Z.E), B.Finite ∧ Z.IsExactOpenImage ∧ Z.ExistsTowerActedOn ⊤ ∧ Function.Surjective π ∧ (∀ s, Z.pr (π s) = X.res s ∧ ∀ x, s.1 x ∈ M ↔ x ∈ M) ∧
  (∀ U : Subgroup Z.E, IsOpen (U : Set Z.E) ↔ ∃ C : Set X.Ω, C.Finite ∧ ∀ s : X.PointwiseFixingSubgroup B, s.1 ∈ X.PointwiseFixingSubgroup C → π s ∈ U) ∧ ∀ s (u v : ProPGrothendieck.Ge M), (∀ x, v.1 (s.1 x) = s.1 (u.1 x)) → h v = Z.κ (π s) (h u)
def OfL : Prop := (I1 → I2 → T2) ∧ (T0 → T1 → T2 → GeometricIsomorphismCriterion)
end ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
