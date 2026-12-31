import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Statement

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open scoped Pointwise Classical
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (T : BranchedGaloisCover k Q)
def IsRamifiedOnlyAtMarks {I : Type} (x : I → Q) (P : I → Place k T.KK) : Prop := (∀ c d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d (P c) (P c) ↔ d ∈ Cyc (x c)) ∧ ∀ (O : Place k T.KK) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ c f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f (P c) O
def MovesPlaceAs (τ : RingAut T.KK) (w : Q) (P : Place k T.KK) : Prop := ∀ z, T.af w⁻¹ (τ z) ∈ P.1 ↔ z ∈ P.1
end
def ForallExtensionOverCurve (T : ℕ → ℕ → ℕ → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g n : ℕ) (a b : Fin g → Q) (x : Fin (n + 1) → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q),
    p ≠ 2 → ProPGrothendieck.Cv F D → MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    (∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c ∧ ∀ e, ∃ q, e * j (x c) * e⁻¹ = j (q * u c (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) →
    T p g n (MarkedSurfaceGroups.MovesEnough p a b x {k | ∃ e, π e ∈ ProPGrothendieck.Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹})
def CurvesToAllDimensions : Prop := ForallExtensionOverCurve fun p g n s => s → ∀ [Fact p.Prime] (d : ℕ), 1 ≤ d → ¬ MarkedSurfaceGroups.ForallMarkedProPExtension p ℚ_[p] fun _ _ _ _ _ _ _ _ _ _ _ _ _ g' n' t _ s _ => g' = g → n' = n → t = d → ¬ s
def MultiplyPuncturedCurveTower : Prop := ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] g (V₀ : Place k L), p ≠ 2 → Nonempty (k →+* Qb p) → 1 ≤ g → IsFunctionFieldOfGenus k L g →
  ∃ (R : Type) (_ : Group R) (_ : TopologicalSpace R) (_ : IsTopologicalGroup R) (_ : CompactSpace R) (_ : T2Space R) (_ : TotallyDisconnectedSpace R) (T' : BranchedGaloisCover k R) (μ : L ≃ₐ[k] fx k T'.af ⊤), ProP p R ∧ Kx T' ∧
    ∀ (n : ℕ) (V : Fin (n + 1) → Place k L), V.Injective → V 0 = V₀ → ∃ (M : MarkedGroupWithDouble p) (e : n = M.n) (T : BranchedGaloisCover k M.Q) (P : _) (q : M.Q →* R) (i : T'.KK →ₐ[k] T.KK) (P' : Place k T'.KK), M.g = g ∧ Kx T ∧ IsRamifiedOnlyAtMarks T M.x P ∧
      Continuous q ∧ MarkSys p (q ∘ M.a) (q ∘ M.b) ![q (M.x 0)] ∧ (∀ c ≠ 0, q (M.x c) = 1) ∧ IsRamifiedOnlyAtMarks T' ![q (M.x 0)] ![P'] ∧ (∀ d z, i (T'.af (q d) z) = T.af d (i z)) ∧ (fx k T'.af ⊤).map i = fx k T.af ⊤ ∧
      (∀ z, z ∈ i.range ↔ ∀ d ∈ q.ker, T.af d z = z) ∧ (∀ z, z ∈ P'.1 ↔ i z ∈ (P 0).1) ∧ ∀ c z, i (μ z) ∈ (P (e ▸ c)).1 ↔ z ∈ (V c).1
def MarkRaisedToCyclotomicPower : Prop := SurfaceActionWeightCriterion.ForallBranchedGaloisCover fun k Q _ _ _ _ _ _ T => ∀ (p : ℕ) [Fact p.Prime] P (u : Multiplicative ℤ_[p] →* Q) (σ : k ≃+* k) τ κ w, Continuous u → (∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d P P ↔ d ∈ Cyc (u (.ofAdd 1))) → T.LiesOverWithActionFixing σ τ κ ∅ →
  MovesPlaceAs T τ w P → κ (u (.ofAdd 1)) = w * u (.ofAdd (cyclotomicCharacter k p σ : ℤ_[p]ˣ)) * w⁻¹
def GoodReductionMoreBranchPoints : Prop := SurfaceActionWeightCriterion.ForallBranchedGaloisCover fun k _ _ _ _ _ _ _ T => ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] O (π : k → k₀) (x : fx k T.af ⊤) (B : Finset k), NodalCurveReduction.IsResidueMap₂ O π → IsUnramifiedOutside₄ x.1 B → (∀ b ∈ B, b ∈ O) → Set.InjOn π B →
  ∀ R d, LiesOverGaussPoint O x.1 R → SurfaceActionWeightCriterion.PreservesValuationSubring₃ (T.af d) R
def ForallAffineHyperellipticFamily (S : ∀ (p : ℕ) [Fact p.Prime] (X : SenTheoryCharts.ClosedCurveField p) (R : Type) [Group R] [TopologicalSpace R] (T : BranchedGaloisCover X.Ω R) (g : ℕ), (_ _ : Fin g → R) → X.Ω → Finset X.Ω → (_ _ : T.KK) → Place X.Ω T.KK → Prop) : Prop :=
  SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] (T : BranchedGaloisCover X.Ω R) g (a b : Fin g → R) z t B (x y : fx X.Ω T.af ⊤) P,
    Transcendental (Qb p) t → B = insert t (Finset.univ.image fun i : Fin (2 * g) => X.c ((i : ℕ) + 1)) → ProP p R → MarkSys p a b ![z] → Kx T → IsRamifiedOnlyAtMarks T ![z] ![P] → IsFunctionFieldOfGenus X.Ω (fx X.Ω T.af ⊤) g → x.1 ∉ P.1 → y ≠ 0 →
    y ^ 2 = ∏ b ∈ B, (x - algebraMap _ _ b) → X.Ω⟮x, y⟯ = ⊤ → Module.finrank X.Ω⟮x⟯ (fx X.Ω T.af ⊤) = 2 → IsUnramifiedOutside₄ x B → IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))) →
    (∀ (σ : X.Ω ≃+* X.Ω) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ θ : RingAut (fx X.Ω T.af ⊤), (∀ a, θ (algebraMap _ _ a) = algebraMap _ _ (σ a)) ∧ θ x = x ∧ θ y = (u : ℤ) • y) → S p X R T g a b t B x y P
def OpenImageOnBaseCoverings : Prop := ForallAffineHyperellipticFamily fun p _ X _ _ _ T _ a b t _ x y _ => ∀ S : Finset X.Ω, HasOpenSymplecticImage₂ p a b ![1] {k | ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ S), ∃ τ κ, T.LiesOverWithActionFixing s τ κ {x, y} ∧ k = κ}
def ExistsGeneralConstants : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t (C : Set X.Ω) (n : ℕ), Transcendental (Qb p) t → C.Countable → ∃ a : Fin n → ℚ_[p], ∀ c α, α = algebraMap _ X.Ω (a c) → ∃ k : Subfield X.Ω, t ∈ k ∧ C ⊆ k ∧
  (∀ d ≠ c, algebraMap _ _ (a d) ∈ k) ∧ (∀ z, IsAlgebraic k z → z ∈ k) ∧ Transcendental k α ∧ (∃ γ ∈ X.PointwiseFixingSubgroup (k ∪ X.ConstantField₃), ∀ r, r ^ 2 = α - t → γ r = -r) ∧
  ∀ φ : X.Ω ≃ₐ[k⟮α⟯] X.Ω, ∃ s : X.Ω ≃ₐ[k⟮α⟯] X.Ω, s '' X.ConstantField₃ = X.ConstantField₃ ∧ ∀ z, IsAlgebraic k⟮α⟯ z → s z = φ z
def PointPushAroundHandle : Prop := ForallAffineHyperellipticFamily fun p _ X R _ _ T _ _ _ t B x y _ => ∀ n : ℕ, ∃ a : Fin n → ℚ_[p], a.Injective ∧ (∀ c, algebraMap _ _ (a c) ∉ B) ∧ ∀ P : Fin (n + 1) → Place X.Ω T.KK, x ∉ (P 0).1 →
  (∀ c : Fin n, (P c.succ).1.valuation (x - algebraMap X.Ω _ (algebraMap _ _ (a c))) < 1) → ∀ c ≠ 0, ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∃ τ κ, ∃ w : _ → R, T.LiesOverWithActionFixing s τ κ {x, y} ∧ (∀ (l : ContinuousPadicCharacter p R) q, l.1 (κ q) = l.1 q) ∧
    (∀ d, MovesPlaceAs T τ (w d) (P d)) ∧ ∃ l : ContinuousPadicCharacter p R, ∀ d, l.1 (w d) = 1 ↔ d ≠ c
def ExistsMemberOverCurve : Prop := ∀ q r k : ℕ, q.Prime → q ≠ 2 → 1 ≤ r → ¬ ForallExtensionOverCurve fun p g n s => p = q → g = r → n = k → ¬ s
def OfM : Prop := (ExistsGeneralConstants → PointPushAroundHandle) ∧ (MultiplyPuncturedCurveTower → MarkRaisedToCyclotomicPower → GoodReductionMoreBranchPoints → OpenImageOnBaseCoverings → PointPushAroundHandle → ExistsMemberOverCurve) ∧ (DoubleExists → MultiplyPuncturedCurveTower) ∧ (CurvesToAllDimensions → ExistsMemberOverCurve → SurfaceActionLimitTower.PuncturedLineExamples → ExistsMemberAllMovingTypes)
end ProPGrothendieck.MarkedSurfaceGroups
