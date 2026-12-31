import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open scoped Pointwise Classical
abbrev ContinuousPadicCharacter (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] : Type := {l : Q →* Multiplicative ℤ_[p] // Continuous l}
def KillingCharactersRankLeOne (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (D : Set Q) : Prop :=
  ∀ l m : ContinuousPadicCharacter p Q, (∀ d ∈ D, l.1 d = 1 ∧ m.1 d = 1) → ∃ u v : ℤ_[p], (u ≠ 0 ∨ v ≠ 0) ∧ ∀ q, u * (l.1 q).toAdd + v * (m.1 q).toAdd = 0
def ForAllDoubleCoverTowers (S : ∀ (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q), T.KK → MulAut Q → Prop) : Prop := ForallBranchedGaloisCover fun k Q _ _ _ _ _ _ T =>
  ∀ (p : ℕ) [Fact p.Prime] x ι κ, p ≠ 2 → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∀ (O : Place k T.KK) d (l : ContinuousPadicCharacter p Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → l.1 d = 1) →
    x ∈ fx k T.af ⊤ → relfinrank k⟮x⟯ (fx k T.af ⊤) = 2 → T.LiesOverWithActionFixing id ι κ {x} → (∃ y ∈ fx k T.af ⊤, ι y ≠ y) → S p k Q T x κ
def InvolutionInvertsCharacters : Prop := ForAllDoubleCoverTowers fun p _ _ Q _ _ _ _ _ _ _ κ => ∀ (l : ContinuousPadicCharacter p Q) q, l.1 (κ q) = (l.1 q)⁻¹
def OneVanishingCycle : Prop := ForAllDoubleCoverTowers fun p _ k _ _ _ _ _ _ T x _ => ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] O (π : k → k₀) B R, IsResidueMap₂ O π → IsUnramifiedOutside₄ x B → ExactlyTwoPointsMeet O π B → LiesOverGaussPoint O x R → KillingCharactersRankLeOne p {d | PreservesValuationSubring₃ (T.af d) R}
def GaussPointInertiaCentralises : Prop := ForallBranchedGaloisCover fun k _ _ _ _ _ _ _ T => ∀ x : fx k T.af ⊤, (∀ B, IsUnramifiedOutside₄ x B → (∀ (P : Place k T.KK) d, ∀ a ∉ B, P.1.valuation (x.1 - algebraMap k _ a) < 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d P P → d = 1) → IsUnramifiedOutside₄ x.1 B) ∧
  ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] O (π : k → k₀), IsResidueMap₂ O π → (Transcendental k x.1 → ∃ R, LiesOverGaussPoint O x.1 R) ∧ ∀ R σ τ κ (F : Subfield T.KK), LiesOverGaussPoint O x.1 R → T.LiesOverWithActionFixing σ τ κ ∅ →
    Algebra.IsAlgebraic F T.KK → (∀ z ∈ F, z ∈ fx k T.af ⊤ ∧ τ z = z) → (∀ z ∈ fx k T.af ⊤, z ∈ R → R.valuation (τ z - z) < 1) → ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → κ d = q * d * q⁻¹
def LoopCyclotomicPower : Prop := ForallBranchedGaloisCover fun k Q _ _ _ _ _ _ T => ∀ (p : ℕ) [Fact p.Prime] g P (u : Multiplicative ℤ_[p] →* Q) (σ : k ≃+* k) τ κ, Continuous u → IsRamifiedOnlyAtPuncture T g (u (.ofAdd 1)) P → T.LiesOverWithActionFixing σ τ κ ∅ →
  ∃ q, κ (u (.ofAdd 1)) = q * u (.ofAdd (cyclotomicCharacter k p σ : ℤ_[p]ˣ)) * q⁻¹
def FreeRankTwoCompactGroupProperty : Prop := SurfaceGroupOuterActions.K.E.A2 fun p _ Q _ _ _ a b _ => ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (κ : G →* MulAut Q) (e : Fin (2 * 1 + 1) → G) (ε : _ → ℤˣ),
  (Continuous fun z : G × Q => κ z.1 z.2) → (∀ s (l m : ContinuousPadicCharacter p Q), om p (κ s ∘ a) (κ s ∘ b) l.1 m.1 = om p a b l.1 m.1) → ∏ i, ε i = -1 → (∀ (l : ContinuousPadicCharacter p Q) q, l.1 (κ (List.ofFn e).prod q) = l.1 q) →
  (∀ i, ∃ D, KillingCharactersRankLeOne p D ∧ ∀ l : ContinuousPadicCharacter p Q, ∀ d ∈ D, l.1 (κ (e i) d) = l.1 d ^ (ε i : ℤ)) → SurfaceGroupOuterActions.K.E.HasOpenImageGenusOne p a b (Set.range κ)
def LineFamilyOpenImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) t, p ≠ 2 → Transcendental (Qb p) t → ∃ (Q E : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q)
  (_ : TotallyDisconnectedSpace Q) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (a b : Fin 1 → Q) (u : Multiplicative ℤ_[p] →* Q) (j : Q →* E) (κ : E →* MulAut Q)
  (π : E →* X.Au), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ SurfaceActionLimitTower.F2 p a b ∧ Continuous u ∧ u (.ofAdd 1) = rel a b ∧ Continuous j ∧ Function.Injective j ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
  (∀ z, IsOpen {e | π e z = z}) ∧ π.ker = j.range ∧ π.range = X.PointwiseFixingSubgroup {t} ∧ (∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (cyclotomicCharacter X.Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹) ∧
  SurfaceGroupOuterActions.K.E.HasOpenImageGenusOne p a b (κ '' {e | X.res (π e) = 1}) ∧
  ∀ V ∈ X.PP t (Set.range fun i : Fin (2 * 1) => ((i : ℕ) + 1 : Qb p))ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ κ e = 1
end ProPGrothendieck.SurfaceActionWeightCriterion
