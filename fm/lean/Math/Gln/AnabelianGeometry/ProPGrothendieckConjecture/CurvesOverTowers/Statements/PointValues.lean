import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.SheetsWithZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) (B : Subgroup (padicAbsGaloisGroup p))
def InducedAutomorphisms (S : Set X.Ω) : Set (MulAut Q) := {κ | ∃ s ∈ X.PointwiseFixingSubgroup S, X.res s ∈ B ∧ A.IsCompatibleAutomorphismPair s κ}
def HasInfiniteOuterImage₃ : Prop := ∀ S : Set X.Ω, S.Finite → ∃ κ ∈ InducedAutomorphisms A B S, κ ∉ MulAut.conj.range
def KeepsPowerLines (y : Q) : Prop := ∀ (O : OpenSubgroup Q) k, SubgroupLayerCondition O.toSubgroup → y ^ k ∈ O → ∃ S : Set X.Ω, S.Finite ∧ ∀ κ ∈ InducedAutomorphisms A B S, IsProportionalOnHoms p O.toSubgroup (κ (y ^ k)) (y ^ k)
def KeepsNoFunctionalLine (O : Subgroup Q) (N : Set (MulAut Q)) (ψ : Q → ℂ_[p]) : Prop := ∀ f : (Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ c, CharacterCochainCondition O ψ c → f c = 0) →
  (∀ n ∈ N, HyperbolicCurves.IsTrivialOnHoms p O n → ∃ μ, ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → f (c ∘ n) = μ * f c) → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → f c = 0
def IsProPGroupOfCompletion (D : CurveWithCusps X) : Prop := A.IsProPGroupOfCurve₂ ∧ (∀ V, ¬ A.IsCuspPlace V) ∧ A.J = D.J
def HasInfiniteImageOnAllLevels (D : CurveWithCusps X) : Prop := ∀ D' : CurveWithCusps X, D'.J ≤ D.J → ∃ (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q), IsProPGroupOfCompletion A D' ∧ HasInfiniteOuterImage₃ A B
end
def ForallCompletedLevels (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p), Cu X Y.Q → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q), A.IsProPGroupOfCurve₂ → (∀ V, ¬ A.IsCuspPlace V) → T p X Y A
def InfiniteImageCovering : Prop := ForallCurvesWithCusps fun _ _ _ D => D.IsHyperbolic₂ → ∀ n B, Birational₂.IsSubnormalUpToFiniteIndex n B → B ≠ ⊥ → ∃ D₁, D.IsCoveringWithSameCusps D₁ ∧ HasInfiniteImageOnAllLevels B D₁
def FillingOneCusp : Prop := ForallCurvesWithCusps fun _ _ X D => D.C4 → ∀ V, ∃ D' : CurveWithCusps X, D'.J = D.J ∧ D'.IsHyperbolic₂ ∧ ∀ W, W ∈ D'.C ↔ W ∈ D.C ∧ ∀ s ∈ D.J, s • V ≠ W
def BigLayersCofinal : Prop := ForallCompletedLevels fun p _ X Y A => ∀ n B (S : Set X.Ω) (U : OpenSubgroup Y.Q), Birational₂.IsSubnormalUpToFiniteIndex n B → HasInfiniteOuterImage₃ A B → S.Finite → ∃ O ≤ U, SubgroupLayerCondition O.toSubgroup ∧ ∀ h x r i (e : Fin r → Ix h), Y.IsSurfaceSystemOf O x → EnumeratesComplementOfPair₂ i e →
  ∃ ζ, HyperbolicCurves.Tr ζ ∧ HasBigImageAt (p := p) O.toSubgroup x i e (InducedAutomorphisms A B S) ζ
def OpenPartsConjugateCharacters : Prop := ForallCompletedLevels fun p _ X Y A => ∃ S₀ : Set X.Ω, S₀.Finite ∧ ∀ (B : Subgroup _) O h x r i (e : Fin r → Ix h) ζ (S : Set X.Ω) j, IsClosed (B : Set (padicAbsGaloisGroup p)) → Y.IsSurfaceSystemOf O x → SubgroupLayerCondition O → EnumeratesComplementOfPair₂ i e → HyperbolicCurves.Tr ζ → HasBigImageAt (p := p) O x i e (InducedAutomorphisms A B S₀) ζ →
  S.Finite → ¬ p ∣ j → KeepsNoFunctionalLine O (InducedAutomorphisms A B S) (ζ.1 ^ j)
def FinitelyManyWalls₂ : Prop := AT' fun p _ X Y A O h x => ∀ B S₀ r i (e : Fin r → Ix h) ψ (y : ℕ → Y.Q), EnumeratesComplementOfPair₂ i e → HasBigImageAt (p := p) O x i e (InducedAutomorphisms A B S₀) ψ →
  (∀ ζ (S : Set X.Ω), HyperbolicCurves.Tr ζ → HasBigImageAt (p := p) O x i e (InducedAutomorphisms A B S₀) ζ → S.Finite → KeepsNoFunctionalLine O (InducedAutomorphisms A B S) ζ.1) → (∀ k, IsSeenByHom p O (y k) ∧ KeepsPowerLines A B (y k)) → ∃ k m, k ≠ m ∧ IsProportionalOnHoms p O (y k) (y m)
def KeptPowerLinesTrivial : Prop := ForallCompletedLevels fun _ _ _ _ A => ∀ y, KeepsPowerLines A ⊤ y → y = 1
def KeptPowerLinesTrivialSubnormal : Prop := ForallCompletedLevels fun _ _ _ _ A => ∀ n B y, Birational₂.IsSubnormalUpToFiniteIndex n B → HasInfiniteOuterImage₃ A B → KeepsPowerLines A B y → y = 1
def CuspResiduesMatched : Prop := ForallCurvePairsWithGraphs fun p _ _ X' A A' _ R => HasInfiniteImageOnAllLevels (R.map (X'.res.comp (MonoidHom.snd _ _))) A' → A.C4 → ∀ V ∈ A.C, ∃ V' ∈ A'.C, ∀ e e', A.IsPadicClass p e → A'.IsPadicClass p e' → MatchAlongGraph A R e e' → (A.Z0 V e ↔ A'.Z0 V' e')
def PointValueNonzeroOnFaithfulPart : Prop := AT' fun p _ X _ A O _ _ => ∀ (D D₂ : CurveWithCusps X) (ζ : CharacterSpace₂ p O) t V ρ b, A.J = D.J → D.IsCoveringWithSameCusps D₂ → HyperbolicCurves.Tr ζ → (∃ u ∈ O, ζ.1 u ≠ 1) → (∀ s, s ∈ D₂.J ↔ s ∈ A.LayerAutomorphismSet O ∧ ζ.1 (A.π s) = 1) → D.IsDiscSheet₂ t V ρ b →
  ∃ (j k : ℕ) (e : Fin k → X.Au → ℤ_[p]) (a w : Fin k → ℂ_[p]) (c : _), ¬ p ∣ j ∧ NodalCurveWithGroup.IsCharacterCocyclePair O (ζ.1 ^ j) c ∧ (∀ s ∈ D₂.J, c (A.π s) = ∑ i, w i * zC p (e i s)) ∧ (∀ i, D₂.HasValueAtPlace₅ t V (e i) (a i)) ∧ ∑ i, w i * a i ≠ 0
def OfG : Prop := BigLayersCofinal ∧ OpenPartsConjugateCharacters ∧ FinitelyManyWalls₂ ∧ KeptPowerLinesTrivial ∧ (BigLayersCofinal → OpenPartsConjugateCharacters → FinitelyManyWalls₂ → KeptPowerLinesTrivial → KeptPowerLinesTrivialSubnormal) ∧ (LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetWeierstrassFactorization ∧ L1 ∧ L2 → InfiniteImageCovering ∧ FillingOneCusp ∧ (LocalExpansionComparison → PointValueNonzeroOnFaithfulPart) ∧ (TransportAlongGraphCoverings → (KeptPowerLinesTrivialSubnormal → CuspResiduesMatched) ∧ (InfiniteImageCovering → CuspResiduesMatched → CuspsPreserved₂)) ∧ (InfiniteImageCovering → FillingOneCusp → BigLayersCofinal → OpenPartsConjugateCharacters → PointValueNonzeroOnFaithfulPart → PointValuesInfiniteOrbits))
end ProPGrothendieck.CurvesOverTowers
