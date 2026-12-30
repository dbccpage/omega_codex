import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Main

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def Mea (T : BranchedGaloisCover (Qb p) G) {X : Base p} (A : Arith X) (q : X.F →* G) : Prop := IsOddProPSurfaceGroup p X.α X.β ∧ UniformWeights.HasHodgeTateMetabelianJets p X.ρ ∧ Continuous q ∧
  Function.Surjective q ∧ q.ker ≤ D2 ⊤ ∧ ∃ (U : BranchedGaloisCover (Qb p) X.F) (i : T.KK →ₐ[Qb p] U.KK) (r : A.G1 →* RingAut U.KK), U.IsFreeOnPlacesWithGenus X.g ∧
    (∀ v z, i (T.af (q v) z) = U.af v (i z)) ∧ (∀ y, y ∈ Set.range i ↔ ∀ v ∈ q.ker, U.af v y = y) ∧ IsContinuousActionFixing p U A.ρ1 r ∅
variable (G)
def MetabelianTowerHasArithmeticModel : Prop := ∀ T : BranchedGaloisCover (Qb p) G, IsMetabelianTower p T ⊤ → ∃ (X : Base p) (A : Arith X) (q : X.F →* G), Mea p T A q
def WeightOneNotionsAgree : Prop := ∀ (T : BranchedGaloisCover (Qb p) G) (X : Base p) (A : Arith X) (q : X.F →* G), Mea p T A q →
  (∀ w : G → ℂ_[p], (w ∘ q ∈ ClosedSurfaceTowers.CrossedProductTowers.SurfaceWeightOneHoms A ⊤ → HasWeightOneOn p T ⊤ w) ∧ (T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) → HasWeightOneOn p T ⊤ w → w ∘ q ∈ ClosedSurfaceTowers.CrossedProductTowers.SurfaceWeightOneHoms A ⊤)) ∧
  ∀ R : TowerInAlgebraicClosure₂ T, FunctionFieldAdelesRiemannRoch.gen (Qb p) R.M = X.g ∧ ∀ (h : ℕ) (ab : G → Fin h → ℤ_[p]) (c : Fin h → ℂ_[p]), (∀ i, IsHom p ⊤ fun v => ab v i) →
    (fun v => form c (ab (q v))) ∈ ClosedSurfaceTowers.CrossedProductTowers.SurfaceWeightOneHoms A ⊤ → IsWeightOneUnramifiedHom p ∅ c (ab ∘ R.π)
def SpanningFamilyFormsRankBound : Prop := ∀ (X : Base p) (A : Arith X) (q : X.F →* G) (h m : ℕ) (ab : G → Fin h → ℤ_[p]) (c : Fin m → Fin h → ℂ_[p])
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  (π : GaM M → G) (g : Fin m → M), p ≠ 2 → ClosedSurfaceTowers.Spn A ⊤ (fun j v => form (c j) (ab (q v))) → Function.Surjective π →
  (∀ j, (∃ S, IsWeightOneUnramifiedHom p S (c j) (ab ∘ π)) ∧ HasAssociatedForm p (c j) (ab ∘ π) (g j)) → X.g ≤ Module.finrank (Qb p) (Submodule.span (Qb p) (Set.range g))
def SR : Prop := ∀ (T T' : BranchedGaloisCover (Qb p) G) (X : Base p) (A : Arith X) (q : X.F →* G) (R : TowerInAlgebraicClosure₂ T), Mea p T' A q → T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p) →
  ∃ (Φ : RingAut (AlgebraicClosure R.M) → X.F) (B : Finset (AlgebraicClosure R.M)), Src p A Φ B ∧ ∀ γ : GaM R.M, q (Φ γ.toRingEquiv) = R.π γ
def WeightOnePassesToSource : Prop := ProP p G → ∀ (T T' : BranchedGaloisCover (Qb p) G) (R : TowerInAlgebraicClosure₂ T) (h : ℕ) (ab : G → Fin h → ℤ_[p]) (c : Fin h → ℂ_[p]), T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p) →
  (∀ i, IsHom p ⊤ fun v => ab v i) → HasWeightOneOn p T' ⊤ (fun v => form c (ab v)) → ∃ S, IsWeightOneUnramifiedHom p S c (ab ∘ R.π)
end
def aBS : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (ι : k →+* Qb p) (T T' : BranchedGaloisCover k G) (U U' : BranchedGaloisCover (Qb p) G) J J',
  FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c))) → T.Ext ι U J → T'.Ext ι U' J' →
  T.SmallAutomorphismsLiftToTowers p T' K (Tr p) → U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] (Tr p)
def towerGroupProPFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (T : BranchedGaloisCover k G) (N : Subgroup G), IsMetabelianTower p T N → p ≠ 2 ∧ ProP p G ∧ (∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) ∧
    ∀ N', N ≤ N' → IsMetabelianTower p T N'
def SourceTargetTowersExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L L' : IntermediateField K Ω) C
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (N : Subgroup (Ge L')) (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E)
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
    p ≠ 2 → Cv L C → Cv L' ∅ → (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L' ∅ p) → Continuous j → Function.Surjective j →
    j.ker = (ClosedCommutatorInCompleteCurve p (ClosedCommutatorInCompleteCurve p N)).map (Ge L').subtype → Continuous φ → Function.Surjective φ → (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) →
    (∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) → Nonempty (algebraicClosure K Ω →+* Qb p) →
    (Ge L').map j = (Ge L).map φ ∧ CompactSpace ((Ge L).map φ) ∧ TotallyDisconnectedSpace ((Ge L).map φ) ∧
    ∃ T e T' e', hmR φ ((Ge L).map φ) T e ∧ hmR j ((Ge L).map φ) T' e' ∧ T.SmallAutomorphismsLiftToTowers p T' K (Tr p) ∧
      IsMetabelianTower p T' (((N.map (Ge L').subtype).map j).subgroupOf _) ∧ (fx _ T.af ⊤).map e = CurvesBelowTowersStatements.GeometricFunctionField L ∧ (fx _ T'.af ⊤).map e' = CurvesBelowTowersStatements.GeometricFunctionField L'
def Mem : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 →
  (¬ AW fun p _ K _ _ _ _ _ _ _ _ N _ _ => p = q → N = ⊤ → IsSubPadic p K → ∀ [Algebra ℚ_[p] K], FiniteDimensional ℚ_[p] K → False) ∧
  ¬ AW fun p _ K _ _ _ _ _ _ L' _ N _ _ => p = q → IsSubPadic p K → IsClosed (N : Set (Ge L')) → (N.map (Ge L').subtype).Normal →
    MaxProPUnramifiedKernel L' ∅ p ≤ N → N = ClosedCommutatorInCompleteCurve p ⊤ → False
def metabelianPropertyAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], ProfiniteGroupLemma p
def allCocycleModuloGivesClass : Prop := ∀ (p : ℕ) [Fact p.Prime], CocycleModuloGivesClass p
def allMetabelianClasses : Prop := ∀ (p : ℕ) [Fact p.Prime], HodgeTateMetabelianFormsLemma p
def padicFunctionFieldFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], PointsAndDerivationsExist p M
def aFE : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], WeightOneHomHasAssociatedForm p M
def padicFunctionFieldSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M'] [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'], FunctionFieldMapCompatibility p M M'
def aFF : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M'] [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'], CanonicalFormsFieldLemma p M M'
def compactGroupFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], MetabelianTowerHasArithmeticModel p G
def compactGroupSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], WeightOneNotionsAgree p G
def compactGroupThirdProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], SpanningFamilyFormsRankBound p G
def compactGroupFourthProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], SR p G
def compactGroupFifthProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], WeightOnePassesToSource p G
def aRG : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], WeightOneFormsGiveRegularForms p G
def compactGroupSixthProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], IdentityMapExists p G
def compactGroupSeventhProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], IdentityMapUnique p G
def compactGroupEighthProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], IdentityMapOnLevels p G
def aTW : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], TowerTransportOfStructure p G
def closedFieldGroupFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], MetabelianUniqueness p k G
def twoClosedFieldsFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], MetabelianTowerConstantExtension p k k' G
def twoClosedFieldsSecondProperty : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], SpecialisationLemma k k' G
def closedFieldGroupSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], SubPAdicReduction p k G K
def closedFieldGroupThirdProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], MetabelianExistence p k G K
end ProPGrothendieck.MetabelianQuotients
