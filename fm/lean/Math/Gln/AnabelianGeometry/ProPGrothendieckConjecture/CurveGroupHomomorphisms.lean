import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] {k G Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k G) (V : Subgroup G)
def Quo (q : V →* Q) (T1 : BranchedGaloisCover k Q) (i : T1.KK →ₐ[k] T.KK) : Prop := (∀ v z, i (T1.af (q v) z) = T.af v (i z)) ∧
  ∀ y, y ∈ Set.range i ↔ ∀ v ∈ q.ker, T.af v y = y
def Lev : Prop := ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q)
  (_ : TotallyDisconnectedSpace Q) (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)) (q : V →* Q) (T1 : BranchedGaloisCover k Q) (i : T1.KK →ₐ[k] T.KK),
  IsOddProPSurfaceGroup p a b ∧ Continuous q ∧ Function.Surjective q ∧ T1.IsFreeOnPlacesWithGenus g ∧ Quo T V q T1 i ∧
    q.ker = (Subgroup.closure {v : V | ∃ O : Place k T.KK, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (v : G) O O}).topologicalClosure
def Cof : Prop := ∀ N : Subgroup G, IsOpen (N : Set G) → ∃ V ≤ N, IsOpen (V : Set G) ∧ V.Normal ∧ Lev p T V
end
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
def QuotientTowerExists : Prop := ∀ (T : BranchedGaloisCover k G) (V : Subgroup G) (q : V →* Q), IsOpen (V : Set G) → Continuous q → Function.Surjective q →
  ∃ T1 i, Quo T V q T1 i
def OpenSubgroupTowerLevels : Prop := ∀ (T : BranchedGaloisCover k G) (V : Subgroup G) (q : V →* Q) T1 i, IsOpen (V : Set G) → Continuous q → Function.Bijective q →
  Quo T V q T1 i → Cof p T → Cof p T1
def UniqueTowerMorphism₂ : Prop := IsOddProPSurfaceGroup p a b → Nonempty (k →+* Qb p) → ∀ (T1 : BranchedGaloisCover k Q) (T : BranchedGaloisCover k G) (V : Subgroup G) (r : V →* Q) (θ θ' : T1.KK →ₐ[k] T.KK),
  T1.IsFreeOnPlacesWithGenus g → IsOpen (V : Set G) → IsOpen (r.range : Set Q) →
  (∀ v z, θ (T1.af (r v) z) = T.af v (θ z) ∧ θ' (T1.af (r v) z) = T.af v (θ' z)) → θ = θ'
def UniqueTowerMorphism (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] : Prop := IsSubPadic p K → ∀ T T' : BranchedGaloisCover k G, Cof p T' →
  T.SmallAutomorphismsLiftToTowers p T' K (Tr p) → ∃! θ, T'.Mor T θ
def CurveTowerLevels : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C (h : Ge L →* G)
  [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)], Cv L C → IsStableUnramifiedProPQuotient L C p h → (∃ T e, Rep L h T e) ∧
  (p ≠ 2 → Nonempty (algebraicClosure K Ω →+* Qb p) → h.ker = MaxProPUnramifiedKernel L C p → (∃ x y : G, x * y ≠ y * x) → ∀ T e, Rep L h T e → Cof p T)
end ProPGrothendieck
