import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q F : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ}
variable {Q} in
def IsOddProSigmaSurfaceGroup (a b : Fin g → Q) : Prop := p ≠ 2 ∧ p ∈ P ∧ SfS P a b ∧ ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P
variable (a b : Fin g → Q)
def SurfaceLevelProPQuotients : Prop := IsOddProSigmaSurfaceGroup p P a b → ∀ (V : Subgroup Q) (q : V →* F), IsOpen (V : Set Q) → V.Normal → ProfiniteSurfaceGroupLocal.Up p V q →
  (∀ s : Q, (∀ u u' : V, (u' : Q) = s * u * s⁻¹ → q u' = q u) → s ∈ V) ∧ ∃ α β : Fin (V.index * (g - 1) + 1) → (⊤ : Subgroup F), IsOddProPSurfaceGroup p α β ∧
    ∀ (ψ : MulAut Q) (κ : MulAut F) u, Continuous ψ → (∀ v : V, ∃ v' : V, (v' : Q) = ψ v ∧ q v' = κ (q v)) → (ActsOnSecondHomologyBy p (tp a) (tp b) ψ u ↔ ActsOnSecondHomologyBy p α β κ u)
variable {k Q} in
def EverySurfaceLevelHasCurve (T : BranchedGaloisCover k Q) (g : ℕ) : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] (V : Subgroup Q) (q : V →* F) T1 i, IsOpen (V : Set Q) → V.Normal → ProfiniteSurfaceGroupLocal.Up p V q → Quo T V q T1 i →
  ∃ K1, T1.Sol (V.index * (g - 1) + 1) K1
def ProSigmaSurfaceSolutionUnique : Prop := IsOddProSigmaSurfaceGroup p P a b → Nonempty (k →+* Qb p) → ∀ (T : BranchedGaloisCover k Q) K1, T.Sol g K1 → EverySurfaceLevelHasCurve p T g ∧ ∀ K2, T.Sol g K2 → K1 = K2
def GaloisProSigmaSurfaceSolutionOfFamily : Prop := 2 ≤ g → ∀ (T : BranchedGaloisCover k Q) Y, T.Fam g Y → (∀ V, V.toSubgroup = ⊤ → IsFunctionFieldOfGenus k (Y V) g) → ∃ K1, T.Sol g K1
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
def ProSigmaSurfaceFamilyExists : Prop := IsOddProSigmaSurfaceGroup p P a b → IsSubPadic p K → ∀ T : BranchedGaloisCover k Q, T.SmallAutomorphismsLiftToTowers p T K (Tr p) → EverySurfaceLevelHasCurve p T g → ∃ Y, T.Fam g Y ∧ ∀ V, V.toSubgroup = ⊤ → IsFunctionFieldOfGenus k (Y V) g
def ProSigmaSurfaceLevelsHaveCurves : Prop := IsOddProSigmaSurfaceGroup p P a b → ∀ T : BranchedGaloisCover k Q, (IsSubPadic p K → T.SmallAutomorphismsLiftToTowers p T K (fun u κ => ActsOnSecondHomologyBy p (tp a) (tp b) κ u) → EverySurfaceLevelHasCurve p T g) ∧
  ∀ ι : k →+* Qb p, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c))) → T.SmallAutomorphismsLiftToTowers p T K (Tr p) →
    (T.Mvd p (tp a) (tp b) ι ↔ EverySurfaceLevelHasCurve p T g)
def B1 : Prop := ForallProSigmaSurfaceQuotients fun p _ P K Ω Q _ _ _ L _ _ g a b h => CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧ IsOddProSigmaSurfaceGroup p P a b ∧
  ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)], (∃ T e, Rep L h T e) ∧
    (Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → (T.IsFreeOnPlacesWithGenus g ↔ h.ker = NuS L ∅ P))
def B3 : Prop := ForallProSigmaSurfaceQuotients fun p _ P K Ω _ _ _ _ L _ _ g _ _ h => ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
  Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → (CoS L P h ↔ ∃ K1, T.Sol g K1)
def InertiaFixedRootHasValueBelow : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] (V : ValuationSubring Ω) (r : Ω) (n : ℕ),
  (∀ m : ℕ, m ≠ 0 → V.valuation m = 1) → n ≠ 0 → r ^ n ∈ Set.range (algebraMap F Ω) →
  (∀ s : Ω ≃ₐ[F] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → s r = r) → ∃ y, V.valuation r = V.valuation (algebraMap F Ω y)
def CuspInertiaPPartSurvives : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω]
  (C : Set (ValuationSubring L)), p ≠ 2 → IsSubPadic p K → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) →
  ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∈ C → ∀ t ∈ NuS L C {p}, (∀ x ∈ V, V.valuation (t.1 x - x) < 1) → ∀ (r : Ω) (e : ℕ), r ^ p ^ e ∈ L → t.1 r = r
end ProPGrothendieck.ProSigmaSurfaceGroups
