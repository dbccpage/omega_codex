import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Main

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)
def aLV : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ), FreeLevelProPQuotients p P Q F r
def allGaloisProSigmaFreeSolutionOfFamily : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ), ProSigmaFreeGroups.GaloisProSigmaFreeSolutionOfFamily p P k Q r
def allProSigmaFreeSolutionUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ), ProSigmaFreeGroups.ProSigmaFreeSolutionUnique p P k Q r
def aGK : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ), ProSigmaFreeGroups.ProSigmaFreeQuotientCusps p P Q r
def allProSigmaFreeFamilyExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ)
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProSigmaFreeGroups.ProSigmaFreeFamilyExists p P k Q r K
def allProSigmaFreeProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ)
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], FreeTowerSolutionExists p k F r K
def MaximalTowerBranchPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ) (T : BranchedGaloisCover k F),
  Fr p F r → Nonempty (k →+* Qb p) → Max T r → ∃ (n : ℕ) (S : Finset (Place k (fx k T.af ⊤))), IsFunctionFieldOfGenus k (fx k T.af ⊤) n ∧ S.Nonempty ∧ 2 * n + S.card = r + 1 ∧
    ∀ (O : Place k T.KK) (W : Place k (fx k T.af ⊤)), (∀ z, z ∈ W.1 ↔ (z : T.KK) ∈ O.1) → (W ∈ S ↔ ∃ d, d ≠ 1 ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O)
def GaloisOfSmallEulerCharacteristic : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M B : Type) [Field M] [Field B] [Algebra k M] [Algebra k B]
  [Algebra M B] [IsScalarTower k M B] [FiniteDimensional M B] (g n m c : ℕ) (S : Finset (Place k M)) (S' : Finset (Place k B)), IsFunctionFieldOfGenus k M g → IsFunctionFieldOfGenus k B n →
  0 < c → c + 2 ≤ 2 * g + S.card → 2 * n + S'.card ≤ m * c + 2 → (∀ (O : Place k B), ∀ W ∈ S, O.1.comap (algebraMap M B) = W.1 → O ∈ S') →
  m ≤ Nat.card (B ≃ₐ[M] B) → Nat.card (B ≃ₐ[M] B) = m ∧ IsGalois M B ∧
    ∀ (O : Place k B) (s : B ≃ₐ[M] B), (∀ z, z ∈ O.1 ↔ s z ∈ O.1) → s = 1 ∨ ∃ W ∈ S, O.1.comap (algebraMap M B) = W.1
def PlacesOverCuspsAreCusps : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (F0 : Type) [Group F0] [TopologicalSpace F0] [IsTopologicalGroup F0] [CompactSpace F0] [T2Space F0] [TotallyDisconnectedSpace F0]
  (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (V : Type) [Group V] (q0 : V →* F0) (q : V →* F) (U0 : BranchedGaloisCover k F0) (U : BranchedGaloisCover k F) (j : U0.KK →ₐ[k] U.KK), IsOpen (q0.range : Set F0) → Function.Surjective q →
  (∀ v z, j (U0.af (q0 v) z) = U.af (q v) (j z)) → ∀ (O0 : Place k U0.KK) (O : Place k U.KK) (d : F0), (∀ z, z ∈ O0.1 ↔ j z ∈ O.1) → ¬ IsOfFinOrder d →
  ProfiniteSurfaceGroupLocal.MapsPlaceTo U0.af d O0 O0 → ∃ f, f ≠ 1 ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo U.af f O O
def FeP (P : Set ℕ) {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} (a : Fin r → Q) : Prop := ∀ (G : Type) [Group G] [Finite G],
  (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) → ∀ α : Fin r → G, ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α
def OpenCurveProPFree : Prop := ACv fun K Ω _ _ _ _ _ L C => ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (n r : ℕ) (S : Finset (Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L))),
  Nonempty (algebraicClosure K Ω →+* Qb p) → IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) n → (∀ V, V ∈ S ↔ V.1.comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L) ∈ C) → S.Nonempty →
  2 * n + S.card = r + 1 → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
    (a : Fin r → G) (h : Ge L →* G), FeP P a ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = NuS L C P
def FreeQuotientExamplesNumberField : Prop := ∀ (P : Set ℕ) (r : ℕ), 2 ≤ r → ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
  (L M : IntermediateField K Ω) (C : Set (ValuationSubring L)) (D : Set (ValuationSubring M)) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
  (_ : T2Space Q) (a : Fin r → Q) (h : Ge L →* Q) (i : Ge M →* Q), (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ Cv L C ∧ FeS P a ∧ Continuous h ∧
    Function.Surjective h ∧ NuS L C P ≤ h.ker ∧ (h.ker.map (Ge L).subtype).Normal ∧ M < L ∧ Cv M D ∧ i.ker = NuS M D P ∧
    ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
def CurveGroupExtensionExampleExists (S : ∀ (_ : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q], Prop) : Prop := ∀ P : Set ℕ, ∃ (K Ω Q E : Type) (_ : Field K) (_ : NumberField K)
  (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q)
  (_ : TotallyDisconnectedSpace Q) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (j : Q →* E)
  (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)), S P Q ∧ (∀ (U : OpenNormalSubgroup Q) q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) ∧
    Continuous j ∧ Function.Injective j ∧ π.ker = j.range ∧ ∃ (M : IntermediateField K Ω) (D : _) (i : (Ω ≃ₐ[M] Ω) →* E), Cv M D ∧ Continuous i ∧
      Function.Surjective i ∧ (∀ s c, (π (i s) c : Ω) = s c) ∧ i.ker = (NuS M D P).map (Ge M).subtype
def SurfaceGroupExtensionExamples : Prop := ∀ g : ℕ, 2 ≤ g → CurveGroupExtensionExampleExists fun P Q _ _ => ∃ a b : Fin g → Q, SfS P a b
def FreeGroupExtensionExamples : Prop := ∀ r : ℕ, 2 ≤ r → CurveGroupExtensionExampleExists fun P Q _ _ => ∃ a : Fin r → Q, FeS P a
def MarkedCurvesOverNumberFieldsExist : Prop := ∀ g : ℕ, ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
  (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω)) (L : IntermediateField K Ω) (C : Set (ValuationSubring L)),
  Cv L C ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) g ∧ ∃ V, IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) ∈ C
end ProPGrothendieck.ProSigmaFreeGroups
