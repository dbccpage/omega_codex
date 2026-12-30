import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibreCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
structure ProPLevel (J : Set Q) where
  O : OpenNormalSubgroup Q
  Y : ClosedProPSurfaceGroup p
  q : O.toSubgroup →* Y.Q
  con : Continuous q
  sur : Function.Surjective q
  ker : q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' J)
variable {p} {J : Set Q} (l : ProPLevel p J) {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
def ProPLevel.In (c : Q → Q) (c' : l.Y.Q → l.Y.Q) : Prop := ∀ u v : l.O.toSubgroup, v.1 = c u → l.q v = c' (l.q u)
def ProPLevel.IsFaithfulLevel : Prop := ∀ d, l.In (MulAut.conj d) id → ∃ u : l.O.toSubgroup, u.1 = d ∧ l.q u = 1
def ProPLevel.ActsOnLevelTower (T : BranchedGaloisCover k l.Y.Q) (af : Q →* RingAut T.KK) : Prop := T.IsFreeOnPlacesWithGenus l.Y.g ∧ (∀ d c, af d (algebraMap k _ c) = algebraMap k _ c) ∧ ∀ u : l.O.toSubgroup, af u = T.af (l.q u)
def PlaceStabilizers (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (af : Q →* RingAut L) : Set (Set Q) := {H | ∃ O : Place k L, H = {d | ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O}}
def IsRamifiedOnlyOver {L : Type} [Field L] [Algebra k L] (af : Q →* RingAut L) (S : Finset (Place k L)) : Prop := ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O
variable (p) in
def TowerHasGroupType (P : Set ℕ) (T : BranchedGaloisCover k Q) : Prop := (∃ (g : ℕ) (a b : Fin g → Q), ProSigmaSurfaceGroups.IsOddProSigmaSurfaceGroup p P a b ∧ T.IsFreeOnPlacesWithGenus g) ∨ ∃ r, ProSigmaFreeGroups.IsFreeProSigmaOfRank p P Q r ∧ FreeGroupTowers.Max T r
variable (p) in
def DeepLevelsExist (T : BranchedGaloisCover k Q) : Prop := (∃ N : OpenNormalSubgroup Q, ∀ O ≤ N, ∃ l : ProPLevel p (⋃₀ PlaceStabilizers k T.af), l.O = O) ∧ ∀ l : ProPLevel p (⋃₀ PlaceStabilizers k T.af), ∃ T1 i, Quo T l.O.toSubgroup l.q T1 i ∧ T1.IsFreeOnPlacesWithGenus l.Y.g
variable {F E : Type} [Field F] [Algebra F k] [Group E] [TopologicalSpace E] (j : Q →* E) (π : E →* (k ≃ₐ[F] k)) (κ : E →* MulAut Q)
def IsGaloisExtensionBy : Prop := Continuous j ∧ Function.Injective j ∧ Continuous π ∧ IsOpen (π.range : Set (k ≃ₐ[F] k)) ∧ π.ker = j.range ∧ ∀ e q, j (κ e q) = e * j q * e⁻¹
def IsStableUnderAction (S : Set Q) : Prop := ∀ e, ∀ x ∈ S, κ e x ∈ S
def ProPLevel.ActsOnLevelTowerNearOne (T : BranchedGaloisCover k l.Y.Q) : Prop := T.IsFreeOnPlacesWithGenus l.Y.g ∧ ∀ B, ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ c, T.LiesOverWithActionFixing (π e) τ c B ∧ l.In (κ e) c
def IsSmoothSemilinearAction₂ {L : Type} [Field L] [Algebra k L] (Φ : E →* RingAut L) : Prop := (∀ e c, Φ e (algebraMap k L c) = algebraMap k L (π e c)) ∧ ∀ z, IsOpen {e | Φ e z = z}
variable {K κ₀ : Type} [Field K] [Field κ₀] [Algebra K κ₀] (I : Set (k ≃ₐ[F] k)) (A : (k ≃ₐ[F] k) → (κ₀ → κ₀) → Prop)
def Ce : Prop := ∀ s ∈ I, s ∈ π.range → ∃ e, π e = s ∧ κ e = 1
variable (K) in
def HoldsOverFiniteExtension (C : ∀ k₀ : IntermediateField K κ₀, ((κ₀ ≃ₐ[k₀] κ₀) → (Q → Q) → Prop) → Prop) : Prop := ∃ k₀ : IntermediateField K κ₀, FiniteDimensional K k₀ ∧ C k₀ fun σ c => ∃ e, A (π e) σ ∧ c = κ e
variable (p K) in
def Law : Prop := ∀ (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Y.Q →* E) (π : E →* (k ≃ₐ[F] k)) κ, IsGaloisExtensionBy j π κ → Ce π κ I →
  (HoldsOverFiniteExtension π κ K A fun _ => SurfaceActionLimitTower.IsCompleteCurveOuterAction p) → ∃ T : BranchedGaloisCover k Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B
end
def ForAllFieldsAndGroups (T : ∀ (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q],
    p ≠ 2 → Nonempty (k →+* Qb p) → T p k Q
def ForAllLevelExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (k Q F E : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Field F] [Algebra F k] [Group E] [TopologicalSpace E],
    (Q →* E) → (E →* (k ≃ₐ[F] k)) → (E →* MulAut Q) → Prop) : Prop := ForAllFieldsAndGroups fun p _ k Q _ _ _ _ _ _ => ∀ (F E : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j π κ, IsSubPadic p F → IsGaloisExtensionBy j π κ → T p k Q F E j π κ
def FX : Prop := ∀ (k L G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] [Group G] [Finite G] (af : G →* RingAut L) (h g : ℕ), Function.Injective af →
  (∀ d c, af d (algebraMap k L c) = algebraMap k L c) → IsFunctionFieldOfGenus k L h → IsFunctionFieldOfGenus k (fx k af ⊤) g → (∀ O : Place k L, ∃ u, ∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O ↔ d ∈ Subgroup.zpowers u) ∧
    (∀ d ≠ 1, {O : Place k L | ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O}.Finite) ∧ 2 * h + 2 * Nat.card G = 2 + Nat.card G * (2 * g) + ∑ᶠ d ≠ (1 : G), {O : Place k L | ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O}.ncard
def CyclicStabilizersFixedPointCount : Prop := ∀ (G X X' : Type) [Group G] [Finite G] (s : X → Subgroup G) (s' : X' → Subgroup G), (∀ x, IsCyclic (s x)) → (∀ x, IsCyclic (s' x)) → {x | s x ≠ ⊥}.Finite → {x | s' x ≠ ⊥}.Finite →
  (∀ U : Subgroup G, ∑ᶠ d ≠ (1 : U), {x | d.1 ∈ s x}.ncard = ∑ᶠ d ≠ (1 : U), {x | d.1 ∈ s' x}.ncard) → ∀ C ≠ ⊥, {x | s x = C}.ncard = {x | s' x = C}.ncard
def EqualGenusEqualRamification : Prop := ForAllFieldsAndGroups fun _ _ k Q _ _ _ _ _ _ => ∀ (k₀ L : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] [Field L] [Algebra k L] (T : BranchedGaloisCover k₀ Q) (af : Q →* RingAut L), ProfiniteSurfaceGroupLocal.Lin k af → Function.Injective af →
  (∀ (U : OpenSubgroup Q) n, IsFunctionFieldOfGenus k₀ (fx k₀ T.af U) n → IsFunctionFieldOfGenus k (fx k af U) n) → (∀ S₀, IsRamifiedOnlyOver (k := k₀) T.af S₀ → ∃ S, S.card = S₀.card ∧ IsRamifiedOnlyOver (k := k) af S) ∧ PlaceStabilizers k af = PlaceStabilizers k₀ T.af
def GenusReadInGroup : Prop := ForAllFieldsAndGroups fun p _ k Q _ _ _ _ _ _ => ∀ J (l : ProPLevel p J) (T : BranchedGaloisCover k l.Y.Q) af (U : Subgroup Q), l.ActsOnLevelTower T af → l.O.toSubgroup ≤ U → ∃ n, IsFunctionFieldOfGenus k (fx k af U) n ∧ ∃ x : Fin (2 * n) → U,
  ∀ v, ∃! m : U →* Multiplicative ℤ_[p], Continuous m ∧ (∀ u : U, af u = 1 → m u = 1) ∧ m ∘ x = v
def TowerConstantsTransfer : Prop := ForAllFieldsAndGroups fun p _ k Q _ _ _ _ _ _ => ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T₀ : BranchedGaloisCover k₀ Q), Nonempty (k₀ →+* Qb p) → DeepLevelsExist p T₀ → ∀ l : ProPLevel p (⋃₀ PlaceStabilizers k₀ T₀.af), l.IsFaithfulLevel ∧
  IsFunctionFieldOfGenus k₀ (fx k₀ T₀.af l.O.toSubgroup) l.Y.g ∧ ∀ (T : BranchedGaloisCover k l.Y.Q) af (U : Subgroup Q) n, l.ActsOnLevelTower T af → l.O.toSubgroup ≤ U → IsFunctionFieldOfGenus k₀ (fx k₀ T₀.af U) n → IsFunctionFieldOfGenus k (fx k af U) n
def F0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField K Ω) C (h : Ge M →* Q), p ≠ 2 → p ∈ P → Nonempty (algebraicClosure K Ω →+* Qb p) → Cv M C → Continuous h → Function.Surjective h → NuS M C P ≤ h.ker →
  ∀ T e, Rep M h T e → (∀ 𝓘, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h → TowerHasGroupType p P T ∧ 𝓘 = PlaceStabilizers (algebraicClosure K Ω) T.af) ∧
    ((h.ker.map (Ge M).subtype).Normal → TowerHasGroupType p P T → ∃ D, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P (PlaceStabilizers (algebraicClosure K Ω) T.af) M D h)
def TowerHasLevels : Prop := ForAllFieldsAndGroups fun p _ k Q _ _ _ _ _ _ => ∀ P (T : BranchedGaloisCover k Q), TowerHasGroupType p P T → DeepLevelsExist p T
def MapsBetweenLevels : Prop := ForAllLevelExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π κ => ∀ J (l l' : ProPLevel p J) T T' e, IsStableUnderAction κ J → IsStableUnderAction κ l.O → IsStableUnderAction κ l'.O → l'.O ≤ l.O → l.ActsOnLevelTowerNearOne π κ T → l'.ActsOnLevelTowerNearOne π κ T' →
  ∃! θ : T.KK →+* T'.KK, (∀ c, θ (algebraMap _ _ c) = algebraMap _ _ (π e c)) ∧ ∀ (u : l.O.toSubgroup) (v : l'.O.toSubgroup), v.1 = κ e u → ∀ z, θ (T.af (l.q u) z) = T'.af (l'.q v) (θ z)
def StableLevelSequenceStatement : Prop := ForAllLevelExtensions fun p _ k _ _ E _ _ _ _ _ _ _ _ _ j π κ => ∀ J (l : ℕ → ProPLevel p J) (T : ∀ n, BranchedGaloisCover k (l n).Y.Q), IsStableUnderAction κ J → (∀ n, IsStableUnderAction κ (l n).O ∧ (l (n + 1)).O ≤ (l n).O ∧ (l n).ActsOnLevelTowerNearOne π κ (T n)) →
  ∃ (Φ : ∀ n, E →* RingAut (T n).KK) (θ : ∀ n, (T n).KK →ₐ[k] (T (n + 1)).KK), ∀ n, IsSmoothSemilinearAction₂ π (Φ n) ∧ (l n).ActsOnLevelTower (T n) ((Φ n).comp j) ∧ ∀ e z, θ n (Φ n e z) = Φ (n + 1) e (θ n z)
def UnionOfFieldChain : Prop := ∀ (k E : Type) [Field k] [Group E] (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, Algebra k (L n)] (Φ : ∀ n, E →* RingAut (L n)) (θ : ∀ n, L n →ₐ[k] L (n + 1)),
  (∀ n e z, θ n (Φ n e z) = Φ (n + 1) e (θ n z)) → ∃ (N : Type) (_ : Field N) (_ : Algebra k N) (Ψ : E →* RingAut N) (i : ∀ n, L n →ₐ[k] N),
    (∀ n z, i (n + 1) (θ n z) = i n z ∧ ∀ e, i n (Φ n e z) = Ψ e (i n z)) ∧ ∀ y, ∃ n z, i n z = y
def LevelsBind : Prop := ForAllLevelExtensions fun p _ k Q _ E _ _ _ _ _ _ _ _ _ j π κ => ∀ P (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T₀ : BranchedGaloisCover k₀ Q), Nonempty (k₀ →+* Qb p) → TowerHasGroupType p P T₀ → IsStableUnderAction κ (⋃₀ PlaceStabilizers k₀ T₀.af) →
  (∀ l : ProPLevel p (⋃₀ PlaceStabilizers k₀ T₀.af), IsStableUnderAction κ l.O → ∃ T, l.ActsOnLevelTowerNearOne π κ T) → ∃ (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK), TowerHasGroupType p P T ∧ PlaceStabilizers k T.af = PlaceStabilizers k₀ T₀.af ∧ IsSmoothSemilinearAction₂ π Φ ∧ Φ.comp j = T.af
def TowerFixedField₂ : Prop := ForAllLevelExtensions fun p _ k Q _ E _ _ _ _ _ _ _ _ _ j π _ => Function.Surjective π → ∀ P (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK), TowerHasGroupType p P T → IsSmoothSemilinearAction₂ π Φ → Φ.comp j = T.af → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P (PlaceStabilizers k T.af) j π
def L2 : Prop := ForAllFieldsAndGroups fun p _ κ₀ Q _ _ _ _ _ _ => ∀ P (K : Type) [Field K] [Algebra K κ₀] [Algebra.IsAlgebraic K κ₀] (k₀ : IntermediateField K κ₀) 𝓘 (l : ProPLevel p (⋃₀ 𝓘)) (N : OpenNormalSubgroup Q) (R : (κ₀ → κ₀) → (Q → Q) → Prop),
  p ∈ P → IsSubPadic p K → FiniteDimensional K k₀ → (∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ N) → d ∈ l.O) → N ≤ l.O → (∀ c : MulAut Q, Continuous c → ∀ x ∈ N, c x ∈ N) → (SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 fun σ : κ₀ ≃ₐ[k₀] κ₀ => R σ) →
  ∃ k₁ : IntermediateField K κ₀, FiniteDimensional K k₁ ∧ SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : κ₀ ≃ₐ[k₁] κ₀) c' => ∃ c, R σ c ∧ l.In c c' ∧ ∃ o ∈ l.O, ∀ x, o * x * o⁻¹ * (c x)⁻¹ ∈ N
def ForAllPointedBaseExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (_ : Set ℕ) (k Q F E : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Field F] [Algebra F k] [Group E] [TopologicalSpace E],
    Set (Set Q) → (Q →* E) → (E →* (k ≃ₐ[F] k)) → (E →* MulAut Q) → Prop) : Prop := ForAllLevelExtensions fun p _ k Q F E _ _ _ _ _ _ _ _ _ j π κ => ∀ P 𝓘 (K κ₀ : Type) [Field K] [Field κ₀] [CharZero κ₀] [Algebra K κ₀] [IsAlgClosure K κ₀]
  I (A : _ → (κ₀ → κ₀) → Prop), p ∈ P → IsSubPadic p K → Law p K I A → Ce π κ I → IsStableUnderAction κ (⋃₀ 𝓘) → (HoldsOverFiniteExtension π κ K A fun _ => SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘) → T p P k Q F E 𝓘 j π κ
def LA : Prop := ForAllPointedBaseExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 _ π κ => ∀ l : ProPLevel p (⋃₀ 𝓘), IsStableUnderAction κ l.O → ∃ T, l.ActsOnLevelTowerNearOne π κ T
def LevelsCore : Prop := ForAllPointedBaseExtensions fun p _ P _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ => Function.Surjective π → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π
def FamilyTower : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k F E : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [T2Space E] (j : Y.Q →* E) (π : E →* (k ≃ₐ[F] k)) κ, Nonempty (k →+* Qb p) → IsGaloisExtensionBy j π κ → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → ∃ T : BranchedGaloisCover k Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B
def B1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D V,
  Cv F D → SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → IsSubPadic p F ∧ Law p K {s : Ω ≃ₐ[F] Ω | ∃ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U ∧ ∀ y ∈ U, U.valuation (s y - y) < 1} fun s (σ : algebraicClosure K Ω → algebraicClosure K Ω) => (∀ y, s y ∈ V ↔ y ∈ V) ∧ ∀ y, (σ y : Ω) = s y
def OfK : Prop := (FX → CyclicStabilizersFixedPointCount → EqualGenusEqualRamification) ∧ (GenusReadInGroup → TowerConstantsTransfer) ∧ (F0 → TowerHasLevels) ∧ (MapsBetweenLevels → StableLevelSequenceStatement) ∧ (EqualGenusEqualRamification → TowerConstantsTransfer → TowerHasLevels → StableLevelSequenceStatement → UnionOfFieldChain → LevelsBind) ∧ (F0 → TowerFixedField₂) ∧ (F0 → L2 → LA) ∧ (F0 → LA → LevelsBind → TowerFixedField₂ → LevelsCore) ∧ (SurfaceActionLimitTower.OneFibreCurveCriterion → FamilyTower → B1) ∧ (B1 → LevelsCore → SurfaceActionLimitTower.HyperbolicOneFibreCriterion)
end ProPGrothendieck.TowerLevels₃
