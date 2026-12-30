import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FullTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Metric AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionLimitTower.A Classical
open scoped Pointwise IntermediateField Matrix
abbrev dN (k : Type) {L Q : Type} [Field k] [Field L] [Algebra k L] [Group Q] (af : Q →* RingAut L) (N : Subgroup Q) (f : L) : ℕ := IntermediateField.relfinrank k⟮f⟯ (fx k af N)
section
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K] [Group Q] [TopologicalSpace Q]
  (U : Ultrafilter ℕ) (μ : (ℕ → k) →+* K) (T : ℕ → BranchedGaloisCover k Q) {L : Type} [Field L] [Algebra K L] (af : Q →* RingAut L) (B : Subring (∀ l, (T l).KK)) (ν : B →+* L)
structure U0 : Prop where
  lin : ProfiniteSurfaceGroupLocal.Lin K af
  mem : ∀ f, f ∈ B ↔ ∃ (N : OpenSubgroup Q) (D : ℕ), ∀ᶠ l in U, f l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f l⟯ (fx k (T l).af N) ≤ D
  sur : Function.Surjective ν
  ker : ∀ f, ν f = 0 ↔ ∀ᶠ l in U, f.1 l = 0
  cst : ∀ (f : B) c, (∀ l, f.1 l = algebraMap k _ (c l)) → ν f = algebraMap K _ (μ c)
  eqv : ∀ (f f' : B) q, (∀ l, f'.1 l = (T l).af q (f.1 l)) → ν f' = af q (ν f)
  act : ∀ (f : B) q, (fun l => (T l).af q (f.1 l)) ∈ B
  lev : ∀ (f : B) (N : OpenSubgroup Q), ν f ∈ fx K af N ↔ ∃ D : ℕ, ∀ᶠ l in U, f.1 l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f.1 l⟯ (fx k (T l).af N) ≤ D
def UltraproductDegreeBound : Prop := ∀ (f : B) (N : OpenSubgroup Q) D, (∀ᶠ l in U, f.1 l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f.1 l⟯ (fx k (T l).af N) = D) → IntermediateField.relfinrank K⟮ν f⟯ (fx K af N) = D
def FixedByLiftedAutomorphisms (x : k →+* K) (T : BranchedGaloisCover K Q) : Set T.KK := {z | ∀ (σ : K ≃+* K) τ, (∀ c, σ (x c) = x c) → T.LiesOverWithActionFixing σ τ 1 ∅ → τ z = z}
end
section
variable (p : ℕ) [Fact p.Prime] (k K Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def DegreesAndPolesOnLevel : Prop := ∀ (L : Type) [Field L] [Algebra k L] (af : Q →* RingAut L) (N : OpenSubgroup Q) (n : ℕ), ProfiniteSurfaceGroupLocal.Lin k af → IsFunctionFieldOfGenus k (fx k af N) n →
  (∀ f ∈ fx k af N, ∀ f' ∈ fx k af N, dN k af N (f + f') ≤ dN k af N f + dN k af N f' ∧ dN k af N (f * f') ≤ dN k af N f + dN k af N f') ∧
  (∀ f ∈ fx k af N, (dN k af N f = 0 ↔ ∃ c, algebraMap k L c = f) ∧ ∀ N' : OpenSubgroup Q, N' ≤ N → dN k af N f ≤ dN k af N' f ∧ dN k af N' f ≤ N'.toSubgroup.index * dN k af N f) ∧
  (∀ f : L, (∀ O : Place k L, f ∈ O.1) → ∃ c, algebraMap k L c = f) ∧ (∀ O : Place k L, ∀ f ∈ O.1, ∃ c : k, O.1.valuation (f - algebraMap k L c) < 1) ∧
  (∀ O O' : Place k L, (∀ f ∈ fx k af N, f ∈ O.1 ↔ f ∈ O'.1) ↔ ∃ d ∈ N, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O') ∧
  (∀ (O : Place k L) (m : ℕ), 2 * n < m → ∃ f ∈ fx k af N, dN k af N f = m ∧ ∀ O' : Place k L, f ∉ O'.1 ↔ ∃ d ∈ N, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O') ∧
  ∃ u ∈ fx k af N, ∃ v ∈ fx k af N, dN k af N u = 2 * n + 1 ∧ dN k af N v = 2 * n + 2 ∧ k⟮u, v⟯ = fx k af N
def ForAllUltrafilterTowers (S : Ultrafilter ℕ → ((ℕ → k) →+* K) → (ℕ → BranchedGaloisCover k Q) → Prop) : Prop := IsOddProPSurfaceGroup p a b → ∀ (U : Ultrafilter ℕ) (μ : (ℕ → k) →+* K) (T : ℕ → BranchedGaloisCover k Q), Function.Surjective μ →
  (∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) → (∀ l, (T l).IsFreeOnPlacesWithGenus g) → S U μ T
def UTa : Prop := ForAllUltrafilterTowers p k K Q a b fun U μ T => ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (af : Q →* RingAut L) (B : _) (ν : _), U0 U μ T af B ν
def UTd : Prop := ForAllUltrafilterTowers p k K Q a b fun U μ T => ∀ (L : Type) [Field L] [Algebra K L] (af : Q →* RingAut L) B ν, U0 U μ T af B ν → UltraproductDegreeBound (K := K) U T af B ν ∧ ∀ N : OpenSubgroup Q, ∃ n, IsFunctionFieldOfGenus K (fx K af N) n
def DSa : Prop := IsOddProPSurfaceGroup p a b → Nonempty (K →+* PadicAlgCl p) → ∀ (x : k →+* K) (T : BranchedGaloisCover K Q) (G : ℕ → Type) [∀ l, Group (G l)] (r : ∀ l, Q →* G l), T.IsFreeOnPlacesWithGenus g → KernelsFormBasis r →
  (∀ᶠ l in atTop, ∃ (h : ℕ) (ω : Fin h → T.KK), rt T ω = fx K T.af (r l).ker ∧ ∀ σ : K ≃+* K, (∀ c, σ (x c) = x c) → ∃ θ, IsSemilinearLevelMap T (r l).ker σ id θ ∧ ∀ i j (z : fx K T.af (r l).ker), z.1 = ω i / ω j → θ z = z) →
  (∀ σ : K ≃+* K, (∀ c, σ (x c) = x c) → ∃ τ, T.LiesOverWithActionFixing σ τ 1 ∅) ∧ IntermediateField.adjoin K (FixedByLiftedAutomorphisms x T) = ⊤
def DSb : Prop := IsOddProPSurfaceGroup p a b → ∀ (x : k →+* K) (T : BranchedGaloisCover K Q), T.IsFreeOnPlacesWithGenus g → (∀ σ : K ≃+* K, (∀ c, σ (x c) = x c) → ∃ τ, T.LiesOverWithActionFixing σ τ 1 ∅) → IntermediateField.adjoin K (FixedByLiftedAutomorphisms x T) = ⊤ →
  ∃ T0 : BranchedGaloisCover k Q, T0.IsFreeOnPlacesWithGenus g ∧ ∀ (s : k ≃+* k) (σ : K ≃+* K) τ κ, (∀ c, σ (x c) = x (s c)) → T.LiesOverWithActionFixing σ τ κ ∅ → ∃ τ0, T0.LiesOverWithActionFixing s τ0 κ ∅
def FNa : Prop := ForAllGaloisExtensionsBy p k Q a b fun F E _ _ _ _ j π κ => ∀ (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK), (∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (κ e) ∅) → (∀ q, Φ (j q) = T.af q) → (∀ z, IsOpen {e | Φ e z = z}) →
  ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ε : T.KK →+* Ω) (M : IntermediateField F Ω), (∀ c, ε (algebraMap k _ (algebraMap F k c)) = algebraMap F Ω c) →
    (∀ y, y ∈ M ↔ ∃ z, ε z = y ∧ ∀ e, Φ e z = z) → M.FG ∧ Algebra.trdeg F M = 1 ∧ algebraicClosure F M = ⊥
end
def FormsAtGenericPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F0 E : Type) [Field F0] [Algebra F0 k] (π : E → (k ≃ₐ[F0] k))
  [Algebra (PadicAlgCl p) k] (ι : PadicAlgCl p →+* ℂ_[p]) (t : k) [Algebra.IsAlgebraic (PadicAlgCl p)⟮t⟯ k] (σ : E → PadicAlgCl p ≃+* PadicAlgCl p) (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)]
    (κ' : ∀ l, E → MulAut (G l)) (h R : ℕ → ℕ) (B : ℕ → Finset ℂ_[p]) (ρ : ValuationSubring k → ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (PadicAlgCl p)) (F : ValuationSubring k → ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (PadicAlgCl p)),
    DenseRange ι → Transcendental (PadicAlgCl p) t → (∀ e, π e t = t ∧ ∀ c, π e (algebraMap _ k c) = algebraMap _ k (σ e c)) →
    (∀ l, 2 ≤ h l ∧ (∀ W ∈ PlacesOffFiniteSet ι t (B l), IsFormWithoutRadical (R l) (F W l)) ∧ ∀ n, (∀ J, (J = fun W => GridRelations (h l) (R l) (fun q => (ρ W l q).map ι) (map ι (F W l)) n) →
      ∃ c : ℂ_[p], c ≠ 0 ∧ Cov (IsStableKernelForOpenSubgroup ι t (B l) J) (closedBall 0 ‖c‖) ∧ IsStableKernelForOpenSubgroup ι t (B l) J (ball 0 ‖c‖)ᶜ) ∧ ∀ e, ∀ W ∈ PlacesOffFiniteSet ι t (B l), π e • W ∈ PlacesOffFiniteSet ι t (B l) →
        GridRelations (h l) (R l) (fun q => (ρ W l q).map (σ e)) (map (σ e : _ →+* _) (F W l)) n = GridRelations (h l) (R l) (fun q => ρ (π e • W) l (κ' l e q)) (F (π e • W) l) n) →
    ∀ V : ℕ → ValuationSubring k, (∀ i l, V i ∈ PlacesOffFiniteSet ι t (B l)) → Function.Injective (fun i => vl ι t (V i)) →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (μ : (ℕ → PadicAlgCl p) →+* K) (U : Ultrafilter ℕ) (x : k →+* K)
      (ρ' : ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) K) (F' : ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) K), Function.Surjective μ ∧ (∀ f, μ f = 0 ↔ ∀ᶠ i in U, f i = 0) ∧ Nonempty (K →+* PadicAlgCl p) ∧
      (∀ l, IsUltralimit μ (fun i => ρ (V i) l) (fun i => F (V i) l) (ρ' l) (F' l) ∧ IsFormWithoutRadical (R l) (F' l) ∧ (∀ q, q ∈ ProjectiveFixedPointElements (ρ' l) (F' l) ↔ ∀ᶠ i in U, q ∈ ProjectiveFixedPointElements (ρ (V i) l) (F (V i) l)) ∧ ∀ n, IsDefinedOverRange x (GridRelations (h l) (R l) (ρ' l) (F' l) n)) ∧
      ∀ e, ∃ τ : K ≃+* K, (∀ f, τ (x f) = x (π e f)) ∧ ∀ l, Eqv (fun q => (ρ' l q).map τ) (map (τ : K →+* K) (F' l)) (fun q => ρ' l (κ' l e q)) (F' l)
def allTowerFirstProperty₂ : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], LinearSystemZeroSet k Q
def limitTowerFirstIsomorphism : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], IS1 k Q
def allTowerSecondProperty : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], DegreesAndPolesOnLevel k Q
def allTowerPrimeProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), DeepLevelsGeneratedByFormRatios p k Q a b
def allTowerFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), CommutingMapsTrivialOnLevel p k Q a b
def limitTowerIsomorphism₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), DeepLevelMapsGlue p k Q a b
def allTowerAction : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), TowerActionExists p k Q a b
def allTowerFiniteness : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), CurveGroupOfTowerAction p k Q a b
def allFiniteLevelExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), FNa p k Q a b
def allTowerNodes : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), FinitelyManyStableClasses₂ p k Q a b
def limitTowerSmoothCase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), SmoothCase p k Q a b
def allNodalCase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), NodalCase p k Q a b
def allTowerConclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), CurveGroupOfSmoothOrNodal p k Q a b
def allUltraproductTowerBase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), UltraproductTowerExists p k K Q a b
def allUltraproductTowerFirst : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), UltraproductLinearSystem p k K Q a b
def allBoundedDegreeSequences : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), UTa p k K Q a b
def allUltraproductLevelDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), UTd p k K Q a b
def limitTowerDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), TowerDescent p k K Q a b
def limitTowerDescentStep : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), DSa p k K Q a b
def limitTowerFunctionFieldDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), DSb p k K Q a b
theorem limitTowerDescent_of_functionFieldDescent (h1 : limitTowerDescentStep) (h2 : limitTowerFunctionFieldDescent) : limitTowerDescent := fun p _ k _ _ _ K _ _ _ Q _ _ _ _ _ _ _ a b hs hi x T G _ r hT hr h =>
  h2 p k K Q a b hs x T hT (h1 p k K Q a b hs hi x T G r hT hr h).1 (h1 p k K Q a b hs hi x T G r hT hr h).2
end ProPGrothendieck.SurfaceActionLimitTower.C
