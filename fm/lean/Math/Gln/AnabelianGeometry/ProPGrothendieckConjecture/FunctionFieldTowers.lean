import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Tower

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def GenusBasicProperties : Prop := ∀ (M M' : Type) [Field M] [Algebra k M] [Field M'] [Algebra k M'] (n : ℕ), IsFunctionFieldOfGenus k M n →
  (∀ (σ : k ≃+* k) (e : M ≃+* M'), (∀ c, e (algebraMap k M c) = algebraMap k M' (σ c)) → ∀ m, IsFunctionFieldOfGenus k M' m ↔ m = n) ∧
  ∀ j : M' →ₐ[k] M, j.fieldRange ≠ ⊥ → ∃ m ≤ n, IsFunctionFieldOfGenus k M' m ∧ (2 ≤ m → m = n → Function.Surjective j)
def TowerGaloisCorrespondence : Prop := ∀ T : BranchedGaloisCover k Q, (∀ V z, z ∈ fx k T.af V ↔ ∀ d ∈ V, T.af d z = z) ∧
  (∀ V : Subgroup Q, IsOpen (V : Set Q) → (∃ n, IsFunctionFieldOfGenus k (fx k T.af V) n) ∧ relfinrank (fx k T.af ⊤) (fx k T.af V) = V.index ∧
    ∀ τ : RingAut T.KK, (∀ z ∈ fx k T.af V, τ z = z) → ∃ d ∈ V, τ = T.af d) ∧
  (∀ σ τ κ B, T.LiesOverWithActionFixing σ τ κ B → Continuous κ) ∧
  ∀ τ : RingAut T.KK, (∀ z, τ z ∈ fx k T.af ⊤ ↔ z ∈ fx k T.af ⊤) → ∃ κ : MulAut Q, ∀ d z, τ (T.af d z) = T.af (κ d) (τ z)
def SurfaceGroupTorsionFree₂ : Prop := IsOddProPSurfaceGroup p a b → ∀ d : Q, IsOfFinOrder d → d = 1
def CliffordBound : Prop := ∀ (M : Type) [Field M] [Algebra k M] (n m : ℕ) (f : Fin m → M), IsFunctionFieldOfGenus k M n → 2 ≤ m → LinearIndependent k f →
  adjoin k {z : M | ∃ i j, z = f i / f j} = ⊤ → FunctionFieldAdelesRiemannRoch.sysDeg k f + 2 ≤ 2 * m → n ≤ m
def GaloisSubtowerOfLevelFamily : Prop := IsOddProPSurfaceGroup p a b → ∀ (T : BranchedGaloisCover k Q) Y, T.Fam g Y → ∃ (T1 : BranchedGaloisCover k Q) (θ : T1.KK →ₐ[k] T.KK), T1.Mor T θ ∧ θ.fieldRange = ⨆ V, Y V ∧ T1.Low g
def SurfaceTowerKummerProperty : Prop := IsOddProPSurfaceGroup p a b → ∀ (T : BranchedGaloisCover k Q) (n : ℕ) (S : Finset (Place k T.KK)), IsFunctionFieldOfGenus k (fx k T.af ⊤) n →
  (∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O) → 2 * g ≤ 2 * n + (S.card - 1)
def LowGenusTowerIsFull : Prop := IsOddProPSurfaceGroup p a b → ∀ T : BranchedGaloisCover k Q, T.Low g → T.IsFreeOnPlacesWithGenus g
def FullTowerSolutionEqTop : Prop := ∀ (T : BranchedGaloisCover k Q) (n : ℕ) K1, 2 ≤ n → T.IsFreeOnPlacesWithGenus n → T.Sol n K1 → K1 = ⊤
def SubfieldGaloisDescent : Prop := ∀ (N : Type) [Field N] [CharZero N] (L c E : Subfield N) (Γ : Set (RingAut N)) (s : Finset N), (s : Set N) ⊆ L →
  c ⊔ Subfield.closure s = ⊤ → c ≤ E → FiniteDimensional E N → (∀ z, z ∈ L ↔ ∀ γ ∈ Γ, γ z = z) → (∀ γ ∈ Γ, ∀ z ∈ E, γ z ∈ E) → E = c ⊔ (E ⊓ L)
def TowerConstantExtensionExists : Prop := ∀ (ι : k →+* k') (T : BranchedGaloisCover k Q), ∃ U J, T.Ext ι U J
def LinearDisjointnessGluing : Prop := ∀ (ι : k →+* k') (T T1 : BranchedGaloisCover k Q) (U U1 : BranchedGaloisCover k' Q) J J1, T.Ext ι U J → T1.Ext ι U1 J1 →
  (∀ (τ : T1.KK →+* T.KK) (σ0 : k ≃+* k) (σ : k' ≃+* k'), (∀ c, τ (algebraMap k _ c) = algebraMap k _ (σ0 c)) → (∀ c, ι (σ0 c) = σ (ι c)) →
    ∃! τ' : U1.KK →+* U.KK, (∀ z, τ' (J1 z) = J (τ z)) ∧ ∀ c, τ' (algebraMap k' _ c) = algebraMap k' _ (σ c)) ∧
  (∀ y, (∀ (σ : k' ≃+* k') τ, U.LiesOverWithActionFixing σ τ 1 ∅ → (∀ z, τ (J z) = J z) → τ y = y) → y ∈ Set.range J) ∧
  (∀ E : IntermediateField k T.KK, ∀ z, J z ∈ adjoin k' (J '' E) ↔ z ∈ E) ∧
  (∀ V : Subgroup Q, IsOpen (V : Set Q) → fx k' U.af V = adjoin k' (J '' fx k T.af V)) ∧ ∀ n, T.IsFreeOnPlacesWithGenus n ↔ U.IsFreeOnPlacesWithGenus n
def SolutionAscendsConstantExtension : Prop := ∀ (ι : k →+* k') (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) J n K1, T.Ext ι U J → T.Sol n K1 → U.Sol n (adjoin k' (J '' K1))
def SolutionDescendsConstantExtension : Prop := ∀ (ι : k →+* k') (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) J n, T.Ext ι U J → (∃! K1, U.Sol n K1) → ∃ K1, T.Sol n K1
end ProPGrothendieck
