import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Metric AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionLimitTower.A Classical
open scoped Pointwise IntermediateField Matrix
section
variable {k K G m : Type} [Field k] [Field K] [Fintype G] [Fintype m] (h R : ℕ) (ρ : G → Matrix m m k) (F : MvPolynomial (m ⊕ m) k)
abbrev GridIndex (G : Type) (h : ℕ) : Type := (G × Fin h) ⊕ (G × Fin h)
abbrev GridLabelling (G : Type) (h R n : ℕ) : Type := Fin n → GridIndex G h → Fin (R + 1)
variable {h} in
def pb (g : Fin h → m → k) (u : GridIndex G h → k) : k := eval (Sum.elim (∑ x, u (.inl x) • ρ x.1 *ᵥ g x.2) (∑ x, u (.inr x) • ρ x.1 *ᵥ g x.2)) F
def GridRelations (n : ℕ) : Submodule k (GridLabelling G h R n → k) := Submodule.span k {v | ∀ g : Fin h → m → k, ∑ μ, v μ * ∏ i, pb ρ F g (fun x => (μ i x : ℕ)) = 0}
def IsDefinedOverRange {n : Type} (x : k →+* K) (J : Submodule K (n → K)) : Prop := J ≤ Submodule.span K {u ∈ J | ∀ i, u i ∈ x.range}
def FormCurvePoints : Set (m → k) := {y | y ≠ 0 ∧ ∀ a b, a ⬝ᵥ y = 0 → b ⬝ᵥ y = 0 → eval (Sum.elim a b) F = 0}
def ProjectiveFixedPointElements : Set G := {q | ∃ y ∈ FormCurvePoints F, ∃ c : k, y ᵥ* ρ q = c • y}
def IsFormWithoutRadical : Prop := F.IsHomogeneous R ∧ 1 ≤ R ∧ F ≠ 0 ∧ ∀ w, (∀ a b, eval (Sum.elim (a + w) b) F = eval (Sum.elim a b) F) → w = 0
def Eqv (ρ' : G → Matrix m m k) (F' : MvPolynomial (m ⊕ m) k) : Prop := ∃ A : Matrix m m k, IsUnit A ∧ (∀ q, A * ρ q = ρ' q * A) ∧ ∀ a b, eval (Sum.elim (A *ᵥ a) (A *ᵥ b)) F' = eval (Sum.elim a b) F
def Up (μ : (ℕ → k) →+* K) : Prop := Function.Surjective μ ∧ ∀ f, (Function.support f).Finite → μ f = 0
def IsUltralimit (μ : (ℕ → k) →+* K) (ρ : ℕ → G → Matrix m m k) (F : ℕ → MvPolynomial (m ⊕ m) k) (ρ' : G → Matrix m m K) (F' : MvPolynomial (m ⊕ m) K) : Prop :=
  (∀ q i j, ρ' q i j = μ fun l => ρ l q i j) ∧ ∀ d, F'.coeff d = μ fun l => (F l).coeff d
end
def ForAllFiniteGroupsAndDegrees (T : ∀ (k G : Type) [Field k] [Group G] [Fintype G], ℕ → ℕ → Prop) : Prop := ∀ (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Fintype G] (h R : ℕ), 2 ≤ h → T k G h R
def GridRelationsBaseChange : Prop := ForAllFiniteGroupsAndDegrees fun k G _ _ _ h R => ∀ (m : Type) [Fintype m] (ρ : G → Matrix m m k) F n, (∀ (K : Type) [Field K] (x : k →+* K),
    GridRelations h R (fun q => (ρ q).map x) (map x F) n = Submodule.span K ((x ∘ ·) '' GridRelations h R ρ F n)) ∧
  ∀ (m' : Type) [Fintype m'] (ρ' : G → Matrix m' m' k) F' (A : Matrix m' m k) (c : k), c ≠ 0 → Function.Surjective A.mulVec → (∀ q, A * ρ q = ρ' q * A) →
    (∀ a b, eval (Sum.elim a b) F = c * eval (Sum.elim (A *ᵥ a) (A *ᵥ b)) F') → GridRelations h R ρ F n = GridRelations h R ρ' F' n
def EqualRelationsEqualOrbits : Prop := ForAllFiniteGroupsAndDegrees fun k G _ _ _ h R => ∀ (ρ ρ' : G →* Matrix (Fin h) (Fin h) k) F F', IsFormWithoutRadical R F → IsFormWithoutRadical R F' → (∀ n, GridRelations h R ρ F n = GridRelations h R ρ' F' n) → Eqv ρ F ρ' F'
def ModelOverSubfieldOfRelations : Prop := ForAllFiniteGroupsAndDegrees fun k G _ _ _ h R => ∀ (K : Type) [Field K] [IsAlgClosed K] (x : k →+* K) (ρ : G →* Matrix (Fin h) (Fin h) K) F, IsFormWithoutRadical R F → (∀ n, IsDefinedOverRange x (GridRelations h R ρ F n)) →
  ∃ (ρ0 : G →* Matrix (Fin h) (Fin h) k) (F0 : _), Eqv ρ F (fun q => (ρ0 q).map x) (map x F0)
def UltrapowerProperties : Prop := ForAllFiniteGroupsAndDegrees fun k G _ _ _ h R => (∃ (K : Type) (_ : Field K) (μ : (ℕ → k) →+* K), Up μ) ∧ ∀ (K : Type) [Field K] (μ : (ℕ → k) →+* K), Up μ → CharZero K ∧ IsAlgClosed K ∧
  (∀ (p : ℕ) [Fact p.Prime], Nonempty (k →+* PadicAlgCl p) → Nonempty (K →+* PadicAlgCl p)) ∧ ∃ U : Ultrafilter ℕ, (∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) ∧
    ∀ (ρ : ℕ → G →* Matrix (Fin h) (Fin h) k) (F : ℕ → _), (∀ᶠ l in U, IsFormWithoutRadical R (F l)) → ∃ (ρ' : G →* _) (F' : _), IsUltralimit μ (ρ ·) F ρ' F' ∧ IsFormWithoutRadical R F' ∧ (∀ q, q ∈ ProjectiveFixedPointElements ρ' F' ↔ ∀ᶠ l in U, q ∈ ProjectiveFixedPointElements (ρ l) (F l)) ∧
      ∀ n (v : ℕ → GridLabelling G h R n → k), (fun a => μ (v · a)) ∈ GridRelations h R ρ' F' n ↔ ∀ᶠ l in U, v l ∈ GridRelations h R (ρ l) (F l) n
def RelationMatrixOfFrame : Prop := A.ForallCompleteUltrametricFields fun C _ => ∀ (X Γ G m : Type) [Group Γ] [MulAction Γ X] [Group G] [Fintype G] [Fintype m] [DecidableEq m] (H : Subgroup Γ) (Y : Set X) (𝒜 : Set (X → C)) (h R n : ℕ)
  (ρ : G →* Matrix m m C) (F : X → MvPolynomial (m ⊕ m) C) (d : X → GL m C), 2 ≤ h → (∀ x ∈ Y, (F x).IsHomogeneous R ∧ (∀ e, ‖(F x).coeff e‖ ≤ 1) ∧ (∃ e, ‖(F x).coeff e‖ = 1) ∧
    ∀ s ∈ H, ∃ c : C, ∀ (g : Fin h → m → C) u, pb ρ (F (s • x)) (fun i => (d (s • x)).1 *ᵥ g i) u = c * pb ρ (F x) (fun i => (d x).1 *ᵥ g i) u) →
  (∀ i j, IsNormBoundedOn (fun x => (d x).1 i j) Y ∧ IsNormBoundedOn (fun x => (d x)⁻¹.1 i j) Y ∧ ∀ ε > 0, ∃ f ∈ 𝒜, ∀ x ∈ Y, ‖(d x).1 i j - f x‖ ≤ ε) →
  (Lim Y 𝒜 fun _ _ ξ ξ' => ∀ e e', ξ (fun x => (F x).coeff e) * ξ' (fun x => (F x).coeff e') = ξ (fun x => (F x).coeff e') * ξ' (fun x => (F x).coeff e)) → IsStableMatrixKernel H (fun x => GridRelations h R ρ (F x) n) Y 𝒜
def GenericPointStatement₃ : Prop := ForAllFunctionFieldCharts fun k Ω C _ _ _ _ ι t B => ∀ (K : Type) [Field K] (μ : (ℕ → k) →+* K) (V : ℕ → ValuationSubring Ω), Up μ → (∀ l, V l ∈ PlacesOffFiniteSet ι t B) → Function.Injective (fun l => vl ι t (V l)) →
  ∃ x : Ω →+* K, ∀ (G : Type) [Group G] [Fintype G] (h R : ℕ) (B' : Finset C) (ρ : ValuationSubring Ω → G →* Matrix (Fin h) (Fin h) k) (F : ValuationSubring Ω → _) (ρ' : G →* _) F', 2 ≤ h →
    (∀ W ∈ PlacesOffFiniteSet ι t B', IsFormWithoutRadical R (F W)) → IsUltralimit μ (fun l => ρ (V l)) (F ∘ V) ρ' F' → F'.IsHomogeneous R →
    (∀ n J, (J = fun W => GridRelations h R (fun q => (ρ W q).map ι) (map ι (F W)) n) → ∃ c : C, c ≠ 0 ∧ Cov (IsStableKernelForOpenSubgroup ι t B' J) (closedBall 0 ‖c‖) ∧ IsStableKernelForOpenSubgroup ι t B' J (ball 0 ‖c‖)ᶜ) → ∀ n, IsDefinedOverRange x (GridRelations h R ρ' F' n) ∧
      ∀ (s : RingAut Ω) (σ : k ≃+* k) (κ : MulAut G) (τ : K ≃+* K), s t = t → (∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) → (∀ f, τ (x f) = x (s f)) →
        (∀ W ∈ PlacesOffFiniteSet ι t B', s • W ∈ PlacesOffFiniteSet ι t B' → GridRelations h R (fun q => (ρ W q).map σ) (map (σ : k →+* k) (F W)) n = GridRelations h R (fun q => ρ (s • W) (κ q)) (F (s • W)) n) →
        GridRelations h R (fun q => (ρ' q).map τ) (map (τ : K →+* K) F') n = GridRelations h R (fun q => ρ' (κ q)) F' n
section
variable {k Q G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Group G] (T : BranchedGaloisCover k Q) (r : Q →* G) {h : ℕ} (ω : Fin h → T.KK)
def Im (P : Place k T.KK) (y : Fin h → k) : Prop := y ≠ 0 ∧ ∃ z, ∀ i, P.1.valuation (z * ω i - algebraMap k _ (y i)) < 1
def IsLinearSystemWithForm (ρ : G → Matrix (Fin h) (Fin h) k) (F : MvPolynomial (Fin h ⊕ Fin h) k) : Prop := LinearIndependent k ω ∧ (∀ q i, T.af q (ω i) = ∑ j, ρ (r q) j i • ω j) ∧
  ∀ a b, eval (Sum.elim a b) F = 0 ↔ ∃ P y, Im T ω P y ∧ a ⬝ᵥ y = 0 ∧ b ⬝ᵥ y = 0
def rt : IntermediateField k T.KK := IntermediateField.adjoin k {z | ∃ i j, z = ω i / ω j}
def SpansRegularForms (t : T.KK) : Prop := t ∈ fx k T.af ⊤ ∧ ∃ D : Derivation k T.KK T.KK, D t = 1 ∧ ∀ f, f ∈ Submodule.span k (Set.range ω) ↔
  f ∈ fx k T.af r.ker ∧ ∀ P : Place k T.KK, ∃ u ∈ P.1, ∃ v ∈ P.1, f = v * D u
end
section
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K] [Group Q] [TopologicalSpace Q]
structure IsUltraproductTower (U : Ultrafilter ℕ) (μ : (ℕ → k) →+* K) (T : ℕ → BranchedGaloisCover k Q) (T' : BranchedGaloisCover K Q) (B : Subring (∀ l, (T l).KK)) (ν : B →+* T'.KK) : Prop where
  mem : ∀ f, f ∈ B ↔ ∃ (N : OpenSubgroup Q) (D : ℕ), ∀ᶠ l in U, f l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f l⟯ (fx k (T l).af N) ≤ D
  sur : Function.Surjective ν
  ker : ∀ f, ν f = 0 ↔ ∀ᶠ l in U, f.1 l = 0
  cst : ∀ (f : B) c, (∀ l, f.1 l = algebraMap k _ (c l)) → ν f = algebraMap K _ (μ c)
  eqv : ∀ (f f' : B) q, (∀ l, f'.1 l = (T l).af q (f.1 l)) → ν f' = T'.af q (ν f)
  deg : ∀ (f : B) (N : OpenSubgroup Q) D, (∀ᶠ l in U, f.1 l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f.1 l⟯ (fx k (T l).af N) = D) → IntermediateField.relfinrank K⟮ν f⟯ (fx K T'.af N) = D
  plc : ∀ P : Place K T'.KK, ∃ O : ∀ l, Place k (T l).KK, ∀ f, ν f ∈ P.1 ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1
def IsSemilinearLevelMap (T : BranchedGaloisCover k Q) (N : Subgroup Q) (σ : k → k) (κ : Q → Q) (θ : fx k T.af N ≃+* fx k T.af N) : Prop := (∀ c, θ (algebraMap k _ c) = algebraMap k _ (σ c)) ∧
  ∀ q (y z : fx k T.af N), z.1 = T.af q y → (θ z).1 = T.af (κ q) (θ y)
def KernelsFormBasis {G : ℕ → Type} [∀ l, Group (G l)] (r : ∀ l, Q →* G l) : Prop := (∀ l, Function.Surjective (r l) ∧ IsOpen ((r l).ker : Set Q)) ∧ ∀ N : OpenSubgroup Q, ∀ᶠ l in atTop, (r l).ker ≤ N
end
variable (p : ℕ) [Fact p.Prime] (k K Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def LinearSystemZeroSet : Prop := ∀ (T : BranchedGaloisCover k Q) (G : Type) [Group G] [Fintype G] (r : Q →* G) h (ω : Fin h → T.KK) ρ F, 2 ≤ h → IsLinearSystemWithForm T r ω ρ F → FormCurvePoints F = {y | ∃ P, Im T ω P y} ∧ (∀ R, F.IsHomogeneous R → IsFormWithoutRadical R F) ∧
  ∀ ρ' F', Eqv ρ F ρ' F' → ∃ ω', IsLinearSystemWithForm T r ω' ρ' F' ∧ rt T ω' = rt T ω
def IS1 : Prop := ∀ (T : BranchedGaloisCover k Q) (G : Type) [Group G] [Fintype G] (r : Q →* G) h (ω ω' : Fin h → T.KK) ρ ρ' F (σ : k ≃+* k) (κ : Q → Q), 2 ≤ h → IsLinearSystemWithForm T r ω ρ F → IsLinearSystemWithForm T r ω' ρ' (map (σ : k →+* k) F) →
  rt T ω = fx k T.af r.ker → rt T ω' = fx k T.af r.ker → (∀ q, ρ' (r (κ q)) = (ρ (r q)).map σ) → ∃ θ, IsSemilinearLevelMap T r.ker σ κ θ ∧ ∀ i j (z : fx k T.af r.ker), z.1 = ω i / ω j → (θ z).1 = ω' i / ω' j
def DeepLevelsGeneratedByFormRatios : Prop := IsOddProPSurfaceGroup p a b → ∀ T : BranchedGaloisCover k Q, T.IsFreeOnPlacesWithGenus g → ∃ N : OpenSubgroup Q, ∀ (G : Type) [Group G] (r : Q →* G) h (ω : Fin h → T.KK) t, IsOpen (r.ker : Set Q) → r.ker ≤ N → SpansRegularForms T r ω t → rt T ω = fx k T.af r.ker
def UltraproductTowerExists : Prop := IsOddProPSurfaceGroup p a b → ∀ (U : Ultrafilter ℕ) (μ : (ℕ → k) →+* K) (T : ℕ → BranchedGaloisCover k Q), Function.Surjective μ → (∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) → (∀ l, (T l).IsFreeOnPlacesWithGenus g) →
  ∃ T' B ν, IsUltraproductTower U μ T T' B ν ∧ T'.IsFreeOnPlacesWithGenus g
def UltraproductLinearSystem : Prop := ∀ (U : Ultrafilter ℕ) (μ : (ℕ → k) →+* K) (T : ℕ → BranchedGaloisCover k Q) T' B ν (G : Type) [Group G] [Fintype G] (r : Q →* G) h R (ω : ∀ l, Fin h → (T l).KK) (t : ∀ l, (T l).KK) ρ F ρ' F' (D : ℕ),
  IsOddProPSurfaceGroup p a b → Function.Surjective μ → (∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) → IsUltraproductTower U μ T T' B ν → IsOpen (r.ker : Set Q) → 2 ≤ h → IsUltralimit μ ρ F ρ' F' → (∀ᶠ l in U, (T l).IsFreeOnPlacesWithGenus g ∧ IsLinearSystemWithForm (T l) r (ω l) (ρ l) (F l) ∧ (F l).IsHomogeneous R ∧
    SpansRegularForms (T l) r (ω l) (t l) ∧ IntermediateField.relfinrank k⟮t l⟯ (fx k (T l).af ⊤) ≤ D ∧ rt (T l) (ω l) = fx k (T l).af r.ker) → ∃ ω', IsLinearSystemWithForm T' r ω' ρ' F' ∧ rt T' ω' = fx K T'.af r.ker
def CommutingMapsTrivialOnLevel : Prop := IsOddProPSurfaceGroup p a b → Nonempty (k →+* PadicAlgCl p) → ∀ T : BranchedGaloisCover k Q, T.IsFreeOnPlacesWithGenus g → ∀ N : OpenSubgroup Q, ∃ N' : OpenSubgroup Q, ∀ M : OpenNormalSubgroup Q, M.toSubgroup ≤ N' →
  ∀ θ, IsSemilinearLevelMap T M.toSubgroup id id θ → ∀ z : fx k T.af M.toSubgroup, z.1 ∈ fx k T.af N → θ z = z
def DeepLevelMapsGlue : Prop := IsOddProPSurfaceGroup p a b → Nonempty (k →+* PadicAlgCl p) → ∀ (T : BranchedGaloisCover k Q) (G : ℕ → Type) [∀ l, Group (G l)] (r : ∀ l, Q →* G l) (σ : k ≃+* k) (κ : MulAut Q), T.IsFreeOnPlacesWithGenus g → KernelsFormBasis r →
  (∀ l q, r l (κ q) = 1 ↔ r l q = 1) → (∀ᶠ l in atTop, ∃ θ, IsSemilinearLevelMap T (r l).ker σ κ θ) → ∃! τ, T.LiesOverWithActionFixing σ τ κ ∅
def TowerDescent : Prop := IsOddProPSurfaceGroup p a b → Nonempty (K →+* PadicAlgCl p) → ∀ (x : k →+* K) (T : BranchedGaloisCover K Q) (G : ℕ → Type) [∀ l, Group (G l)] (r : ∀ l, Q →* G l), T.IsFreeOnPlacesWithGenus g → KernelsFormBasis r →
  (∀ᶠ l in atTop, ∃ (h : ℕ) (ω : Fin h → T.KK), rt T ω = fx K T.af (r l).ker ∧ ∀ σ : K ≃+* K, (∀ c, σ (x c) = x c) → ∃ θ, IsSemilinearLevelMap T (r l).ker σ id θ ∧ ∀ i j (z : fx K T.af (r l).ker), z.1 = ω i / ω j → θ z = z) →
  ∃ T0 : BranchedGaloisCover k Q, T0.IsFreeOnPlacesWithGenus g ∧ ∀ (s : k ≃+* k) (σ : K ≃+* K) τ κ, (∀ c, σ (x c) = x (s c)) → T.LiesOverWithActionFixing σ τ κ ∅ → ∃ τ0, T0.LiesOverWithActionFixing s τ0 κ ∅
def ForAllGaloisExtensionsBy (S : ∀ (F E : Type) [Field F] [Algebra F k] [Group E] [TopologicalSpace E], (Q →* E) → (E →* (k ≃ₐ[F] k)) → (E →* MulAut Q) → Prop) : Prop :=
  ∀ (F E : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* (k ≃ₐ[F] k)) (κ : E →* MulAut Q),
    IsOddProPSurfaceGroup p a b → IsProPSurfaceGroup p (fun i => (a i).1) (fun i => (b i).1) → Nonempty (k →+* PadicAlgCl p) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → (∀ e q, j (κ e q) = e * j q * e⁻¹) → S F E j π κ
def TowerActionExists : Prop := ForAllGaloisExtensionsBy p k Q a b fun _ E _ _ _ _ j π κ => ∀ T : BranchedGaloisCover k Q, T.IsFreeOnPlacesWithGenus g → (∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) →
  ∃ Φ : E →* RingAut T.KK, (∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (κ e) ∅) ∧ (∀ q, Φ (j q) = T.af q) ∧ ∀ z, IsOpen {e | Φ e z = z}
def CurveGroupOfTowerAction : Prop := ForAllGaloisExtensionsBy p k Q a b fun _ _ _ _ _ _ _ π κ => ∀ T : BranchedGaloisCover k Q, T.IsFreeOnPlacesWithGenus g → (∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) → IsCompleteCurveGroup₂ p π
def FinitelyManyStableClasses₂ : Prop := ForAllGaloisExtensionsBy p k Q a b fun _ _ _ _ _ _ j _ κ => ∀ (G : ℕ → Type) [∀ l, Group (G l)] (r : ∀ l, Q →* G l) (n : ℕ) (x : Fin n → Q) (S : ∀ l, Set (G l)), KernelsFormBasis r → (∀ l e q, r l q = 1 → r l (κ e q) = 1) →
  (∃ i, x i ≠ 1) → (∀ᶠ l in atTop, (∀ i, r l (x i) ∈ S l) ∧ ∀ e q, r l q ∈ S l → r l (κ e q) ∈ S l) →
  (∀ l, ∀ᶠ l' in atTop, ∀ q, r l' q ∈ S l' → ∃ i u, r l q ∈ Subgroup.zpowers (r l (u * x i * u⁻¹))) → ¬ HasNoFiniteCyclicOrbit j
section
variable {k Q} {G : ℕ → Type} [∀ l, Group (G l)] [∀ l, Fintype (G l)] (r : ∀ l, Q →* G l) {h : ℕ → ℕ} (ρ : ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) k) (F : ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) k)
def AreFormsOfSmoothTower (g : ℕ) : Prop := ∃ (T : BranchedGaloisCover k Q) (t : T.KK), T.IsFreeOnPlacesWithGenus g ∧ ∀ l, ∃ ω, SpansRegularForms T (r l) ω t ∧ IsLinearSystemWithForm T (r l) ω (ρ l) (F l)
def HasCyclicFixedElements : Prop := ∃ (n : ℕ) (x : Fin n → Q), (∃ i, x i ≠ 1) ∧ ∀ᶠ l in atTop, (∀ i, r l (x i) ∈ ProjectiveFixedPointElements (ρ l) (F l)) ∧
  ∀ q, r (l + 1) q ∈ ProjectiveFixedPointElements (ρ (l + 1)) (F (l + 1)) → ∃ i u, r l q ∈ Subgroup.zpowers (r l (u * x i * u⁻¹))
end
def ForAllFormFamilies (S : ∀ {X C : Type}, Set X → Set X → Set X → (X → C) → Prop → Prop → Prop) : Prop := ForAllGaloisExtensionsBy p k Q a b fun _ E _ _ _ _ j π κ =>
  ∀ [Algebra (PadicAlgCl p) k] (ι : PadicAlgCl p →+* ℂ_[p]) (t : k) [Algebra.IsAlgebraic (PadicAlgCl p)⟮t⟯ k] (σ : E → PadicAlgCl p ≃+* PadicAlgCl p) (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)]
    (r : ∀ l, Q →* G l) (κ' : ∀ l, E → MulAut (G l)) (h R : ℕ → ℕ) (B : ℕ → Finset ℂ_[p]) (ρ : ValuationSubring k → ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (PadicAlgCl p)) (F : ValuationSubring k → ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (PadicAlgCl p)),
    DenseRange ι → Transcendental (PadicAlgCl p) t → (∀ e, π e t = t ∧ ∀ c, π e (algebraMap _ k c) = algebraMap _ k (σ e c)) → KernelsFormBasis r → (∀ l e q, r l (κ e q) = κ' l e (r l q)) →
    (∀ l, 2 ≤ h l ∧ (∀ W ∈ PlacesOffFiniteSet ι t (B l), IsFormWithoutRadical (R l) (F W l)) ∧ ∀ n, (∀ J, (J = fun W => GridRelations (h l) (R l) (fun q => (ρ W l q).map ι) (map ι (F W l)) n) →
      ∃ c : ℂ_[p], c ≠ 0 ∧ Cov (IsStableKernelForOpenSubgroup ι t (B l) J) (closedBall 0 ‖c‖) ∧ IsStableKernelForOpenSubgroup ι t (B l) J (ball 0 ‖c‖)ᶜ) ∧ ∀ e, ∀ W ∈ PlacesOffFiniteSet ι t (B l), π e • W ∈ PlacesOffFiniteSet ι t (B l) →
        GridRelations (h l) (R l) (fun q => (ρ W l q).map (σ e)) (map (σ e : _ →+* _) (F W l)) n = GridRelations (h l) (R l) (fun q => ρ (π e • W) l (κ' l e q)) (F (π e • W) l) n) →
    S {W | AreFormsOfSmoothTower r (ρ W) (F W) g} {W | HasCyclicFixedElements r (ρ W) (F W)} (⋂ l, PlacesOffFiniteSet ι t (B l)) (vl ι t) (HasNoFiniteCyclicOrbit j) (IsCompleteCurveGroup₂ p π)
def SmoothCase : Prop := ForAllFormFamilies p k Q a b fun s _ o t _ c => ¬ (t '' (s ∩ o)).Countable → c
def NodalCase : Prop := ForAllFormFamilies p k Q a b fun _ n o t f _ => ¬ (t '' (n ∩ o)).Countable → ¬ f
def CurveGroupOfSmoothOrNodal : Prop := ForAllFormFamilies p k Q a b fun s n o _ f c => o ⊆ s ∪ n → f → c
def FullTowerForms : Prop := IsOddProPSurfaceGroup p a b → ∀ (T : BranchedGaloisCover k Q) (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)] (r : ∀ l, Q →* G l), T.IsFreeOnPlacesWithGenus g → KernelsFormBasis r → ∃ (h : ℕ → ℕ) (ρ : _) (F : _), AreFormsOfSmoothTower (k := k) (h := h) r ρ F g ∧
  ∀ l, 2 ≤ h l ∧ IsFormWithoutRadical (4 * h l - 4) (F l)
end ProPGrothendieck.SurfaceActionLimitTower.C
