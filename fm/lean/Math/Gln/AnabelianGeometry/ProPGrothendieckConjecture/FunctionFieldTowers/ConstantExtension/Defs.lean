import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TwistSteps

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
open scoped TensorProduct
variable {k k'} in
structure Cx (ι : k →+* k') {K U : Type} [Field K] [Algebra k K] [Field U] [Algebra k' U] (J : K →+* U) : Prop where
  cst : ∀ c, J (algebraMap k K c) = algebraMap k' U (ι c)
  gen : adjoin k' (Set.range J) = ⊤
  ld : ∀ (n : ℕ) (z : Fin n → K), LinearIndependent k z → LinearIndependent k' (fun i => J (z i))
  ld' : ∀ (n : ℕ) (c : Fin n → k') (z : Fin n → K), (∀ e : Fin n → k, ∑ i, ι (e i) * c i = 0 → e = 0) →
    ∑ i, algebraMap k' U (c i) * J (z i) = 0 → z = 0
def AllPlacesRational (K : Type) [Field K] [Algebra k K] : Prop := ∀ O : Place k K, ∀ z ∈ O.1, ∃ c : k, O.1.valuation (z - algebraMap k K c) < 1
def ForallConstantExtensions (P : ∀ (_ : k →+* k') (K U : Type) [Field K] [Algebra k K] [Field U] [Algebra k' U], (K →+* U) → Prop) : Prop :=
  ∀ (ι : k →+* k') (K U : Type) [Field K] [Algebra k K] [Field U] [Algebra k' U] (J : K →+* U), Cx ι J → P ι K U J
def TensorProductFieldsIsDomain : Prop := ∀ (A K : Type) [Field A] [Algebra k A] [Field K] [Algebra k K], IsDomain (A ⊗[k] K)
def ConstantExtensionExists : Prop := ∀ (ι : k →+* k') (K : Type) [Field K] [Algebra k K], ∃ (U : Type) (_ : Field U) (_ : Algebra k' U) (J : K →+* U), Cx ι J
def ConstantExtensionLinearDisjoint : Prop := ∀ (ι : k →+* k') (K U : Type) [Field K] [Algebra k K] [Field U] [Algebra k' U] (J : K →+* U) (x : K),
  (∀ c, J (algebraMap k K c) = algebraMap k' U (ι c)) → adjoin k' (Set.range J) = ⊤ → Algebra.IsAlgebraic k⟮x⟯ K →
  Transcendental k' (J x) → Cx ι J
def TowerExtensionIsConstantExtension : Prop := ∀ (ι : k →+* k') (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) J, T.Ext ι U J → Cx ι J
def FiniteOrbitsTranscendenceOne : Prop := ∀ (K : Type) [Field K] [Algebra k K] (af : Q →* RingAut K), ProfiniteSurfaceGroupLocal.Lin k af →
  (∀ z, (Set.range fun d => af d z).Finite) ∧ (∀ V z, z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z) ∧
  ∀ n, IsFunctionFieldOfGenus k (fx k af ⊤) n → ∃ x ∈ fx k af ⊤, Transcendental k x ∧ Algebra.IsAlgebraic k⟮x⟯ K
def RationalResidueOfAlgebraic : Prop := ∀ (K : Type) [Field K] [Algebra k K] (x : K), Algebra.IsAlgebraic k⟮x⟯ K → AllPlacesRational k K
def ConstantExtensionMap : Prop := ForallConstantExtensions k k' fun ι K U _ _ _ _ J => ForallConstantExtensions k k' fun ι1 K1 U1 _ _ _ _ J1 => ι1 = ι →
  ∀ (τ : K1 →+* K) (σ0 : k ≃+* k) (σ : k' ≃+* k'), (∀ c, τ (algebraMap k _ c) = algebraMap k _ (σ0 c)) → (∀ c, ι (σ0 c) = σ (ι c)) →
    ∃! τ' : U1 →+* U, (∀ z, τ' (J1 z) = J (τ z)) ∧ ∀ c, τ' (algebraMap k' _ c) = algebraMap k' _ (σ c)
def ConstantExtensionFixedElements : Prop := ForallConstantExtensions k k' fun _ _ U _ _ _ _ J => ∀ y, (∀ (σ : k' ≃+* k') (τ : RingAut U),
  (∀ c, τ (algebraMap k' U c) = algebraMap k' U (σ c)) → (∀ z, τ (J z) = J z) → τ y = y) → y ∈ Set.range J
def ConstantExtensionIntermediateField : Prop := ForallConstantExtensions k k' fun ι K _ _ _ _ _ J => ∀ E : IntermediateField k K, (∀ z, J z ∈ adjoin k' (J '' E) ↔ z ∈ E) ∧
  ∃ J' : E →+* adjoin k' (J '' E), Cx ι J' ∧ ∀ z, (J' z).1 = J z.1
def ConstantExtensionFixedField : Prop := ForallConstantExtensions k k' fun _ K U _ _ _ _ J => ∀ (af : Q →* RingAut K) (bf : Q →* RingAut U), ProfiniteSurfaceGroupLocal.Lin k af →
  (∀ d c, bf d (algebraMap k' U c) = algebraMap k' U c) → (∀ d z, J (af d z) = bf d (J z)) →
  ProfiniteSurfaceGroupLocal.Lin k' bf ∧ ∀ V, fx k' bf V = adjoin k' (J '' fx k af V)
def ConstantExtensionGenus : Prop := ForallConstantExtensions k k' fun _ K U _ _ _ _ _ => ∀ n, IsFunctionFieldOfGenus k K n → IsFunctionFieldOfGenus k' U n
def ConstantExtensionUniquePlace : Prop := ForallConstantExtensions k k' fun _ K U _ _ _ _ J => AllPlacesRational k K → ∀ O : Place k K, ∃! O' : Place k' U, O'.1.comap J = O.1
def ConstantExtensionRamification : Prop := ForallConstantExtensions k k' fun _ K U _ _ _ _ J => ∀ (af : Q →* RingAut K) (bf : Q →* RingAut U), AllPlacesRational k K → AllPlacesRational k' U → ProfiniteSurfaceGroupLocal.Lin k af →
  ProfiniteSurfaceGroupLocal.Lin k' bf → Function.Injective af → (∀ d z, J (af d z) = bf d (J z)) → ∀ d,
  (∀ O' : Place k' U, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo bf d O' O' → ∃ O : Place k K, O'.1.comap J = O.1) ∧
  ∀ (O₁ O₂ : Place k K) (P₁ P₂ : Place k' U), P₁.1.comap J = O₁.1 → P₂.1.comap J = O₂.1 → (ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O₁ O₂ ↔ ProfiniteSurfaceGroupLocal.MapsPlaceTo bf d P₁ P₂)
end ProPGrothendieck
