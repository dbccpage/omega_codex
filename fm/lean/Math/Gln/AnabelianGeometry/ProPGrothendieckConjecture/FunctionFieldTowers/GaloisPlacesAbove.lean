import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable {k KK : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field KK] [Algebra k KK]

theorem gal_tr {M : IntermediateField k KK} {n : ℕ} (h : IsFunctionFieldOfGenus k M n) : ∃ y ∈ M, Transcendental k y := by
  obtain ⟨_, _, _, -⟩ := h
  refine ⟨(algebraMap (RatFunc k) M RatFunc.X : M), Subtype.prop _, ?_⟩
  have h1 : Transcendental k (algebraMap (RatFunc k) M RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) M).injective).2 RatFunc.transcendental_X
  exact (transcendental_algebraMap_iff (R := k) (S := M) (A := KK) (algebraMap M KK).injective).2 h1

theorem gal_fd {M : Type} [Field M] [Algebra k M] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) {y : M} (hy : Transcendental k y) :
    FiniteDimensional k⟮y⟯ M := by
  obtain ⟨_, _, _, -⟩ := h
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hy

theorem gal_fg {M : IntermediateField k KK} {n : ℕ} (h : IsFunctionFieldOfGenus k M n) : ∃ s : Finset KK, adjoin k (s : Set KK) = M := by
  classical
  obtain ⟨y, hyM, hy⟩ := gal_tr h
  have hy' : Transcendental k (⟨y, hyM⟩ : M) :=
    (transcendental_algebraMap_iff (R := k) (S := M) (A := KK) (algebraMap M KK).injective).1 hy
  have := gal_fd h hy'
  obtain ⟨s, hs⟩ : (⊤ : IntermediateField k⟮(⟨y, hyM⟩ : M)⟯ M).FG := fg_of_noetherian _
  have h2 : adjoin k ({(⟨y, hyM⟩ : M)} ∪ (s : Set M)) = ⊤ := by
    rw [← adjoin_adjoin_left, hs]; rfl
  refine ⟨(insert (⟨y, hyM⟩ : M) s).image Subtype.val, ?_⟩
  have h3 := congrArg (IntermediateField.map M.val) h2
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val] at h3
  refine Eq.trans ?_ h3; congr 1; simp [Set.image_insert_eq]

theorem gal_alg {M K1 : IntermediateField k KK} {n : ℕ} (h : IsFunctionFieldOfGenus k M n) {y : KK} (hy : Transcendental k y)
    (hyM : y ∈ M) (hy1 : y ∈ K1) {x : KK} (hx : x ∈ M) : IsIntegral K1 x := by
  have hy' : Transcendental k (⟨y, hyM⟩ : M) :=
    (transcendental_algebraMap_iff (R := k) (S := M) (A := KK) (algebraMap M KK).injective).1 hy
  have := gal_fd h hy'
  have h1 : IsIntegral k⟮(⟨y, hyM⟩ : M)⟯ (⟨x, hx⟩ : M) := .of_finite _ _
  have hle : k⟮(⟨y, hyM⟩ : M)⟯ ≤ K1.comap M.val := by
    rw [adjoin_simple_le_iff]; exact hy1
  let φ : k⟮(⟨y, hyM⟩ : M)⟯ →+* K1 :=
    ((M.val : M →+* KK).comp (algebraMap k⟮(⟨y, hyM⟩ : M)⟯ M)).codRestrict K1 (fun z => hle z.2)
  exact IsIntegral.map_of_comp_eq φ (M.val : M →+* KK) (by ext; rfl) h1

theorem gal_fin {M K1 : IntermediateField k KK} {n : ℕ} (h : IsFunctionFieldOfGenus k M n) {y : KK} (hy : Transcendental k y)
    (hyM : y ∈ M) (hy1 : y ∈ K1) (ht : K1 ⊔ M = ⊤) : FiniteDimensional K1 KK := by
  obtain ⟨s, hs⟩ := gal_fg h
  have h1 : FiniteDimensional K1 (adjoin K1 (s : Set KK)) :=
    finiteDimensional_adjoin fun x hx => gal_alg h hy hyM hy1 (hs ▸ subset_adjoin k _ hx)
  have h2 : adjoin K1 (s : Set KK) = ⊤ := by
    apply restrictScalars_injective k
    rw [restrictScalars_adjoin_eq_sup, hs, ht]; rfl
  rw [h2] at h1
  exact (topEquiv (F := K1) (E := KK)).toLinearEquiv.finiteDimensional

theorem gal_orb {k K N : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra k N] [Algebra K N]
    [IsScalarTower k K N] [FiniteDimensional K N] [IsGalois K N] :
    (∀ V : Place k K, ∃ O : Place k N, O.1.comap (algebraMap K N) = V.1) ∧
    (∀ O : Place k N, ∃ V : Place k K, O.1.comap (algebraMap K N) = V.1) ∧
    ∀ V : Place k K, {O : Place k N | O.1.comap (algebraMap K N) = V.1}.Finite := by
  let : TopologicalSpace (Gal(N/K)) := ⊥
  have : DiscreteTopology (Gal(N/K)) := ⟨rfl⟩
  let af : Gal(N/K) →* RingAut N := MulSemiringAction.toRingAut _ N
  have hl : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun f c => by
    rw [IsScalarTower.algebraMap_apply k K N]; exact f.commutes _, fun z => isOpen_discrete _⟩
  have hf : ProfiniteSurfaceGroupLocal.Fix af (IsScalarTower.toAlgHom k K N) := fun z =>
    (IsGalois.mem_range_algebraMap_iff_fixed z).symm
  obtain ⟨h1, h2, h3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k K Gal(N/K) N af _ hl hf
  refine ⟨h1, h2, fun V => ?_⟩
  obtain ⟨O0, hO0⟩ := h1 V
  have : ∀ O : {O : Place k N | O.1.comap (algebraMap K N) = V.1}, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O.1 O0 :=
    fun O => (h3 O.1 O0).1 (O.2.trans hO0.symm)
  choose F hF using this
  refine Set.finite_coe_iff.1 (Finite.of_injective F fun O O' e => ?_)
  refine Subtype.ext (Subtype.ext (SetLike.ext fun z => ?_))
  rw [hF O z, hF O' z, e]

theorem galois_exists_place_below_and_finite_places_above {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [CharZero K] :
    (∀ V : Place k K, ∃ O : Place k L, O.1.comap (algebraMap K L) = V.1) ∧
    (∀ O : Place k L, ∃ V : Place k K, O.1.comap (algebraMap K L) = V.1) ∧
    ∀ V : Place k K, {O : Place k L | O.1.comap (algebraMap K L) = V.1}.Finite := by
  let N := normalClosure K L (AlgebraicClosure L)
  have : IsGalois K N := { }
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  have : FiniteDimensional L N := FiniteDimensional.right K L N
  have : IsScalarTower k L N := .of_algebraMap_eq fun c => rfl
  obtain ⟨a1, a2, a3⟩ := gal_orb (k := k) (K := K) (N := N)
  obtain ⟨b1, b2, -⟩ := gal_orb (k := k) (K := L) (N := N)
  have key : ∀ (W : Place k N) (O : Place k L), W.1.comap (algebraMap L N) = O.1 →
      O.1.comap (algebraMap K L) = W.1.comap (algebraMap K N) := fun W O e => by
    rw [← e, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  refine ⟨fun V => ?_, fun O => ?_, fun V => ?_⟩
  · obtain ⟨W, hW⟩ := a1 V
    obtain ⟨O, hO⟩ := b2 W
    exact ⟨O, (key W O hO).trans hW⟩
  · obtain ⟨W, hW⟩ := b1 O
    obtain ⟨V, hV⟩ := a2 W
    exact ⟨V, (key W O hW).trans hV⟩
  · choose F hF using b1
    refine Set.Finite.of_finite_image (f := F) ((a3 V).subset ?_) fun O _ O' _ e => ?_
    · rintro _ ⟨O, hO, rfl⟩
      exact (key _ O (hF O)).symm.trans hO
    · exact Subtype.ext (by rw [← hF O, ← hF O', e])
end ProPGrothendieck
