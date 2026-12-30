import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {k k' L L' Q : Type} [Field k] [Field k'] [Field L] [Field L'] [Algebra k L] [Algebra k' L'] [Group Q]
  (σ : k ≃+* k') (J : L ≃+* L') (hc : ∀ c, J (algebraMap k L c) = algebraMap k' L' (σ c))
include hc
theorem symm_algebraMap_of_semilinear_equiv (c : k') : J.symm (algebraMap k' L' c) = algebraMap k L (σ.symm c) := J.injective (by simp [hc])
theorem exists_place_comap_of_semilinear_equiv (O : Place k' L') : ∃ O' : Place k L, ∀ z, z ∈ O'.1 ↔ J z ∈ O.1 :=
  ⟨⟨O.1.comap J.toRingHom, fun c => show J _ ∈ O.1 from hc c ▸ O.2.1 _, fun ht => O.2.2 (eq_top_iff.2 fun z _ => by
    have : J.symm z ∈ O.1.comap J.toRingHom := ht ▸ ValuationSubring.mem_top _
    simpa using this)⟩, fun _ => Iff.rfl⟩
theorem exists_place_equiv : ∃ f : Place k L ≃ Place k' L', ∀ O z, J z ∈ (f O).1 ↔ z ∈ O.1 := by
  choose g hg using exists_place_comap_of_semilinear_equiv σ J hc
  choose f hf using exists_place_comap_of_semilinear_equiv σ.symm J.symm (symm_algebraMap_of_semilinear_equiv σ J hc)
  exact ⟨⟨f, g, fun O => Subtype.ext (ValuationSubring.ext _ _ fun z => by simp [hf, hg]),
    fun O => Subtype.ext (ValuationSubring.ext _ _ fun z => by simp [hf, hg])⟩, fun O z => (hf O _).trans (by simp)⟩
variable {af : Q →* RingAut L} {af' : Q →* RingAut L'} (he : ∀ d z, J (af d z) = af' d (J z))
include he
theorem exists_place_equiv_preserving_action : ∃ f : Place k L ≃ Place k' L', (∀ O z, J z ∈ (f O).1 ↔ z ∈ O.1) ∧ ∀ d O O', ProfiniteSurfaceGroupLocal.MapsPlaceTo af' d (f O) (f O') ↔ ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O' := by
  obtain ⟨f, hf⟩ := exists_place_equiv σ J hc
  refine ⟨f, hf, fun d O O' => ?_⟩
  simp only [ProfiniteSurfaceGroupLocal.MapsPlaceTo, J.surjective.forall, ← he, hf]
theorem sb_transport_eq : PlaceStabilizers k' af' = PlaceStabilizers k af := by
  obtain ⟨f, -, hf⟩ := exists_place_equiv_preserving_action σ J hc he
  ext H
  simp only [PlaceStabilizers, Set.mem_ofPred_eq, f.surjective.exists, hf]
theorem exists_ramified_places_card_eq_transport (S : Finset (Place k L)) (h : ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O) :
    ∃ S' : Finset (Place k' L'), S'.card = S.card ∧ ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af' d O O → ∃ O0 ∈ S', ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af' f O0 O := by
  obtain ⟨f, -, hf⟩ := exists_place_equiv_preserving_action σ J hc he
  refine ⟨S.map f.toEmbedding, Finset.card_map _, fun O d a b => ?_⟩
  obtain ⟨O, rfl⟩ := f.surjective O
  obtain ⟨O0, c, g, e⟩ := h O d a ((hf ..).1 b)
  exact ⟨f O0, Finset.mem_map_of_mem _ c, g, (hf ..).2 e⟩
theorem map_mem_fixedField_of_equivariant (V : Subgroup Q) {z : L} (h : z ∈ fx k af V) : J z ∈ fx k' af' V := by
  have : fx k af V ≤ ((fx k' af' V).toSubfield.comap J.toRingHom).toIntermediateField fun c => show J _ ∈ fx k' af' V from hc c ▸ IntermediateField.algebraMap_mem _ _ :=
    adjoin_le_iff.2 fun y hy => subset_adjoin k' _ fun d hd => (he d y).symm.trans (congrArg J (hy d hd))
  exact this h
theorem map_mem_fx_iff (V : Subgroup Q) (z : L) : J z ∈ fx k' af' V ↔ z ∈ fx k af V :=
  ⟨fun h => by simpa using map_mem_fixedField_of_equivariant σ.symm J.symm (symm_algebraMap_of_semilinear_equiv σ J hc) (af' := af) (fun d z => J.injective (by simp [he])) V h, map_mem_fixedField_of_equivariant σ J hc he V⟩
variable [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k']
omit he in
theorem genus_transport_constants {n : ℕ} (h : IsFunctionFieldOfGenus k L n) : IsFunctionFieldOfGenus k' L' n :=
  let _ := σ.toRingHom.toAlgebra
  genus_transport_of_ringEquiv σ.surjective J hc h
theorem gn_fx_transport_iff (V : Subgroup Q) (n : ℕ) : IsFunctionFieldOfGenus k' (fx k' af' V) n ↔ IsFunctionFieldOfGenus k (fx k af V) n := by
  let f : fx k af V →+* fx k' af' V := (J.toRingHom.comp (fx k af V).subtype).codRestrict _ fun z => map_mem_fixedField_of_equivariant σ J hc he V z.2
  let e := RingEquiv.ofBijective f ⟨f.injective, fun z => ⟨⟨J.symm z.1, (map_mem_fx_iff σ J hc he V _).1 (by simp)⟩, Subtype.ext (J.apply_symm_apply z.1)⟩⟩
  have h : ∀ c, e (algebraMap k _ c) = algebraMap k' _ (σ c) := fun c => Subtype.ext (hc c)
  exact ⟨genus_transport_constants σ.symm e.symm (symm_algebraMap_of_semilinear_equiv σ e h), genus_transport_constants σ e h⟩
end
section
variable {k k' Q : Type} [Field k] [Field k'] [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k'] [Group Q] [TopologicalSpace Q] (σ : k ≃+* k')
theorem exists_branchedGaloisCover_transport_constants (T : BranchedGaloisCover k Q) : ∃ (T' : BranchedGaloisCover k' Q) (J : T.KK ≃+* T'.KK), (∀ c, J (algebraMap k _ c) = algebraMap k' _ (σ c)) ∧ ∀ d z, J (T.af d z) = T'.af d (J z) := by
  let _ : Algebra k' T.KK := ((algebraMap k T.KK).comp σ.symm.toRingHom).toAlgebra
  have hc : ∀ c, RingEquiv.refl T.KK (algebraMap k _ c) = algebraMap k' T.KK (σ c) := fun c => congrArg (algebraMap k T.KK) (σ.symm_apply_apply c).symm
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨S, hS⟩ := T.ram
  obtain ⟨S', -, hS'⟩ := exists_ramified_places_card_eq_transport σ _ hc (af' := T.af) (fun _ _ => rfl) S hS
  exact ⟨⟨T.KK, T.af, ⟨fun d c => T.lin.1 d _, T.lin.2⟩, T.inj, ⟨n, (gn_fx_transport_iff σ _ hc (af := T.af) (fun _ _ => rfl) ⊤ n).2 hn⟩, S', hS'⟩, .refl _, hc, fun _ _ => rfl⟩
variable {T : BranchedGaloisCover k Q} {T' : BranchedGaloisCover k' Q} (J : T.KK ≃+* T'.KK) (hc : ∀ c, J (algebraMap k _ c) = algebraMap k' _ (σ c)) (he : ∀ d z, J (T.af d z) = T'.af d (J z))
include hc he
theorem ful_transport_iff (n : ℕ) : T'.IsFreeOnPlacesWithGenus n ↔ T.IsFreeOnPlacesWithGenus n := by
  obtain ⟨f, -, hf⟩ := exists_place_equiv_preserving_action σ J hc he
  simp only [BranchedGaloisCover.IsFreeOnPlacesWithGenus, gn_fx_transport_iff σ J hc he, f.surjective.forall, hf]
theorem maximal_tower_transport_constants {r : ℕ} (h : FreeGroupTowers.Max T r) : FreeGroupTowers.Max T' r := by
  obtain ⟨n, S, a, b, c, d⟩ := h
  obtain ⟨S', e, f⟩ := exists_ramified_places_card_eq_transport σ J hc he S d
  exact ⟨n, S', (gn_fx_transport_iff σ J hc he ⊤ n).2 a, Finset.card_pos.1 (e ▸ b.card_pos), e ▸ c, f⟩
theorem towerHasGroupType_transport_constants {p : ℕ} [Fact p.Prime] {P : Set ℕ} (h : TowerHasGroupType p P T) : TowerHasGroupType p P T' :=
  h.imp (fun ⟨g, a, b, c, d⟩ => ⟨g, a, b, c, (ful_transport_iff σ J hc he g).2 d⟩) fun ⟨r, a, b⟩ => ⟨r, a, maximal_tower_transport_constants σ J hc he b⟩
theorem ty_transport_iff {p : ℕ} [Fact p.Prime] {P : Set ℕ} : TowerHasGroupType p P T' ↔ TowerHasGroupType p P T :=
  ⟨towerHasGroupType_transport_constants σ.symm J.symm (symm_algebraMap_of_semilinear_equiv σ J hc) fun d z => J.injective (by simp [he]), towerHasGroupType_transport_constants σ J hc he⟩
end
end ProPGrothendieck.TowerLevels₃
