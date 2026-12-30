import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GaloisDescent
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
open Matrix NumberField Topology Function
namespace ArtinAllFields.Cx
open Ch
variable {p N : ℕ} {K L M : Type} [Field K] [Field L] [Field M] (i : K →+* L) (j : L →+* M)

@[simp] theorem below_id (w : Pl K) : below (.id K) w = w := rfl
theorem below_comp (w : Pl M) : below (j.comp i) w = below i (below j w) := rfl
@[simp] theorem vertexEmbeddingMap_id (v : SubspaceFlagVertex K N) : vertexEmbeddingMap (.id K) v = v := Vx.ext rfl (by simp [vertexEmbeddingMap])
theorem vertexEmbeddingMap_comp (v : SubspaceFlagVertex K N) : vertexEmbeddingMap (j.comp i) v = vertexEmbeddingMap j (vertexEmbeddingMap i v) :=
  Vx.ext rfl (by simp [vertexEmbeddingMap, Set.image_image, FieldEmbedding.subspaceBaseChange_comp])
theorem vertexEmbeddingMap_smul (γ : GeneralLinearOver K N) (v : SubspaceFlagVertex K N) : vertexEmbeddingMap i (γ • v) = generalLinearEmbeddingMap i γ • vertexEmbeddingMap i v :=
  Vx.ext (map_mul (generalLinearEmbeddingMap i) γ v.g) (Set.image_comm (FieldEmbedding.subspaceBaseChange_move i γ))
theorem vertexEmbeddingMap_injective : Injective (vertexEmbeddingMap (N := N) i) := fun _ _ e =>
  Vx.ext (GeneralLinearGroup.ext fun k l => i.injective (congrArg (·.g k l) e)) ((FieldEmbedding.subspaceBaseChange_injective i).image_injective (congrArg Vx.fl e))
theorem bd_vertexEmbeddingMap (s : List (SubspaceFlagVertex K N)) : (tits L N).bd (s.map (vertexEmbeddingMap i)) ↔ (tits K N).bd s := by
  have inj := FieldEmbedding.subspaceBaseChange_injective (N := N) i
  have H (F : CoordSubspace K N) : subspaceBaseChange i F ≠ ⊥ ∧ subspaceBaseChange i F ≠ ⊤ ∧ Shares (s.map (vertexEmbeddingMap i)) (subspaceBaseChange i F) ↔ F ≠ ⊥ ∧ F ≠ ⊤ ∧ Shares s F :=
    (inj.ne_iff' (by simp)).and ((inj.ne_iff' (by simp)).and (List.forall_mem_map.trans (forall₂_congr fun _ _ => inj.mem_set_image)))
  cases s with
  | nil => simpa [tits, Shares] using (FieldEmbedding.exists_proper_iff (K := L) (N := N)).trans (FieldEmbedding.exists_proper_iff (K := K)).symm
  | cons v s =>
    refine ⟨fun ⟨F, h⟩ => ?_, fun ⟨F, h⟩ => ⟨_, (H F).2 h⟩⟩
    obtain ⟨F, -, rfl⟩ := h.2.2 _ List.mem_cons_self
    exact ⟨F, (H F).1 h⟩

variable [NumberField K] [NumberField L] (T : Set (Pl K))

theorem below_surjective : Surjective (below i) := FieldEmbedding.exists_above i
theorem below_wild : below i ⁻¹' wild p K = wild p L :=
  Set.ext fun w => iff_of_eq (congrArg (· ∈ w.asIdeal) (map_natCast (RingOfIntegers.mapRingHom i) p))
theorem isClosedEmbedding_finiteAdeleEmbeddingMap : IsClosedEmbedding (finiteAdeleEmbeddingMap i) := FieldEmbedding.closed i
theorem isClosedEmbedding_adelicGeneralLinearMap : IsClosedEmbedding (adelicGeneralLinearMap (N := N) i) := (FieldEmbedding.closed i).generalLinearGroup_map
theorem finiteAdeleEmbeddingMap_idem : finiteAdeleEmbeddingMap i (idem T) = idem (below i ⁻¹' T) := FieldEmbedding.map_idem i T
theorem finiteAdeleEmbeddingMap_mem_ints_iff {x : Af K} : finiteAdeleEmbeddingMap i x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ L ↔ x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := FieldEmbedding.finiteAdeleEmbeddingMap_mem_integers_iff i
theorem adelicGeneralLinearMap_part (a : GA K N) : adelicGeneralLinearMap i (part T a) = part (below i ⁻¹' T) (adelicGeneralLinearMap i a) := by simp [part, FieldEmbedding.adelicGeneralLinearMap_mix]
theorem ideleMap_part (a : (Af K)ˣ) : ideleMap i (part T a) = part (below i ⁻¹' T) (ideleMap i a) :=
  (FieldEmbedding.ideleMap_mix i T a 1).trans (by rw [map_one]; rfl)
theorem adelicGeneralLinearMap_mem_cong {a : GA K N} : adelicGeneralLinearMap i a ∈ cong p L N ↔ a ∈ cong p K N := FieldEmbedding.map_mem_cong i
theorem IsClassFn.comp_ideleMap {Y : Type} {la : (Af L)ˣ → Y} (h : IsClassFn (below i ⁻¹' T) la) : IsClassFn T (la ∘ ideleMap i) := by
  refine ⟨h.smooth.comp_continuous ((continuous_finiteAdeleEmbeddingMap i).units_map _), fun x u => ?_, fun x u hu => ?_⟩
  · rw [Function.comp_apply, map_mul, FieldEmbedding.ideleMap_princ]; exact h.princ _ _
  · rw [Function.comp_apply, map_mul, ideleMap_part]; exact h.unram _ _ fun w hw => (FieldEmbedding.val_eq_one_iff i w _).2 (hu _ hw)

section
variable {i} {X : Side p K} {Y : Side p L} (h : below i ⁻¹' X.P = Y.P)
include h
theorem adelicGeneralLinearMap_nat (a : GA K N) : adelicGeneralLinearMap i (X.nat a) = Y.nat (adelicGeneralLinearMap i a) := (FieldEmbedding.adelicGeneralLinearMap_mix i X.P (contra a) a).trans (by rw [h]; rfl)
theorem adelicGeneralLinearMap_emb (γ : GeneralLinearOver K N) : adelicGeneralLinearMap i (X.emb γ) = Y.emb (generalLinearEmbeddingMap i γ) := (adelicGeneralLinearMap_nat h _).trans (congrArg Y.nat (FieldEmbedding.adelicGeneralLinearMap_rat i γ))
theorem cls_adelicGeneralLinearMap (a : GA K N) : Y.cls (adelicGeneralLinearMap i a) = ideleMap i (X.cls a) :=
  (congrArg GeneralLinearGroup.det (adelicGeneralLinearMap_nat h a).symm).trans (GeneralLinearGroup.map_det _ _)
theorem isTri_adelicGeneralLinearMap {b : GA K N} {t} : Y.IsTri (adelicGeneralLinearMap i b) (ideleMap i ∘ t) ↔ X.IsTri b t := by
  rw [Side.IsTri, ← FieldEmbedding.adelicGeneralLinearMap_diag, ← adelicGeneralLinearMap_nat h]
  exact forall₃_congr fun _ _ _ => (FieldEmbedding.finiteAdeleEmbeddingMap_injective i).eq_iff
end

end ArtinAllFields.Cx
