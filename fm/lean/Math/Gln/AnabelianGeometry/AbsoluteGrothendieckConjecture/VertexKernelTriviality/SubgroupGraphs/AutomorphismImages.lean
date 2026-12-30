import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.ThreeLevels.Main

namespace AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
section
variable {F : Type} [Group F]

theorem mem_autImage_iff {φ : MulAut F} {X : Subgroup F} {y : F} : y ∈ cA φ X ↔ φ⁻¹ y ∈ X := by
  unfold cA
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa using hz
  · intro h; exact ⟨_, h, by simp⟩
theorem apply_mem_autImage_iff {φ : MulAut F} {X : Subgroup F} {y : F} : φ y ∈ cA φ X ↔ y ∈ X := by
  rw [mem_autImage_iff]; simp
theorem autImage_mul (φ ψ : MulAut F) (X : Subgroup F) : cA (φ * ψ) X = cA φ (cA ψ X) := by
  ext y; simp [mem_autImage_iff]
theorem autImage_one (X : Subgroup F) : cA 1 X = X := by
  ext y; simp [mem_autImage_iff]
theorem autImage_inv_autImage (φ : MulAut F) (X : Subgroup F) : cA φ⁻¹ (cA φ X) = X := by
  rw [← autImage_mul, inv_mul_cancel, autImage_one]
theorem autImage_autImage_inv (φ : MulAut F) (X : Subgroup F) : cA φ (cA φ⁻¹ X) = X := by
  rw [← autImage_mul, mul_inv_cancel, autImage_one]
theorem autImage_inj {φ : MulAut F} {X Y : Subgroup F} (h : cA φ X = cA φ Y) : X = Y := by
  rw [← autImage_inv_autImage φ X, h, autImage_inv_autImage]
theorem autImage_mono (φ : MulAut F) {X Y : Subgroup F} (h : X ≤ Y) : cA φ X ≤ cA φ Y := Subgroup.map_mono h
theorem autImage_sup (φ : MulAut F) (X Y : Subgroup F) : cA φ (X ⊔ Y) = cA φ X ⊔ cA φ Y := Subgroup.map_sup _ _ _
theorem autImage_inf (φ : MulAut F) (X Y : Subgroup F) : cA φ (X ⊓ Y) = cA φ X ⊓ cA φ Y := by
  ext y; simp [mem_autImage_iff]
theorem preserves_iff_autImage_eq {φ : MulAut F} {N : Subgroup F} : PreservesSubgroup φ N ↔ cA φ N = N := by
  constructor
  · intro h
    ext y
    rw [mem_autImage_iff, ← h (φ⁻¹ y)]; simp
  · intro h f
    conv_lhs => rw [← h]
    exact apply_mem_autImage_iff
theorem preserves_subgroup_one (N : Subgroup F) : PreservesSubgroup (1 : MulAut F) N := fun _ => Iff.rfl
theorem preserves_subgroup_mul {φ ψ : MulAut F} {N : Subgroup F} (h : PreservesSubgroup φ N) (h' : PreservesSubgroup ψ N) : PreservesSubgroup (φ * ψ) N :=
  fun f => (h (ψ f)).trans (h' f)
theorem preserves_subgroup_inv {φ : MulAut F} {N : Subgroup F} (h : PreservesSubgroup φ N) : PreservesSubgroup φ⁻¹ N := fun f => by
  rw [← h (φ⁻¹ f)]; simp
theorem preserves_subgroup_pow {φ : MulAut F} {N : Subgroup F} (h : PreservesSubgroup φ N) (i : ℕ) : PreservesSubgroup (φ ^ i) N := by
  induction i with
  | zero => rw [pow_zero]; exact preserves_subgroup_one N
  | succ i ih => rw [pow_succ]; exact preserves_subgroup_mul ih h
theorem autImage_conj (f : F) (X : Subgroup F) : cA (MulAut.conj f) X = cj f X := rfl
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {p : ℕ}

theorem autImage_normalizer (φ : MulAut F) (X : Subgroup F) : cA φ (SubgroupNormaliser X) = SubgroupNormaliser (cA φ X) := by
  ext y
  rw [mem_autImage_iff, mem_Nm_iff_cj_eq, mem_Nm_iff_cj_eq]
  have e : cA φ (cj (φ⁻¹ y) X) = cj y (cA φ X) := by rw [cA_cj_eq_cj_cA]; simp
  rw [← e]
  exact ⟨fun h => by rw [h], autImage_inj⟩
theorem preserves_normalizer {φ : MulAut F} {N : Subgroup F} (h : PreservesSubgroup φ N) : PreservesSubgroup φ (SubgroupNormaliser N) := by
  rw [preserves_iff_autImage_eq] at h ⊢; rw [autImage_normalizer, h]
theorem preserves_conj_iff_mem_normalizer {f : F} {N : Subgroup F} : PreservesSubgroup (MulAut.conj f) N ↔ f ∈ SubgroupNormaliser N := by
  rw [preserves_iff_autImage_eq, autImage_conj, mem_Nm_iff_cj_eq]
theorem apply_mem_pResidual_autImage {φ : MulAut F} (hc : Continuous φ) {N : Subgroup F} {y : F} (hy : y ∈ LevelTreeComparison.Op p N) :
    φ y ∈ LevelTreeComparison.Op p (cA φ N) := by
  obtain ⟨hyN, hV⟩ := mem_memProPResidual_iff.1 hy
  refine mem_memProPResidual_iff.2 ⟨apply_mem_autImage_iff.2 hyN, fun V h1 h2 h3 => ?_⟩
  let ψ : N →* cA φ N := (φ.toMonoidHom.comp N.subtype).codRestrict (cA φ N) fun u => apply_mem_autImage_iff.2 u.2
  have hs : Function.Surjective ψ := fun u => ⟨⟨φ⁻¹ u, mem_autImage_iff.1 u.2⟩, Subtype.ext (by simp [ψ])⟩
  have hc' : Continuous ψ := Continuous.subtype_mk (hc.comp continuous_subtype_val) _
  exact hV (V.comap ψ) (h1.comap ψ) (h2.preimage hc') (by rwa [Subgroup.index_comap_of_surjective _ hs])
theorem continuous_mulAut_inv_of_compact [CompactSpace F] [T2Space F] {φ : MulAut F} (hc : Continuous φ) :
    Continuous (φ⁻¹ : MulAut F) := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hc
variable [CompactSpace F] [T2Space F]
theorem autImage_pResidual {φ : MulAut F} (hc : Continuous φ) (N : Subgroup F) :
    cA φ (LevelTreeComparison.Op p N) = LevelTreeComparison.Op p (cA φ N) := by
  ext y
  rw [mem_autImage_iff]
  constructor
  · intro h; simpa using apply_mem_pResidual_autImage hc h
  · intro h
    have := apply_mem_pResidual_autImage (continuous_mulAut_inv_of_compact hc) h
    rwa [autImage_inv_autImage] at this
theorem autImage_pResidual_of_preserves {φ : MulAut F} (hc : Continuous φ) {N : Subgroup F} (h : PreservesSubgroup φ N) :
    cA φ (LevelTreeComparison.Op p N) = LevelTreeComparison.Op p N := by rw [autImage_pResidual hc, preserves_iff_autImage_eq.1 h]
theorem autImage_stabiliserImage {φ : MulAut F} (hc : Continuous φ) (N X : Subgroup F) :
    cA φ (Im p N X) = Im p (cA φ N) (cA φ X) := by
  unfold Im
  rw [autImage_sup, autImage_inf, autImage_pResidual hc]
  exact congrArg (fun Y : Subgroup F => cA φ N ⊓ Y ⊔ LevelTreeComparison.Op p (cA φ N)) (autImage_normalizer φ X)
theorem stabiliserImage_autImage_of_preserves {φ : MulAut F} (hc : Continuous φ) {N : Subgroup F} (h : PreservesSubgroup φ N) (X : Subgroup F) :
    Im p N (cA φ X) = cA φ (Im p N X) := by rw [autImage_stabiliserImage hc, preserves_iff_autImage_eq.1 h]
omit [CompactSpace F] [T2Space F] in
theorem vertexKernel_autImage {φ : MulAut F} (hc : Continuous φ) {N V : Subgroup F} {s : F} (h : CentralisesModProPResidual p N V s) :
    CentralisesModProPResidual p (cA φ N) (cA φ V) (φ s) := by
  refine ⟨?_, fun d hd => ?_⟩
  · show φ s ∈ SubgroupNormaliser (cA φ N)
    rw [← autImage_normalizer]; exact apply_mem_autImage_iff.2 h.1
  · simpa using apply_mem_pResidual_autImage hc (h.2 _ (mem_autImage_iff.1 hd))
omit [CompactSpace F] [T2Space F] in
theorem vertexKernel_autImage_of_preserves {φ : MulAut F} (hc : Continuous φ) {N V : Subgroup F} (hN : PreservesSubgroup φ N) {s : F} (h : CentralisesModProPResidual p N V s) :
    CentralisesModProPResidual p N (cA φ V) (φ s) := by
  have := vertexKernel_autImage hc h
  rwa [preserves_iff_autImage_eq.1 hN] at this
theorem rank_autImage [Fact p.Prime] {φ : MulAut F} (hc : Continuous φ) {O V : Subgroup F} {m : ℕ} (h : HasCharacterRank p O V m) :
    HasCharacterRank p (cA φ O) (cA φ V) m := by
  unfold HasCharacterRank at h ⊢
  rw [← h]
  let ψ : V ≃* cA φ V := φ.subgroupMap V
  have c1 : Continuous ψ := Continuous.subtype_mk (hc.comp continuous_subtype_val) _
  have c2 : Continuous ψ.symm := Continuous.subtype_mk ((continuous_mulAut_inv_of_compact hc).comp continuous_subtype_val) _
  refine Nat.card_congr ⟨fun χ => ⟨χ.1.comp ψ.toMonoidHom, χ.2.1.comp_continuous c1, fun d hd =>
      χ.2.2 (ψ d) (apply_mem_autImage_iff.2 hd)⟩, fun χ => ⟨χ.1.comp ψ.symm.toMonoidHom, χ.2.1.comp_continuous c2,
      fun d hd => χ.2.2 (ψ.symm d) (mem_autImage_iff.1 hd)⟩, fun χ => Subtype.ext ?_, fun χ => Subtype.ext ?_⟩
  · ext d; simp
  · ext d; simp
omit [CompactSpace F] [T2Space F]
variable {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E}
theorem operator_inclusion_eq_conj (o : OperatorSystem E κ ι) (f : F) : κ (ι f) = MulAut.conj f := MulEquiv.ext fun y => o.inn f y
theorem autImage_operator_inclusion (o : OperatorSystem E κ ι) (f : F) (X : Subgroup F) : cA (κ (ι f)) X = cj f X := by
  rw [operator_inclusion_eq_conj o]; rfl
theorem preserves_operator_inclusion_iff (o : OperatorSystem E κ ι) {f : F} {N : Subgroup F} : PreservesSubgroup (κ (ι f)) N ↔ f ∈ SubgroupNormaliser N := by
  rw [operator_inclusion_eq_conj o, preserves_conj_iff_mem_normalizer]
theorem autImage_operator_mul (e e' : E) (X : Subgroup F) : cA (κ (e * e')) X = cA (κ e) (cA (κ e') X) := by
  rw [map_mul, autImage_mul]

end
end AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
