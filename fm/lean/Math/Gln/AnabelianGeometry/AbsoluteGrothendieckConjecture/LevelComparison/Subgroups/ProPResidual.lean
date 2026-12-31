import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.IdentificationStatements

namespace AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
section Cj
variable {F : Type} [Group F]
theorem mem_cj_iff {f : F} {X : Subgroup F} {a : F} : a ∈ cj f X ↔ f⁻¹ * a * f ∈ X :=
  ⟨by rintro ⟨b, hb, rfl⟩; simpa [mul_assoc] using hb, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
theorem mul_mul_inv_mem_conjSubgroup {X : Subgroup F} {a : F} (f : F) (h : a ∈ X) : f * a * f⁻¹ ∈ cj f X :=
  mem_cj_iff.2 (by simpa [mul_assoc] using h)
theorem cj_one_left (X : Subgroup F) : cj 1 X = X := by ext a; simp [mem_cj_iff]
theorem cj_mul_left (f g : F) (X : Subgroup F) : cj (f * g) X = cj f (cj g X) := by
  ext a; simp [mem_cj_iff, mul_assoc]
theorem cj_inv_cj₂ (f : F) (X : Subgroup F) : cj f⁻¹ (cj f X) = X := by rw [← cj_mul_left, inv_mul_cancel, cj_one_left]
theorem cj_cj_inv₂ (f : F) (X : Subgroup F) : cj f (cj f⁻¹ X) = X := by rw [← cj_mul_left, mul_inv_cancel, cj_one_left]
theorem cj_le_cj_iff {f : F} {X Y : Subgroup F} : cj f X ≤ cj f Y ↔ X ≤ Y :=
  Subgroup.map_le_map_iff_of_injective (MulAut.conj f).injective
theorem cj_eq_cj_iff {f : F} {X Y : Subgroup F} : cj f X = cj f Y ↔ X = Y := by
  simp only [le_antisymm_iff, cj_le_cj_iff]
theorem cj_inf_distrib (f : F) (X Y : Subgroup F) : cj f (X ⊓ Y) = cj f X ⊓ cj f Y := by ext a; simp [mem_cj_iff]
theorem cj_sup_distrib (f : F) (X Y : Subgroup F) : cj f (X ⊔ Y) = cj f X ⊔ cj f Y := Subgroup.map_sup _ _ _
theorem mem_normaliser_iff_conj_eq {s : F} {X : Subgroup F} : s ∈ nz X ↔ cj s X = X := by
  rw [← inv_mem_iff, nz, Subgroup.mem_normalizer_iff, SetLike.ext_iff]
  simp only [mem_cj_iff, inv_inv]
  exact ⟨fun h a => (h a).symm, fun h a => (h a).symm⟩
theorem cj_eq_self_of_mem {s : F} {X : Subgroup F} (h : s ∈ X) : cj s X = X := mem_normaliser_iff_conj_eq.1 (Subgroup.le_normalizer h)
theorem conj_mem_of_mem_normaliser₂ {s a : F} {X : Subgroup F} (h : s ∈ nz X) (ha : a ∈ X) : s * a * s⁻¹ ∈ X := by
  rw [← mem_normaliser_iff_conj_eq.1 h]; exact mul_mul_inv_mem_conjSubgroup s ha
theorem cj_nz_comm (f : F) (X : Subgroup F) : cj f (nz X) = nz (cj f X) := by
  ext a
  rw [mem_cj_iff, mem_normaliser_iff_conj_eq, mem_normaliser_iff_conj_eq, ← cj_eq_cj_iff (f := f), ← cj_mul_left, ← cj_mul_left]
  simp [mul_assoc]
end Cj
section Op
variable {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
omit [IsTopologicalGroup F] in
theorem mem_proPResidual_iff {N : Subgroup F} {a : F} : a ∈ Op p N ↔ ∃ h : a ∈ N, ∀ V : Subgroup N, V.Normal →
    IsOpen (V : Set N) → (∃ b : ℕ, V.index = p ^ b) → (⟨a, h⟩ : N) ∈ V := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, fun V h1 h2 h3 => (Subgroup.mem_iInf.1 hu) ⟨V, h1, h2, h3⟩⟩
  · rintro ⟨h, hV⟩
    exact ⟨⟨a, h⟩, Subgroup.mem_iInf.2 fun V => hV V.1 V.2.1 V.2.2.1 V.2.2.2, rfl⟩
omit [IsTopologicalGroup F] in
theorem proPResidual_le₂ (N : Subgroup F) : Op p N ≤ N := Subgroup.map_subtype_le _
omit [IsTopologicalGroup F] in
theorem mem_proPResidual_iff_map_eq_one {N : Subgroup F} {F1 : Type} [Group F1] [TopologicalSpace F1] {q : N →* F1} (h : ProfiniteSurfaceGroupLocal.Up p N q)
    (u : N) : (u : F) ∈ Op p N ↔ q u = 1 := by
  rw [mem_proPResidual_iff, h.2.2]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.2, h⟩⟩
omit [IsTopologicalGroup F] in
theorem Nq_eq_Op_of_Up {N : Subgroup F} {F1 : Type} [Group F1] [TopologicalSpace F1] {q : N →* F1} (h : ProfiniteSurfaceGroupLocal.Up p N q) :
    ProfiniteSurfaceGroupLocal.QuotientKernel q = Op p N := by
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩; exact (mem_proPResidual_iff_map_eq_one h u).2 hu
  · intro ha; exact ⟨⟨a, proPResidual_le₂ N ha⟩, (mem_proPResidual_iff_map_eq_one h ⟨a, _⟩).1 ha, rfl⟩
theorem isClosed_proPResidual₂ {N : Subgroup F} (hN : IsClosed (N : Set F)) : IsClosed (Op p N : Set F) := by
  refine hN.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun V => V.1.isClosed_of_isOpen V.2.2.1
omit [IsTopologicalGroup F] in
theorem map_mem_proPResidual {F' : Type} [Group F'] [TopologicalSpace F'] {N : Subgroup F} {N' : Subgroup F'} (φ : F →* F')
    (hφ : Continuous φ) (hs : N.map φ = N') {a : F} (ha : a ∈ Op p N) : φ a ∈ Op p N' := by
  subst hs
  obtain ⟨h, hV⟩ := mem_proPResidual_iff.1 ha
  refine mem_proPResidual_iff.2 ⟨⟨a, h, rfl⟩, fun V h1 h2 h3 => ?_⟩
  have hc : Continuous (φ.subgroupMap N) := (hφ.comp continuous_subtype_val).subtype_mk _
  exact hV (V.comap (φ.subgroupMap N)) (h1.comap _) (h2.preimage hc)
    (by rwa [Subgroup.index_comap_of_surjective _ (φ.subgroupMap_surjective N)])
theorem cj_Op_comm (f : F) (N : Subgroup F) : cj f (Op p N) = Op p (cj f N) := by
  have key : ∀ (f : F) (N : Subgroup F), cj f (Op p N) ≤ Op p (cj f N) := by
    rintro f N _ ⟨a, ha, rfl⟩
    exact map_mem_proPResidual (MulAut.conj f).toMonoidHom (IsTopologicalGroup.continuous_conj f) rfl ha
  refine le_antisymm (key f N) ?_
  rw [← cj_le_cj_iff (f := f⁻¹), cj_inv_cj₂]
  simpa [cj_inv_cj₂] using key f⁻¹ (cj f N)
theorem cj_Op_of_mem_nz {s : F} {N : Subgroup F} (h : s ∈ nz N) : cj s (Op p N) = Op p N := by
  rw [cj_Op_comm, mem_normaliser_iff_conj_eq.1 h]
theorem normaliser_le_normaliser_proPResidual (N : Subgroup F) : nz N ≤ nz (Op p N) := fun _ h => mem_normaliser_iff_conj_eq.2 (cj_Op_of_mem_nz h)
theorem conj_mem_proPResidual {s a : F} {N : Subgroup F} (h : s ∈ nz N) (ha : a ∈ Op p N) : s * a * s⁻¹ ∈ Op p N :=
  conj_mem_of_mem_normaliser₂ (normaliser_le_normaliser_proPResidual N h) ha
theorem cj_Im_eq_Im_cj_cj (f : F) (N X : Subgroup F) : cj f (Im p N X) = Im p (cj f N) (cj f X) := by
  simp only [Im, cj_sup_distrib, cj_inf_distrib, cj_nz_comm, cj_Op_comm]
theorem Im_cj_of_mem_nz {s : F} {N : Subgroup F} (h : s ∈ nz N) (X : Subgroup F) : Im p N (cj s X) = cj s (Im p N X) := by
  rw [cj_Im_eq_Im_cj_cj, mem_normaliser_iff_conj_eq.1 h]
omit [IsTopologicalGroup F] in
theorem proPResidual_le_stabiliserImage (N X : Subgroup F) : Op p N ≤ Im p N X := le_sup_right
omit [IsTopologicalGroup F] in
theorem stabiliserImage_le (N X : Subgroup F) : Im p N X ≤ N := sup_le inf_le_left (proPResidual_le₂ N)
omit [IsTopologicalGroup F] in
theorem stabiliserImage_eq_proPResidual_iff {N X : Subgroup F} : Im p N X = Op p N ↔ N ⊓ nz X ≤ Op p N := sup_eq_right
theorem Im_cj_eq_Op_iff {s : F} {N : Subgroup F} (h : s ∈ nz N) (X : Subgroup F) :
    Im p N (cj s X) = Op p N ↔ Im p N X = Op p N := by
  rw [Im_cj_of_mem_nz h]; conv_lhs => rw [← cj_Op_of_mem_nz (p := p) h]
  exact cj_eq_cj_iff
end Op
end
end AbsoluteGrothendieck.LevelTreeComparison.Ba
