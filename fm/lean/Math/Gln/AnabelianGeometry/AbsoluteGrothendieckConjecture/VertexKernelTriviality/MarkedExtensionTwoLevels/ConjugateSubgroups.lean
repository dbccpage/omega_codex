import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupTreeDefs

namespace AbsoluteGrothendieck.VertexKernelTriviality.MarkedExtensionTwoLevels
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ nz HasCharacterRank)
noncomputable section
section
variable {F : Type} [Group F]

theorem mem_subgroup_cj {h y : F} {X : Subgroup F} : y ∈ cj h X ↔ h⁻¹ * y * h ∈ X := by
  unfold cj
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [mul_assoc] using hz
  · intro hy
    exact ⟨_, hy, by simp [mul_assoc]⟩
theorem subgroup_cj_mul (g h : F) (X : Subgroup F) : cj (g * h) X = cj g (cj h X) := by
  ext y; simp [mem_subgroup_cj, mul_assoc]
theorem subgroup_cj_one (X : Subgroup F) : cj 1 X = X := by
  ext y; simp [mem_subgroup_cj]
theorem subgroup_cj_inv_cj (g : F) (X : Subgroup F) : cj g⁻¹ (cj g X) = X := by
  rw [← subgroup_cj_mul, inv_mul_cancel, subgroup_cj_one]
theorem subgroup_cj_mono (g : F) {X Y : Subgroup F} (h : X ≤ Y) : cj g X ≤ cj g Y := Subgroup.map_mono h
theorem subgroup_eq_of_cj_eq {g : F} {X Y : Subgroup F} (h : cj g X = cj g Y) : X = Y := by
  rw [← subgroup_cj_inv_cj g X, h, subgroup_cj_inv_cj]
theorem subgroup_cj_bot (g : F) : cj g (⊥ : Subgroup F) = ⊥ := Subgroup.map_bot _
theorem subgroup_cj_sup (g : F) (X Y : Subgroup F) : cj g (X ⊔ Y) = cj g X ⊔ cj g Y := Subgroup.map_sup _ _ _
theorem subgroup_cj_inf (g : F) (X Y : Subgroup F) : cj g (X ⊓ Y) = cj g X ⊓ cj g Y := by
  ext y; simp [mem_subgroup_cj]
theorem mem_nz_iff_cj_eq {h : F} {X : Subgroup F} : h ∈ nz X ↔ cj h X = X := by
  constructor
  · intro hh
    ext y
    rw [mem_subgroup_cj]
    have := Subgroup.mem_normalizer_iff.1 hh (h⁻¹ * y * h)
    simpa [mul_assoc] using this
  · intro hh
    refine Subgroup.mem_normalizer_iff.2 fun y => ?_
    have : h * y * h⁻¹ ∈ cj h X ↔ y ∈ X := by simp [mem_subgroup_cj, mul_assoc]
    rw [hh] at this
    exact this.symm
theorem subgroup_cj_nz (g : F) (X : Subgroup F) : cj g (nz X) = nz (cj g X) := by
  ext y
  rw [mem_subgroup_cj, mem_nz_iff_cj_eq, mem_nz_iff_cj_eq, subgroup_cj_mul, subgroup_cj_mul]
  constructor
  · intro h
    have := congrArg (cj g) h
    rwa [← subgroup_cj_mul g g⁻¹, mul_inv_cancel, subgroup_cj_one] at this
  · intro h
    rw [h, subgroup_cj_inv_cj]
def invConjHomOfConjEq (h : F) {X Y : Subgroup F} (hX : cj h X = Y) : Y →* X where
  toFun := fun y : Y => ⟨h⁻¹ * y * h, mem_subgroup_cj.1 (hX ▸ y.2)⟩
  map_one' := by ext; simp
  map_mul' := fun a b => by ext; simp [mul_assoc]
end

variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem continuous_conj_of_cj_eq (h : F) {X Y : Subgroup F} (hX : cj h X = Y) : Continuous (invConjHomOfConjEq h hX) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

theorem Op_le_self (N : Subgroup F) : LevelTreeComparison.Op p N ≤ N := Subgroup.map_subtype_le _

theorem conj_mem_Op_of_mem_nz {N : Subgroup F} {h d : F} (hh : h ∈ nz N) (hd : d ∈ LevelTreeComparison.Op p N) : h⁻¹ * d * h ∈ LevelTreeComparison.Op p N := by
  obtain ⟨e, he, rfl⟩ := hd
  have hN := mem_nz_iff_cj_eq.1 hh
  refine ⟨invConjHomOfConjEq h hN e, ?_, rfl⟩
  simp only [SetLike.mem_coe, Subgroup.mem_iInf] at he ⊢
  rintro ⟨V, h1, h2, a, h3⟩
  have hs : Function.Surjective (invConjHomOfConjEq h hN) := fun y =>
    ⟨⟨h * y * h⁻¹, conj_mem_of_mem_normaliser₃ hh y.2⟩, by ext; simp [invConjHomOfConjEq, mul_assoc]⟩
  exact he ⟨V.comap (invConjHomOfConjEq h hN), h1.comap _, h2.preimage (continuous_conj_of_cj_eq h hN), a, by
    rw [Subgroup.index_comap_of_surjective _ hs, h3]⟩

theorem cj_Op_eq_self_of_mem_nz {N : Subgroup F} {h : F} (hh : h ∈ nz N) : cj h (LevelTreeComparison.Op p N) = LevelTreeComparison.Op p N := by
  ext y
  rw [mem_subgroup_cj]
  refine ⟨fun hy => ?_, conj_mem_Op_of_mem_nz p hh⟩
  have := conj_mem_Op_of_mem_nz p ((nz N).inv_mem hh) hy
  simpa [mul_assoc] using this

theorem Im_cj_eq_cj_Im {N : Subgroup F} {h : F} (hh : h ∈ nz N) (X : Subgroup F) : Im p N (cj h X) = cj h (Im p N X) := by
  unfold Im
  rw [subgroup_cj_sup, subgroup_cj_inf, cj_Op_eq_self_of_mem_nz p hh, mem_nz_iff_cj_eq.1 hh, subgroup_cj_nz]

theorem Rk_Op_cj_of_mem_nz {N V : Subgroup F} {h : F} (hh : h ∈ nz N) {m : ℕ} (hV : HasCharacterRank p (LevelTreeComparison.Op p N) V m) :
    HasCharacterRank p (LevelTreeComparison.Op p N) (cj h V) m := by
  unfold HasCharacterRank at hV ⊢
  rw [← hV]
  have e1 : cj h V = cj h V := rfl
  have e2 : cj h⁻¹ (cj h V) = V := subgroup_cj_inv_cj h V
  refine Nat.card_congr
    { toFun := fun χ => ⟨χ.1.comp (invConjHomOfConjEq h⁻¹ e2), χ.2.1.comp_continuous (continuous_conj_of_cj_eq h⁻¹ e2), fun d hd =>
        χ.2.2 _ (conj_mem_Op_of_mem_nz p ((nz N).inv_mem hh) hd)⟩
      invFun := fun χ => ⟨χ.1.comp (invConjHomOfConjEq h e1), χ.2.1.comp_continuous (continuous_conj_of_cj_eq h e1), fun d hd =>
        χ.2.2 _ (conj_mem_Op_of_mem_nz p hh hd)⟩
      left_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 (by ext; simp [invConjHomOfConjEq, mul_assoc]))
      right_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 (by ext; simp [invConjHomOfConjEq, mul_assoc])) }

theorem mem_Cyc_conj_of_InC {z f h : F} (hh : InC z f h) : h ∈ Cyc (f * z * f⁻¹) := by
  have h1 : Subgroup.zpowers z ≤ cj f⁻¹ (Cyc (f * z * f⁻¹)) := by
    rw [Subgroup.zpowers_le, mem_subgroup_cj, inv_inv]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h2 : IsClosed ((cj f⁻¹ (Cyc (f * z * f⁻¹)) : Subgroup F) : Set F) := by
    have : ((cj f⁻¹ (Cyc (f * z * f⁻¹)) : Subgroup F) : Set F) =
        (fun y : F => f⁻¹⁻¹ * y * f⁻¹) ⁻¹' (Cyc (f * z * f⁻¹) : Set F) := by
      ext y; exact mem_subgroup_cj
    rw [this]
    exact (Subgroup.isClosed_topologicalClosure _).preimage (by fun_prop)
  have := mem_subgroup_cj.1 (Subgroup.topologicalClosure_minimal _ h1 h2 hh)
  simpa [mul_assoc] using this

theorem exists_closure_range_sup_eq_of_GenBy {A K N : Subgroup F} (hN : IsOpen (N : Set F)) (hK : K ≤ N) {m : ℕ} (h : LevelTreeComparison.GenBy A K m) :
    ∃ s : Fin m → F, Subgroup.closure (Set.range s) ⊔ N = A ⊔ N := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, le_antisymm (sup_le_sup_right ?_ _) (sup_le ?_ le_sup_right)⟩
  · rw [← hy]; exact le_trans le_sup_left (Subgroup.le_topologicalClosure _)
  · rw [← hy]
    exact Subgroup.topologicalClosure_minimal _ (sup_le_sup_left hK _)
      (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right hN))

end
end AbsoluteGrothendieck.VertexKernelTriviality.MarkedExtensionTwoLevels
