import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.ProPResidual

namespace AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
section Pre
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} {x : Fin n → F} {N : Subgroup F}
  (L : Lv x N)
theorem mem_levelPreimage_iff {D : Subgroup L.F1} {a : F} : a ∈ L.pre D ↔ ∃ h : a ∈ N, L.q ⟨a, h⟩ ∈ D :=
  ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩, fun ⟨h, h2⟩ => ⟨⟨a, h⟩, h2, rfl⟩⟩
theorem mem_pre' {D : Subgroup L.F1} (u : N) : (u : F) ∈ L.pre D ↔ L.q u ∈ D := by
  rw [mem_levelPreimage_iff]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.2, h⟩⟩
theorem pre_leN (D : Subgroup L.F1) : L.pre D ≤ N := Subgroup.map_subtype_le _
theorem pre_cj_q_eq_cj_pre (u : N) (D : Subgroup L.F1) : L.pre (cj (L.q u) D) = cj (u : F) (L.pre D) := by
  ext a
  rw [mem_cj_iff, mem_levelPreimage_iff, mem_levelPreimage_iff]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨(u⁻¹ * ⟨a, h⟩ * u).2, ?_⟩
    rw [mem_cj_iff, ← map_inv, ← map_mul, ← map_mul] at h2; exact h2
  · rintro ⟨h, h2⟩
    have ha : a ∈ N := by simpa [mul_assoc] using N.mul_mem (N.mul_mem u.2 h) (N.inv_mem u.2)
    refine ⟨ha, ?_⟩
    rw [mem_cj_iff, ← map_inv, ← map_mul, ← map_mul]; exact h2
theorem levelPreimage_inf (D D' : Subgroup L.F1) : L.pre (D ⊓ D') = L.pre D ⊓ L.pre D' := by
  ext a; simp only [mem_levelPreimage_iff, Subgroup.mem_inf]
  exact ⟨fun ⟨h, a, b⟩ => ⟨⟨h, a⟩, h, b⟩, fun ⟨⟨h, a⟩, _, b⟩ => ⟨h, a, b⟩⟩
theorem levelPreimage_mono {D D' : Subgroup L.F1} (h : D ≤ D') : L.pre D ≤ L.pre D' :=
  Subgroup.map_mono (Subgroup.comap_mono h)
theorem levelPreimage_le_iff (hs : Function.Surjective L.q) {D D' : Subgroup L.F1} : L.pre D ≤ L.pre D' ↔ D ≤ D' := by
  refine ⟨fun h d hd => ?_, levelPreimage_mono L⟩
  obtain ⟨u, rfl⟩ := hs d
  exact (mem_pre' L u).1 (h ((mem_pre' L u).2 hd))
theorem levelPreimage_inj (hs : Function.Surjective L.q) {D D' : Subgroup L.F1} : L.pre D = L.pre D' ↔ D = D' := by
  simp only [le_antisymm_iff, levelPreimage_le_iff L hs]
theorem levelPreimage_top : L.pre ⊤ = N := by ext a; simp [mem_levelPreimage_iff]
theorem levelPreimage_bot {p : ℕ} (h : ProfiniteSurfaceGroupLocal.Up p N L.q) : L.pre ⊥ = Op p N := Nq_eq_Op_of_Up h
theorem proPResidual_le_levelPreimage {p : ℕ} (h : ProfiniteSurfaceGroupLocal.Up p N L.q) (D : Subgroup L.F1) : Op p N ≤ L.pre D :=
  levelPreimage_bot L h ▸ levelPreimage_mono L bot_le
theorem pre_nz (hs : Function.Surjective L.q) (D : Subgroup L.F1) : L.pre (nz D) = N ⊓ nz (L.pre D) := by
  ext a
  rw [mem_levelPreimage_iff, Subgroup.mem_inf]
  refine ⟨fun ⟨h, h2⟩ => ⟨h, ?_⟩, fun ⟨h, h2⟩ => ⟨h, ?_⟩⟩
  · rw [mem_normaliser_iff_conj_eq] at h2 ⊢; rw [← pre_cj_q_eq_cj_pre L ⟨a, h⟩, h2]
  · rw [mem_normaliser_iff_conj_eq] at h2 ⊢; rw [← levelPreimage_inj L hs, pre_cj_q_eq_cj_pre L ⟨a, h⟩]; exact h2
theorem pre_closed (hN : IsClosed (N : Set F)) (hq : Continuous L.q) {D : Subgroup L.F1}
    (hD : IsClosed (D : Set L.F1)) : IsClosed (L.pre D : Set F) :=
  hN.isClosedEmbedding_subtypeVal.isClosedMap _ (hD.preimage hq)
end Pre
section CE
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] (π : E →* Γ)
theorem mem_cE_iff {e : E} {X : Subgroup π.ker} {a : π.ker} : a ∈ cE π e X ↔ MulAut.conjNormal e⁻¹ a ∈ X := by
  rw [cE, map_inv]; exact Subgroup.mem_map_equiv
theorem conjNormal_mem_cE_iff (e : E) {X : Subgroup π.ker} {a : π.ker} : MulAut.conjNormal e a ∈ cE π e X ↔ a ∈ X := by
  rw [mem_cE_iff, map_inv]; simp
theorem cE_coe_eq_cj (s : π.ker) (X : Subgroup π.ker) : cE π (s : E) X = cj s X := by
  rw [cE, MulAut.conjNormal_val]; rfl
theorem cE_one_left (X : Subgroup π.ker) : cE π 1 X = X := by ext a; simp [mem_cE_iff]
theorem cE_mul_left (e f : E) (X : Subgroup π.ker) : cE π (e * f) X = cE π e (cE π f X) := by
  ext a; simp [mem_cE_iff]
theorem cE_inv_cE (e : E) (X : Subgroup π.ker) : cE π e⁻¹ (cE π e X) = X := by
  rw [← cE_mul_left, inv_mul_cancel, cE_one_left]
theorem cE_cE_inv (e : E) (X : Subgroup π.ker) : cE π e (cE π e⁻¹ X) = X := by
  rw [← cE_mul_left, mul_inv_cancel, cE_one_left]
theorem cE_le_cE_iff {e : E} {X Y : Subgroup π.ker} : cE π e X ≤ cE π e Y ↔ X ≤ Y :=
  Subgroup.map_le_map_iff_of_injective (MulAut.conjNormal e : MulAut π.ker).injective
theorem cE_eq_cE_iff {e : E} {X Y : Subgroup π.ker} : cE π e X = cE π e Y ↔ X = Y := by
  simp only [le_antisymm_iff, cE_le_cE_iff]
theorem cE_inf_distrib (e : E) (X Y : Subgroup π.ker) : cE π e (X ⊓ Y) = cE π e X ⊓ cE π e Y := by
  ext a; simp only [mem_cE_iff, Subgroup.mem_inf]
theorem cE_sup_distrib (e : E) (X Y : Subgroup π.ker) : cE π e (X ⊔ Y) = cE π e X ⊔ cE π e Y := Subgroup.map_sup _ _ _
theorem cE_cj_eq_cj_conjNormal (e : E) (f : π.ker) (X : Subgroup π.ker) :
    cE π e (cj f X) = cj (MulAut.conjNormal e f) (cE π e X) := by
  rw [← cE_coe_eq_cj, ← cE_coe_eq_cj, ← cE_mul_left, ← cE_mul_left, MulAut.conjNormal_apply, inv_mul_cancel_right]
theorem mem_extNormaliser_iff_conj_eq {e : E} {X : Subgroup π.ker} : e ∈ MarkedGraphOfGroups.ExtensionNormaliser π X ↔ cE π e X = X := by
  have h : ∀ Y : Subgroup π.ker, cj e (Y.map π.ker.subtype) = (cE π e Y).map π.ker.subtype := fun Y => by
    rw [cj, cE, Subgroup.map_map, Subgroup.map_map]; congr 1
  rw [MarkedGraphOfGroups.ExtensionNormaliser, mem_normaliser_iff_conj_eq, h, (Subgroup.map_injective π.ker.subtype_injective).eq_iff]
theorem coe_NE {s : π.ker} {X : Subgroup π.ker} : (s : E) ∈ MarkedGraphOfGroups.ExtensionNormaliser π X ↔ s ∈ nz X := by
  rw [mem_extNormaliser_iff_conj_eq, cE_coe_eq_cj, mem_normaliser_iff_conj_eq]
variable [TopologicalSpace E] [IsTopologicalGroup E]
theorem continuous_conjNormal_ker₂ (e : E) : Continuous (MulAut.conjNormal e : MulAut π.ker) :=
  ((IsTopologicalGroup.continuous_conj e).comp continuous_subtype_val).subtype_mk _
theorem cE_Op_comm {l : ℕ} (e : E) (N : Subgroup π.ker) : cE π e (Op l N) = Op l (cE π e N) := by
  have key : ∀ (f : E) (N : Subgroup π.ker), cE π f (Op l N) ≤ Op l (cE π f N) := by
    rintro f N _ ⟨a, ha, rfl⟩
    exact map_mem_proPResidual (MulAut.conjNormal f : MulAut π.ker).toMonoidHom (continuous_conjNormal_ker₂ π f) rfl ha
  refine le_antisymm (key e N) ?_
  rw [← cE_le_cE_iff π (e := e⁻¹), cE_inv_cE]
  simpa [cE_inv_cE] using key e⁻¹ (cE π e N)
theorem isOpen_cE (e : E) {X : Subgroup π.ker} (h : IsOpen (X : Set π.ker)) : IsOpen (cE π e X : Set π.ker) := by
  have : (cE π e X : Set π.ker) = (MulAut.conjNormal e⁻¹ : MulAut π.ker) ⁻¹' X := Set.ext fun a => mem_cE_iff π
  rw [this]; exact h.preimage (continuous_conjNormal_ker₂ π _)
end CE
end
end AbsoluteGrothendieck.LevelTreeComparison.Ba
