import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.Duality

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G G' : Type} [Group G] [Group G'] [Fintype G] [Fintype G'] {n : ℕ} {A B C : Type} [CommRing A]
  [CommRing B] [CommRing C]

structure Series.IsBaseChangeOf (N : Submodule B (Series G n B)) (φ : A →+* B)
    (M : Submodule A (Series G n A)) : Prop where
  eq_span : N = .span B (Series.map φ '' M)
  exists_extension : ∀ l : M →ₛₗ[φ] B, ∃ l' : N →ₗ[B] B,
    ∀ (f : M) (h : Series.map φ f.1 ∈ N), l' ⟨_, h⟩ = l f

namespace Covers
variable {φ : A →+* B} {M : Submodule A (Series G n A)} {N : Submodule B (Series G n B)}

omit [Group G] in
theorem HasProjection.exists_extension (h : HasProjection M) (l : M →ₛₗ[φ] B) :
    ∃ l' : Series G n B →ₗ[B] B, ∀ f : M, l' (Series.map φ f.1) = l f := by
  obtain ⟨ρ, m, hρ, hm⟩ := h
  obtain ⟨l', -, hl⟩ := exists_linearMap_map (m := m) (l.comp hρ.codRestrict) fun f hf =>
    (congrArg l (Subtype.ext (hm f hf))).trans l.map_zero
  exact ⟨l', fun f => by simp [hl]⟩

omit [Group G] in
theorem HasProjection.isBaseChangeOf (h : HasProjection M) (e : N = .span B (Series.map φ '' M)) :
    IsBaseChangeOf N φ M :=
  ⟨e, fun l => let ⟨l', hl⟩ := h.exists_extension l; ⟨l' ∘ₗ N.subtype, fun f _ => hl f⟩⟩

omit [Group G] [Fintype G] in
theorem apply_mem (h : IsBaseChangeOf N φ M) {V : Type} [AddCommGroup V] [Module B V]
    (F : Series G n B →ₗ[B] V) (P : Submodule B V) (hP : ∀ f ∈ M, F (Series.map φ f) ∈ P)
    {f : Series G n B} (hf : f ∈ N) : F f ∈ P :=
  Submodule.span_le (p := P.comap F) |>.2 (Set.image_subset_iff.2 hP) (h.eq_span ▸ hf)

end Covers

open Covers

namespace Cover
variable (W : Cover G n A) (φ : A →+* B)

theorem map_mem {w : Series G n A} (hw : w ∈ W.ring) : Series.map φ w ∈ (W.map φ).ring :=
  Algebra.subset_adjoin ⟨w, hw, rfl⟩

@[simp] theorem map_id : W.map (.id A) = W :=
  Cover.ext ((congrArg _ (Set.image_id _)).trans (Algebra.adjoin_eq W.ring))

theorem ring_map : IsBaseChangeOf (W.map φ).ring.toSubmodule φ W.ring.toSubmodule :=
  (hasProjection_ring W).isBaseChangeOf (W.adjoin_image_eq_span φ)

theorem map_map (ψ : B →+* C) : (W.map φ).map ψ = W.map (ψ.comp φ) := by
  refine Cover.ext (le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)) <;> rintro _ ⟨w, hw, rfl⟩
  · exact apply_mem (W.ring_map φ) .id ((W.map (ψ.comp φ)).ring.toSubmodule.comap (Series.mapₛₗ ψ))
      (fun _ hv => W.map_mem (ψ.comp φ) hv) hw
  · exact map_mem _ ψ (W.map_mem φ hw)

end Cover

theorem Covers.mem_dualizing_map {W : Cover G n A} {φ : A →+* B} {h : Series G n B} :
    h ∈ (W.map φ).dualizing ↔ ∀ w ∈ W.ring, residue (h * Series.map φ w) = 0 :=
  ⟨fun hh _ hw => hh _ (W.map_mem φ hw),
    fun hh _ hw => apply_mem (W.ring_map φ) (residue ∘ₗ LinearMap.mulLeft B h) ⊥ hh hw⟩

theorem Covers.map_dualizing {W : Cover G n A} (φ : A →+* B) {h : Series G n A} (hh : h ∈ W.dualizing) :
    Series.map φ h ∈ (W.map φ).dualizing :=
  mem_dualizing_map.2 fun w hw => by rw [← map_mul, residue_map, hh w hw, map_zero]

theorem Cover.dualizing_map (W : Cover G n A) (φ : A →+* B) :
    IsBaseChangeOf (W.map φ).dualizing φ W.dualizing := by
  refine (hasProjection_dualizing W).isBaseChangeOf (le_antisymm (fun h hh => ?_)
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => map_dualizing φ)))
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  rw [← hd.symm.map φ h]
  exact sum_mem fun l _ => apply_mem (W.ring_map φ) (LinearMap.mulLeft B (Series.map φ (f l)))
    (.span B (Series.map φ '' W.dualizing))
    (fun w hw => Submodule.subset_span ⟨_, dualizing_mul (hf l) hw, map_mul _ _ _⟩)
    (sheetTrace_mem (mul_dualizing (W.map_mem φ (he l)) hh))

theorem Covers.mem_ring_map {W : Cover G n A} {φ : A →+* B} {w : Series G n B} :
    w ∈ (W.map φ).ring ↔ ∀ h ∈ W.dualizing, residue (Series.map φ h * w) = 0 :=
  ⟨fun hw _ hh => map_dualizing φ hh w hw, fun hw => (Cover.mem_ring_iff _).2 fun _ hh =>
    apply_mem (W.dualizing_map φ) (residue ∘ₗ LinearMap.mulRight B w) ⊥ hw hh⟩

namespace Cover
variable (W : Cover G n A) (φ : A →+* B)

theorem map_mem_iff (hφ : Function.Injective φ) {w : Series G n A} :
    Series.map φ w ∈ (W.map φ).ring ↔ w ∈ W.ring := by
  rw [mem_ring_map, mem_ring_iff]
  simp only [← map_mul, residue_map, map_eq_zero_iff φ hφ]

theorem mem_smul_ring (I : Ideal A) {w : Series G n A} (hw : w ∈ W.ring) (h : ∀ i j, coeff i j w ∈ I) :
    w ∈ I • W.ring.toSubmodule := by
  obtain ⟨ρ, _, hρ, h0, -⟩ := W.exists_projection
  obtain ⟨m, hm⟩ := exists_mem_degreeLE w
  rw [← hρ.map_id w hw, apply_eq_sum ρ h0 hm]
  exact sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem_smul (h i j) (hρ.map_mem _)

end Cover

namespace Covers
variable {π : G' →* G}

theorem isUnit_card (A : Type) [CommRing A] [Algebra ℚ A] (H : Type) [Finite H] [Nonempty H] :
    IsUnit (Nat.card H : A) := by
  simpa using (IsUnit.mk0 (Nat.card H : ℚ) (by exact_mod_cast Nat.card_pos.ne')).map (algebraMap ℚ A)

omit [Fintype G]

open Classical in
def pushforward (hπ : Function.Surjective π) : Series G' n A →ₗ[A] Series G n A :=
  ∑ κ : π.ker, (Series.comap fun γ => κ * Function.surjInv hπ γ).toLinearMap

variable (hπ : Function.Surjective π)

open Classical in
theorem coeff_pushforward (i j) (f : Series G' n A) :
    coeff i j (pushforward hπ f) = ∑ κ : π.ker, coeff (κ * Function.surjInv hπ i.1, i.2) j f := by
  simp [pushforward]

theorem pushforward_comap (f : Series G n A) : pushforward hπ (comap π f) = (Nat.card π.ker : A) • f := by
  classical
  ext i j
  have (κ : π.ker) : π κ = 1 := κ.2
  simp [coeff_pushforward, this, Function.surjInv_eq]

theorem comap_pushforward_mem {W' : Cover G' n A} {w : Series G' n A} (hw : w ∈ W'.ring) :
    comap π (pushforward hπ w) ∈ W'.ring := by
  classical
  convert sum_mem (t := Finset.univ) fun (κ : π.ker) _ => W'.smul_mem κ.1⁻¹ w hw
  ext i j
  rw [coeff_comap, coeff_pushforward, map_sum]
  exact Fintype.sum_equiv (.mulRight ⟨Function.surjInv hπ (π i.1) * i.1⁻¹, by simp [Function.surjInv_eq]⟩)
    _ _ fun κ => by simp [mul_assoc]

end Covers

namespace Cover

omit [Fintype G] in
theorem exists_isQuotient [Algebra ℚ A] (W' : Cover G' n A) {π : G' →* G} (hπ : Function.Surjective π) :
    ∃ W : Cover G n A, W.IsQuotient π W' := by
  refine ⟨⟨W'.ring.comap (comap π), W'.coord_mem, fun γ w hw => ?_, ?_⟩, hπ, rfl⟩
  · obtain ⟨γ, rfl⟩ := hπ γ
    rw [Subalgebra.mem_comap] at hw ⊢
    convert W'.smul_mem γ _ hw
    ext; simp
  obtain ⟨ρ, m, hρ, h0, hm⟩ := W'.exists_projection
  obtain ⟨c, hc⟩ := (isUnit_card A π.ker).exists_left_inv
  have e (f : Series G n A) : c • pushforward hπ (comap π f) = f := by
    rw [pushforward_comap, smul_smul, hc, one_smul]
  refine ⟨c • pushforward hπ ∘ₗ ρ ∘ₗ (comap π).toLinearMap, m, ⟨fun f => ?_, fun f hf => ?_⟩,
    fun f hf => ?_, fun f => ?_⟩
  · exact Submodule.smul_mem _ c (comap_pushforward_mem hπ (hρ.map_mem _))
  · simpa [hρ.map_id (comap π f) hf] using e f
  · simp [h0 (comap π f) fun i => hf _]
  · have : pushforward hπ (comap π f - ρ (comap π f)) ∈ degreeLE G n A m := fun i j hj =>
      (coeff_pushforward ..).trans (Finset.sum_eq_zero fun _ _ => hm _ _ j hj)
    simpa [smul_sub, e] using Submodule.smul_mem _ c this

theorem IsQuotient.map {W : Cover G n A} (φ : A →+* B) [Algebra ℚ A] {W' : Cover G' n A} {π : G' →* G}
    (h : W.IsQuotient π W') : (W.map φ).IsQuotient π (W'.map φ) := by
  refine ⟨h.1, le_antisymm (Algebra.adjoin_le ?_) fun w hw => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact W'.map_mem φ (h.2.le hw)
  have := apply_mem (W'.ring_map φ) (pushforward h.1) (W.map φ).ring.toSubmodule (f := comap π w)
    (fun v hv => by
      rw [Subalgebra.mem_toSubmodule]
      convert W.map_mem φ (h.2.ge (comap_pushforward_mem h.1 hv))
      ext; simp [coeff_pushforward]) hw
  rwa [pushforward_comap, ← map_natCast φ,
    Submodule.smul_mem_iff_of_isUnit _ ((isUnit_card A π.ker).map φ)] at this

end Cover

end MainClauses.AnabelianReciprocity.Forms.Moduli
