import Gln.AnabelianGeometry.PadicSection.Covers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms Curve

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {B Y Z : X.Cover} {v : ValuationSubring X.Ω}
  {f g : X.Ω} {Q Q' : Type} [Group Q] [Group Q'] {ρ : geometricGroup X B →* Q}

theorem reduce_eq (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v) :
    reduce X Y v f = residue (integers X Y v) ⟨⟨f, hf⟩, hv⟩ := by
  unfold reduce
  split_ifs with h
  exacts [rfl, (h ⟨hf, hv⟩).elim]

theorem reduce_coe (f : integers X Y v) : reduce X Y v f.1.1 = residue _ f := reduce_eq f.1.2 f.2

theorem reduce_surjective (a : SpecialFibre X Y v) :
    ∃ f ∈ Y ⊔ X.geometric, f ∈ v ∧ reduce X Y v f = a := by
  obtain ⟨f, rfl⟩ := residue_surjective a
  exact ⟨f.1.1, f.1.2, f.2, reduce_coe f⟩

theorem reduce_sub (hf : f ∈ Y ⊔ X.geometric) (hfv : f ∈ v) (hg : g ∈ Y ⊔ X.geometric) (hgv : g ∈ v) :
    reduce X Y v (f - g) = reduce X Y v f - reduce X Y v g := by
  rw [reduce_eq hf hfv, reduce_eq hg hgv, ← map_sub, ← reduce_coe]
  rfl

theorem reduce_pow (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v) (n : ℕ) :
    reduce X Y v (f ^ n) = reduce X Y v f ^ n := by
  rw [reduce_eq hf hv, ← map_pow, ← reduce_coe]
  rfl

theorem reduce_eq_zero_iff (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v) :
    reduce X Y v f = 0 ↔ f ∈ v.nonunits := by
  rw [reduce_eq hf hv, residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
  exact or_congr Subtype.ext_iff Iff.rfl

theorem reduce_eq_iff (hf : f ∈ Y ⊔ X.geometric) (hfv : f ∈ v) (hg : g ∈ Y ⊔ X.geometric)
    (hgv : g ∈ v) : reduce X Y v f = reduce X Y v g ↔ f - g ∈ v.nonunits := by
  rw [← sub_eq_zero, ← reduce_sub hf hfv hg hgv, reduce_eq_zero_iff (sub_mem hf hg) (sub_mem hfv hgv)]

theorem mem_geometricGroup {σ : X.Galois} :
    σ ∈ geometricGroup X B ↔ σ ∈ B.fixingSubgroup ∧ σ ∈ X.geometric.fixingSubgroup :=
  mem_fixingSubgroup_sup

theorem geometricGroup_anti (h : B ≤ Y) : geometricGroup X Y ≤ geometricGroup X B :=
  le_iff_fixingSubgroup_le.1 (sup_le_sup_right h _)

theorem exists_isEtale_fixingSubgroup_eq (hZ : X.IsEtale Z) {S : Subgroup X.Galois}
    (h : Z.fixingSubgroup ≤ S) : ∃ Y, X.IsEtale Y ∧ Y.fixingSubgroup = S := by
  have := hZ.finite
  have e : (IntermediateField.fixedField S).fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨S, S.isClosed_of_isOpen (Subgroup.isOpen_mono h Z.fixingSubgroup_isOpen)⟩
  exact ⟨_, hZ.of_le (le_iff_fixingSubgroup_le.2 (h.trans e.ge)), e⟩

namespace IsUnramified

theorem mono {ρ' : geometricGroup X B →* Q'} (h : IsUnramified v ρ) (hρ : ∀ σ, ρ σ = 1 → ρ' σ = 1) :
    IsUnramified v ρ' :=
  let ⟨Z, hZ, hk⟩ := h.etale
  ⟨⟨Z, hZ, fun σ hσ => hρ σ (hk σ hσ)⟩, fun σ hσ => hρ σ (h.inertia σ hσ)⟩

theorem prod {ρ' : geometricGroup X B →* Q'} (h : IsUnramified v ρ) (h' : IsUnramified v ρ') :
    IsUnramified v (ρ.prod ρ') := by
  obtain ⟨Z, hZ, hk⟩ := h.etale
  obtain ⟨Z', hZ', hk'⟩ := h'.etale
  refine ⟨⟨_, hZ.sup hZ', fun σ hσ => ?_⟩, fun σ hσ => Prod.ext (h.inertia σ hσ) (h'.inertia σ hσ)⟩
  rw [mem_fixingSubgroup_sup] at hσ
  exact Prod.ext (hk σ hσ.1) (hk' σ hσ.2)

theorem exists_isCoverOf (h : IsUnramified v ρ) (hB : X.IsEtale B) : ∃ Y, IsCoverOf ρ Y := by
  obtain ⟨Z, hZ, hk⟩ := h.etale
  obtain ⟨N, hle, hN, _⟩ := (hZ.sup hB).exists_isGalois
  obtain ⟨Y, hY, e⟩ := exists_isEtale_fixingSubgroup_eq hN
    (le_sup_right (a := ρ.ker.map (geometricGroup X B).subtype))
  refine ⟨Y, hY, le_iff_fixingSubgroup_le.2 (e.trans_le (sup_le ?_ ?_)), fun σ => ?_⟩
  · rintro _ ⟨σ, -, rfl⟩
    exact (mem_geometricGroup.1 σ.2).1
  · exact le_iff_fixingSubgroup_le.1 (le_sup_right.trans hle)
  rw [e]
  refine ⟨fun hσ => ?_, fun hσ => Subgroup.mem_sup_left ⟨σ, hσ, rfl⟩⟩
  obtain ⟨_, ⟨τ, hτ, rfl⟩, ν, hν, hσ⟩ := Subgroup.mem_sup_of_normal_right.1 hσ
  have := hk (τ⁻¹ * σ) (le_iff_fixingSubgroup_le.1 (le_sup_left.trans hle)
    (by rwa [eq_inv_mul_of_mul_eq hσ] at hν))
  rwa [map_mul, map_inv, MonoidHom.mem_ker.1 hτ, inv_one, one_mul] at this

end IsUnramified

namespace IsCoverOf

theorem mem_geometricGroup_iff (h : IsCoverOf ρ Y) (σ : geometricGroup X B) :
    σ.1 ∈ geometricGroup X Y ↔ ρ σ = 1 := by
  rw [mem_geometricGroup, h.mem_iff, and_iff_left (mem_geometricGroup.1 σ.2).2]

theorem mem_sup_iff (h : IsCoverOf ρ Y) : f ∈ Y ⊔ X.geometric ↔ ∀ σ, ρ σ = 1 → σ.1 f = f := by
  rw [mem_iff_forall_fixed]
  exact ⟨fun hf σ hσ => hf _ ((h.mem_geometricGroup_iff σ).2 hσ), fun hf σ hσ =>
    hf ⟨σ, geometricGroup_anti h.le hσ⟩ ((h.mem_geometricGroup_iff _).1 hσ)⟩

theorem apply_eq (h : IsCoverOf ρ Y) {σ τ : geometricGroup X B} (e : ρ σ = ρ τ)
    (hf : f ∈ Y ⊔ X.geometric) : σ.1 f = τ.1 f :=
  (AlgEquiv.symm_apply_eq τ.1).1 (h.mem_sup_iff.1 hf (τ⁻¹ * σ) (by simp [e]))

theorem apply_mem (h : IsCoverOf ρ Y) (σ : geometricGroup X B) (hf : f ∈ Y ⊔ X.geometric) :
    σ.1 f ∈ Y ⊔ X.geometric :=
  h.mem_sup_iff.2 fun τ hτ => h.apply_eq (σ := τ * σ) (by simp [hτ]) hf

theorem relIndex_eq (h : IsCoverOf ρ Y) (hρ : Function.Surjective ρ) :
    Y.fixingSubgroup.relIndex (geometricGroup X B) = Nat.card Q := by
  rw [Subgroup.relIndex, show Y.fixingSubgroup.subgroupOf _ = ρ.ker from Subgroup.ext h.mem_iff]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).toEquiv

end IsCoverOf
end MainClauses.AnabelianReciprocity.PadicSection.Covers
