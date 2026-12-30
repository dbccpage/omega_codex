import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace GrdOne2R4ConjA

open B

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem trans (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (W W' : ValuationSubring (twT k₁ L A l (Set.range S)))
    (h : W.comap N.val.toRingHom = W'.comap N.val.toRingHom) :
    ∃ ρ ∈ grdOneH N, ∀ y, ρ y ∈ W' ↔ y ∈ W := by
  have hG : IsGalois L (twT k₁ L A l (Set.range S)) := tower_isGalois k₁ L A l (Set.range S)
  have hGN : IsGalois N (twT k₁ L A l (Set.range S)) := IsGalois.tower_top_of_isGalois L N _
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main N (twT k₁ L A l (Set.range S)) hGN W W' (fun a => by
    have h1 : algebraMap N _ a ∈ W ↔ a ∈ W.comap N.val.toRingHom := Iff.rfl
    have h2 : algebraMap N _ a ∈ W' ↔ a ∈ W'.comap N.val.toRingHom := Iff.rfl
    rw [h1, h2, h])
  refine ⟨σ.restrictScalars L, ?_, fun y => hσ y⟩
  show σ.restrictScalars L ∈ IntermediateField.fixingSubgroup N
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact σ.commutes ⟨x, hx⟩

theorem comm (N : IntermediateField L (twT k₁ L A l (Set.range S))) :
    ∀ a ∈ grdOneH N, ∀ b ∈ grdOneH N, a * b * a⁻¹ * b⁻¹ ∈ grdOneH0 (l := l) N := by
  intro a ha b hb
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_closure
  exact Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩)

theorem le (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (W W' : ValuationSubring (twT k₁ L A l (Set.range S)))
    (h : W.comap N.val.toRingHom = W'.comap N.val.toRingHom) :
    grdOneD W ⊓ grdOneH N ≤ (grdOneD W' ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N := by
  obtain ⟨ρ, hρH, hρ⟩ := trans N W W' h
  intro x hx
  obtain ⟨hxD, hxH⟩ := Subgroup.mem_inf.mp hx
  have hc : ρ * x * ρ⁻¹ ∈ grdOneD W' ⊓ grdOneH N := by
    refine Subgroup.mem_inf.mpr ⟨fun y => ?_, (grdOneH N).mul_mem ((grdOneH N).mul_mem hρH hxH)
      ((grdOneH N).inv_mem hρH)⟩
    have e1 : (ρ * x * ρ⁻¹) y = ρ (x (ρ⁻¹ y)) := rfl
    rw [e1, hρ, hxD, ← hρ, show ρ (ρ⁻¹ y) = y from AlgEquiv.apply_symm_apply ρ y]
  have hk : (ρ * x * ρ⁻¹)⁻¹ * x ∈ grdOneH0 (l := l) N := by
    have := comm (l := l) N ρ hρH x⁻¹ ((grdOneH N).inv_mem hxH)
    have e : (ρ * x * ρ⁻¹)⁻¹ * x = ρ * x⁻¹ * ρ⁻¹ * x⁻¹⁻¹ := by group
    rw [e]; exact this
  have e2 : x = (ρ * x * ρ⁻¹) * ((ρ * x * ρ⁻¹)⁻¹ * x) := by group
  rw [e2]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right hk)

theorem eq (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (W W' : ValuationSubring (twT k₁ L A l (Set.range S)))
    (h : W.comap N.val.toRingHom = W'.comap N.val.toRingHom) :
    (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N = (grdOneD W' ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N :=
  le_antisymm (sup_le (le N W W' h) le_sup_right) (sup_le (le N W' W h.symm) le_sup_right)

end GrdOne2R4ConjA
end G
end PadicSections
