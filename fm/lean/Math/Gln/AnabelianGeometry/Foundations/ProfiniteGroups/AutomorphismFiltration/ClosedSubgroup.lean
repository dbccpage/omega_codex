import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace AutFiltrationClosedSubgroup

open NrLE GenusZeroNumberField AutFiltrationInduction

theorem symm_apply_eq_inv_of_map_mul {H D : Type} [Group H] [Group D] [TopologicalSpace D] {r : H → D ≃ₜ* D}
    (hm : ∀ h h' y, r (h * h') y = r h (r h' y)) (h1 : ∀ y, r 1 y = y) (h : H) (y : D) :
    (r h).symm y = r h⁻¹ y := by
  apply (r h).injective
  rw [ContinuousMulEquiv.apply_symm_apply, ← hm, mul_inv_cancel, h1]

theorem Oj_congr {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {I : Type}
    {x : I → D} {i0 : I} {j : ℕ} {de de' : D ≃ₜ* D} (he : ∀ y, de y = de' y)
    (h : ExistsConjugatorAtDepth x i0 j de) : ExistsConjugatorAtDepth x i0 j de' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, fun i => by rw [← he]; exact h1 i, h2⟩

theorem isClosed_setOf_comparison_mem_autFiltration {H D : Type} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [T2Space D] {I : Type} [Finite I] (x : I → D) (i0 : I)
    (r r' : H → D ≃ₜ* D) (hr : IsMarkedContinuousAction x r) (hr' : IsMarkedContinuousAction x r') [IsTopologicalGroup H] (j : ℕ) :
    IsClosed {h : H | ExistsConjugatorAtDepth x i0 j (zA r r' h)} := by
  have hz : ∀ i, Continuous (fun h : H => zA r r' h (x i)) := by
    intro i
    have e1 : (fun h : H => zA r r' h (x i)) = fun h => r' h (r h⁻¹ (x i)) := by
      funext h; show r' h ((r h).symm (x i)) = _; rw [symm_apply_eq_inv_of_map_mul hr.1 hr.2.1]
    rw [e1]
    have c1 : Continuous (fun h : H => r h⁻¹ (x i)) :=
      hr.2.2.1.comp (Continuous.prodMk continuous_inv continuous_const)
    exact hr'.2.2.1.comp (Continuous.prodMk continuous_id c1)
  let T : Set (H × (I → D)) := (⋂ i, {p | zA r r' p.1 (x i) = p.2 i * x i * (p.2 i)⁻¹}) ∩
    ⋂ i, {p | p.2 i * (p.2 i0)⁻¹ ∈ ClosedLowerCentralTerm D j}
  have hT : IsClosed T := by
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun i => ?_
      exact isClosed_eq ((hz i).comp continuous_fst) (by fun_prop)
    · refine isClosed_iInter fun i => ?_
      exact (closedLowerCentralSeries_isClosed (G := D) j).preimage
        (f := fun p : H × (I → D) => p.2 i * (p.2 i0)⁻¹) (by fun_prop)
  have he : {h : H | ExistsConjugatorAtDepth x i0 j (zA r r' h)} = Prod.fst '' T := by
    ext h; constructor
    · rintro ⟨f, h1, h2⟩
      exact ⟨(h, f), ⟨Set.mem_iInter.2 h1, Set.mem_iInter.2 h2⟩, rfl⟩
    · rintro ⟨⟨h', f⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨f, Set.mem_iInter.1 h1, Set.mem_iInter.1 h2⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hT

theorem exists_subgroup_comparison_mem_autFiltration {H D : Type} [Group H] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} (x : I → D) (i0 : I)
    (r r' : H → D ≃ₜ* D) (hm : ∀ h h' y, r (h * h') y = r h (r h' y)) (h1 : ∀ y, r 1 y = y)
    (hm' : ∀ h h' y, r' (h * h') y = r' h (r' h' y)) (h1' : ∀ y, r' 1 y = y) (j : ℕ)
    (hN : ∀ h (de : D ≃ₜ* D), ExistsConjugatorAtDepth x i0 j de → ExistsConjugatorAtDepth x i0 j ((r h).symm.trans (de.trans (r h)))) :
    ∃ S : Subgroup H, ∀ h, h ∈ S ↔ ExistsConjugatorAtDepth x i0 j (zA r r' h) := by
  have hs := symm_apply_eq_inv_of_map_mul hm h1
  have hs' := symm_apply_eq_inv_of_map_mul hm' h1'
  have hzs : ∀ a w, (zA r r' a).symm w = r a⁻¹⁻¹ (r' a⁻¹ w) := by
    intro a w
    apply (zA r r' a).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    show w = r' a ((r a).symm (r a⁻¹⁻¹ (r' a⁻¹ w)))
    rw [hs, ← hm, inv_inv, inv_mul_cancel, h1, ← hm', mul_inv_cancel, h1']
  refine ⟨{ carrier := {h | ExistsConjugatorAtDepth x i0 j (zA r r' h)}
            one_mem' := ?_, mul_mem' := ?_, inv_mem' := ?_ }, fun h => Iff.rfl⟩
  · intro a b ha hb
    obtain ⟨f, hf⟩ := ha
    obtain ⟨f', hf'⟩ := hN a _ hb
    refine Oj_congr (fun y => ?_) ⟨_, conjugatorFamily_trans hf hf'⟩
    simp only [zA, ContinuousMulEquiv.trans_apply, hs, hs', mul_inv_rev]
    simp only [← hm, ← hm', inv_mul_cancel, h1, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  · show ExistsConjugatorAtDepth x i0 j (zA r r' 1)
    refine existsConjugatorAtDepth_of_inner (g := 1) (fun y => ?_)
    show r' 1 ((r 1).symm y) = _
    rw [hs, inv_one, h1, h1']; group
  · intro a ha
    obtain ⟨f, hf⟩ := ha
    have hM : ExistsConjugatorAtDepth x i0 j (zA r r' a).symm := ⟨_, conjugatorFamily_symm hf⟩
    refine Oj_congr (fun y => ?_) (hN a⁻¹ _ hM)
    show r a⁻¹ ((zA r r' a).symm ((r a⁻¹).symm y)) = r' a⁻¹ ((r a⁻¹).symm y)
    rw [hzs, ← hm, mul_inv_cancel, h1]

theorem autFiltration_preimage_closed_subgroup : AutFiltrationInduction.ClassStatement₂ := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch H _ _ _ _ r r' LD h0 q0 J ctx j _
  obtain ⟨_, _, hr, hr', _⟩ := ctx
  exact ⟨isClosed_setOf_comparison_mem_autFiltration x i0 r r' hr hr' j, exists_subgroup_comparison_mem_autFiltration x i0 r r' hr.1 hr.2.1 hr'.1 hr'.2.1 j⟩

end AutFiltrationClosedSubgroup
end G
end PadicSections
