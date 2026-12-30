import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Normalizer
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.ClosedSubgroup

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace AutFiltrationLevelOne

open NrLE GenusZeroNumberField AutFiltrationInduction AutFiltrationClosedSubgroup AutFiltrationNormalizer

theorem intertwine_action_pow {H D : Type} [Group H] [Group D] [TopologicalSpace D] {r r' : H → D ≃ₜ* D}
    (hm : ∀ h h' y, r (h * h') y = r h (r h' y)) (h1 : ∀ y, r 1 y = y)
    (hm' : ∀ h h' y, r' (h * h') y = r' h (r' h' y)) (h1' : ∀ y, r' 1 y = y)
    {h : H} {b : D ≃ₜ* D} (hb : ∀ y, r' h (b y) = b (r h y)) :
    ∀ (k : ℕ) (y : D), r' (h ^ k) (b y) = b (r (h ^ k) y) := by
  intro k
  induction k with
  | zero => intro y; rw [pow_zero, h1, h1']
  | succ k ih => intro y; rw [pow_succ, hm, hm', hb, ih]

theorem autFiltrationBaseCase_holds : AutFiltrationInduction.AutFiltrationBaseCase := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch H _ _ _ _ r r' LD h0 q0 J ctx
  obtain ⟨hne, hD, hr, hr', hLD, h0m, hJ, hden⟩ := ctx
  refine ⟨?_, fun t ht => (hLD t ht).2.1⟩
  have hG : Gen x := hD.2.2.1
  have hs := symm_apply_eq_inv_of_map_mul hr.1 hr.2.1
  obtain ⟨S, hS⟩ := exists_subgroup_comparison_mem_autFiltration x i0 r r' hr.1 hr.2.1 hr'.1 hr'.2.1 1
    (fun h de hde => autFiltration_conj_of_map_eq_conj hG le_rfl (r h) (hr.2.2.2 h) hde)
  have hSc : IsClosed (S : Set H) := by
    have e : (S : Set H) = {h : H | ExistsConjugatorAtDepth x i0 1 (zA r r' h)} := by ext h; exact hS h
    rw [e]; exact isClosed_setOf_comparison_mem_autFiltration x i0 r r' hr hr' 1
  have hgen : {y : H | ∃ t ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = t.1 ^ k * j} ⊆ (S : Set H) := by
    rintro y ⟨t, ht, k, -, j, hj, rfl⟩
    refine S.mul_mem ?_ ?_
    · rw [hS]
      obtain ⟨-, hb1, hb2, -⟩ := hLD t ht
      obtain ⟨fb, hfb⟩ := hb1
      have hN : ExistsConjugatorAtDepth x i0 1 ((r (t.1 ^ k)).symm.trans (t.2.1.symm.trans (r (t.1 ^ k)))) :=
        autFiltration_conj_of_map_eq_conj hG le_rfl (r (t.1 ^ k)) (hr.2.2.2 _) ⟨_, conjugatorFamily_symm hfb⟩
      obtain ⟨fn, hfn⟩ := hN
      refine Oj_congr (fun y => ?_) ⟨_, conjugatorFamily_trans hfb hfn⟩
      show t.2.1 (r (t.1 ^ k) (t.2.1.symm ((r (t.1 ^ k)).symm y))) =
        r' (t.1 ^ k) ((r (t.1 ^ k)).symm y)
      rw [← intertwine_action_pow hr.1 hr.2.1 hr'.1 hr'.2.1 hb2, ContinuousMulEquiv.apply_symm_apply]
    · rw [hS]
      obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := hJ j hj
      refine existsConjugatorAtDepth_of_inner (g := g' * g⁻¹) (fun y => ?_)
      show r' j ((r j).symm y) = _
      have e : (r j).symm y = g⁻¹ * y * g := by
        apply (r j).injective; rw [ContinuousMulEquiv.apply_symm_apply, hg]; group
      rw [e, hg']; group
  intro h
  rw [← hS]
  have : h ∈ closure {y : H | ∃ t ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = t.1 ^ k * j} := by
    rw [hden]; trivial
  exact closure_minimal hgen hSc this

end AutFiltrationLevelOne
end G
end PadicSections
