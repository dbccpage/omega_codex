import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace AutFiltrationNormalizer

open NrLE

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem apply_eq_conj_of_mem_closure_zpowers [T2Space G] {de : G ≃ₜ* G} {g y : G} (h : de y = g * y * g⁻¹) :
    ∀ w ∈ (Subgroup.zpowers y).topologicalClosure, de w = g * w * g⁻¹ := by
  let S : Subgroup G :=
    { carrier := {w | de w = g * w * g⁻¹}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_mul] at *
        rw [ha, hb]; group
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq, map_inv] at *
        rw [ha]; group }
  have hc : IsClosed (S : Set G) :=
    isClosed_eq de.toHomeomorph.continuous (by fun_prop)
  have hle : Subgroup.zpowers y ≤ S := by
    rw [Subgroup.zpowers_le]; exact h
  intro w hw
  exact Subgroup.topologicalClosure_minimal _ hle hc hw

theorem autFiltration_conj_of_map_eq_conj [T2Space G] {ι : Type} {x : ι → G} {i0 : ι} (hG : Gen x) {j : ℕ} (hj : 1 ≤ j)
    (a : G ≃ₜ* G)
    (ha : ∀ i, ∃ f : G, (ZpowersClosure x i).map a.toMulEquiv.toMonoidHom = MulAut.conj f • ZpowersClosure x i)
    {de : G ≃ₜ* G} (hde : ExistsConjugatorAtDepth x i0 j de) : ExistsConjugatorAtDepth x i0 j (a.symm.trans (de.trans a)) := by
  obtain ⟨g, hg1, hg2⟩ := hde
  choose f hf using ha
  have hw : ∀ i, ∃ w ∈ ZpowersClosure x i, a w = f i * x i * (f i)⁻¹ := by
    intro i
    have hm : f i * x i * (f i)⁻¹ ∈ (ZpowersClosure x i).map a.toMulEquiv.toMonoidHom := by
      rw [hf i, Subgroup.mem_smul_pointwise_iff_exists]
      exact ⟨x i, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), by
        rw [MulAut.smul_def, MulAut.conj_apply]⟩
    obtain ⟨w, hw, hw'⟩ := Subgroup.mem_map.1 hm
    exact ⟨w, hw, hw'⟩
  choose w hwZ hwa using hw
  set e : ι → G := fun i => a.symm (f i)⁻¹ with he
  have hae : ∀ i, a (e i) = (f i)⁻¹ := fun i => by simp [he]
  have hx : ∀ i, x i = a (e i * w i * (e i)⁻¹) := by
    intro i
    have h1 : (a.toMulEquiv.toMonoidHom : G →* G) (w i) = a (w i) := rfl
    rw [map_mul, map_mul, map_inv, hae, hwa]; group
  have hax : ∀ i, a.symm (x i) = e i * w i * (e i)⁻¹ := by
    intro i; rw [hx i]; simp
  refine ⟨fun i => a (de (e i) * g i * (e i)⁻¹), fun i => ?_, fun i => ?_⟩
  · show a (de (a.symm (x i))) = _
    rw [hax i, show de (e i * w i * (e i)⁻¹) = de (e i) * de (w i) * (de (e i))⁻¹ by
      simp only [map_mul, map_inv], apply_eq_conj_of_mem_closure_zpowers (hg1 i) _ (hwZ i)]
    conv_rhs => rw [hx i]
    simp only [map_mul, map_inv]; group
  · have := closedLowerCentralSeries_normal (G := G) j
    have hq : ∀ y : G, (QuotientGroup.mk (de y) : G ⧸ ClosedLowerCentralTerm G j) =
        QuotientGroup.mk (g i0 * y * (g i0)⁻¹) := by
      intro y
      have h1 := congr_conj_base_conjugator_mod_lowerCentral_succ hG hj ⟨hg1, hg2⟩ y
      have h2 := closedLowerCentralSeries_antitone (G := G) (Nat.le_succ j) h1
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h2
      exact mul_inv_eq_one.1 h2
    have hgi : ∀ m, (QuotientGroup.mk (g m) : G ⧸ ClosedLowerCentralTerm G j) = QuotientGroup.mk (g i0) := by
      intro m
      have h2 := hg2 m
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h2
      exact mul_inv_eq_one.1 h2
    have hu : de (e i) * g i * (e i)⁻¹ * (de (e i0) * g i0 * (e i0)⁻¹)⁻¹ ∈ ClosedLowerCentralTerm G j := by
      rw [← QuotientGroup.eq_one_iff]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq, hgi]
      group
    have hu' : a (de (e i) * g i * (e i)⁻¹ * (de (e i0) * g i0 * (e i0)⁻¹)⁻¹) ∈ ClosedLowerCentralTerm G j :=
      map_mem_closedLowerCentralSeries a.toMulEquiv.toMonoidHom (continuous_toMonoidHom_continuousMulEquiv a) j hu
    simpa only [map_mul, map_inv] using hu'

theorem autFiltration_normalizer_holds : AutFiltrationInduction.NormOrNormalizerStatement := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch _ hD a ha j hj de hde
  exact autFiltration_conj_of_map_eq_conj hD.2.2.1 hj a ha hde

end AutFiltrationNormalizer
end G
end PadicSections
