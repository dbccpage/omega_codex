import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Main
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension

namespace PadicSections
namespace G

theorem map_iterate_of_semiconj {k V' V : Type} [Field k] [AddCommGroup V'] [Module k V'] [AddCommGroup V] [Module k V]
    (T' : V' →+ V') (T : V →+ V) (π : V' →ₗ[k] V) (hc : ∀ v, π (T' v) = T (π v)) (i : ℕ) (v : V') :
    π (T'^[i] v) = T^[i] (π v) := by
  induction i generalizing v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hc]

theorem stablePartSet_eq_image_of_surjective {k V' V : Type} [Field k] [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    [AddCommGroup V] [Module k V] (σ : RingAut k)
    (T' : V' →+ V') (T : V →+ V) (hT' : ∀ (c : k) (v : V'), T' (c • v) = σ c • T' v)
    (π : V' →ₗ[k] V) (hπ : Function.Surjective π) (hc : ∀ v, π (T' v) = T (π v)) :
    stablePartSet T = π '' stablePartSet T' := by
  have hK : ∀ v ∈ LinearMap.ker π, T' v ∈ LinearMap.ker π := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hc, hv, map_zero]
  have h3 := ((stableRank_all k σ V' T' hT').2.2.1 (LinearMap.ker π) hK).2
  set e := π.quotKerEquivOfSurjective hπ
  have he : ∀ X : Set V', π '' X = e '' ((LinearMap.ker π).mkQ '' X) := by
    intro X
    rw [Set.image_image]
    rfl
  have hr : ∀ i : ℕ, Set.range (T^[i]) = π '' Set.range (T'^[i]) := by
    intro i
    rw [← Set.range_comp, ← hπ.range_comp]
    congr 1
    funext v
    exact (map_iterate_of_semiconj T' T π hc i v).symm
  unfold stablePartSet
  simp_rw [hr, he]
  rw [← Set.image_iInter e.bijective, h3]
  rfl

open Classical in
theorem stableRank_eq_add_ite_of_ker {k V' V : Type} [Field k] [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (σ : RingAut k)
    (T' : V' →+ V') (T : V →+ V) (hT' : ∀ (c : k) (v : V'), T' (c • v) = σ c • T' v)
    (π : V' →ₗ[k] V) (hπ : Function.Surjective π) (hc : ∀ v, π (T' v) = T (π v))
    (hdim : Module.finrank k V' = Module.finrank k V + 1) (P : Prop)
    (hP : P → ∀ v ∈ LinearMap.ker π, T' v = 0 → v = 0) (hN : ¬ P → ∀ v ∈ LinearMap.ker π, T' v = 0) :
    stableRank k T' = stableRank k T + (if P then 1 else 0) := by
  classical
  obtain ⟨U, hU, -, -⟩ := (stableRank_all k σ V' T' hT').1
  have hK : ∀ v ∈ LinearMap.ker π, T' v ∈ LinearMap.ker π := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hc, hv, map_zero]
  have h3 := ((stableRank_all k σ V' T' hT').2.2.1 (LinearMap.ker π) hK).1
  have e1 : stableRank k T' = Module.finrank k U := by
    unfold stableRank
    rw [← hU, Submodule.span_eq]
  have e2 : stableRank k T = Module.finrank k (U.map π) := by
    unfold stableRank
    rw [stablePartSet_eq_image_of_surjective σ T' T hT' π hπ hc, ← hU, ← Submodule.map_coe, Submodule.span_eq]
  have hm := finrank_map_add_finrank_inf_ker₅ π U
  have hrk := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top] at hrk
  have hk1 : Module.finrank k (LinearMap.ker π) = 1 := by omega
  have hI : ((U ⊓ LinearMap.ker π : Submodule k V') : Set V') = ⋂ i : ℕ, T'^[i] '' (LinearMap.ker π : Set V') := by
    rw [h3, Submodule.coe_inf, hU]
  have e3 : Module.finrank k (U ⊓ LinearMap.ker π : Submodule k V') = if P then 1 else 0 := by
    by_cases hp : P
    · rw [if_pos hp]
      have hsub : (LinearMap.ker π : Set V') ⊆ T' '' (LinearMap.ker π : Set V') := by
        obtain ⟨v0, hv0, hsp⟩ := finrank_eq_one_iff'.1 hk1
        obtain ⟨μ, hμ⟩ := hsp ⟨T' v0, hK v0 v0.2⟩
        have hμ' : μ • (v0 : V') = T' v0 := by
          have := congrArg Subtype.val hμ
          simpa using this
        have hne : T' v0 ≠ 0 := by
          intro h0
          exact hv0 (Subtype.ext (hP hp v0 v0.2 h0))
        have hμ0 : μ ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hμ'
          exact hne hμ'.symm
        intro w hw
        obtain ⟨d, hd⟩ := hsp ⟨w, hw⟩
        have hd' : d • (v0 : V') = w := by
          have := congrArg Subtype.val hd
          simpa using this
        refine ⟨σ.symm (d / μ) • (v0 : V'), Submodule.smul_mem _ _ v0.2, ?_⟩
        rw [hT', ← hμ', smul_smul, RingEquiv.apply_symm_apply, div_mul_cancel₀ d hμ0, hd']
      have hall : ∀ i : ℕ, (LinearMap.ker π : Set V') ⊆ T'^[i] '' (LinearMap.ker π : Set V') := by
        intro i
        induction i with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ, Set.image_comp]
          exact ih.trans (Set.image_mono hsub)
      have heq : U ⊓ LinearMap.ker π = LinearMap.ker π := by
        apply le_antisymm inf_le_right
        intro w hw
        have : w ∈ ((U ⊓ LinearMap.ker π : Submodule k V') : Set V') := by
          rw [hI]
          exact Set.mem_iInter.2 fun i => hall i hw
        exact this
      rw [heq, hk1]
    · rw [if_neg hp]
      have heq : U ⊓ LinearMap.ker π = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        have hw' : w ∈ ((U ⊓ LinearMap.ker π : Submodule k V') : Set V') := hw
        rw [hI] at hw'
        have h1 := Set.mem_iInter.1 hw' 1
        obtain ⟨v, hv, rfl⟩ := h1
        rw [Submodule.mem_bot]
        exact hN hp v hv
      rw [heq, finrank_bot]
  omega

end G
end PadicSections
