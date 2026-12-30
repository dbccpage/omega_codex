import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.GraphCharacters
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.InertiaFrobenius

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology Matrix GoodPlaces Levels Layers.Classes

namespace Roots
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem eventually_eq_one_of_pow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {N : ℕ} (ρ : G →ₜ* GL (Fin N) ℚ_[ℓ]) :
    ∀ᶠ g in 𝓝 1, ∀ n ≠ 0, (ρ g).val ^ n = 1 → ρ g = 1 := by
  obtain ⟨U, hU, h⟩ := exists_nhds_isUnit_geom_sum (ℓ := ℓ) (N := N)
  obtain ⟨H, hH⟩ := exists_openNormalSubgroup (p := fun g => (ρ g).val ∈ U)
    ((Units.continuous_val.comp (map_continuous ρ)).tendsto' 1 1 (by simp) hU)
  filter_upwards [H.toOpenSubgroup.mem_nhds_one] with g hg n hn h1
  have hu := h (ρ g).val (fun i => by simpa using hH _ (H.toSubgroup.pow_mem hg i)) n hn
  rwa [← sub_eq_zero, ← geom_sum_mul, hu.mul_right_eq_zero, sub_eq_zero, Units.val_eq_one] at h1

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {u : Place K} (Γ : DualGraph X u)
  (hX : X.cuspGroups = ∅) (h : Γ.edges = 0) {U : Subgroup X.E} (ht : IsTame X u U ℓ)
include hX h ht

theorem exists_pow_apply_conj {e : X.E} (he : IsInertia u (X.proj e)) :
    ∃ n ≠ 0, ∀ f ∈ homs ℚ_[ℓ] U ∅, ∀ x, f (e ^ n * x * (e ^ n)⁻¹) = f x := by
  obtain ⟨e', hc, h'⟩ := Γ.inertia e he
  obtain ⟨a, rfl⟩ := isConj_iff.1 hc
  obtain ⟨n, hn, hfix⟩ := h' U ℓ ht
  rw [homs_eq_bot Γ hX h ht.isOpenIn.le, conj_pow] at hfix
  refine ⟨n, hn.ne', fun f hf x => ?_⟩
  have := congrFun (sub_eq_zero.1 ((Submodule.mem_bot _).1
    (hfix _ (comp_conj_mem_homs (g := a⁻¹) ht.normal hf fun _ => id)))) (a * x * a⁻¹)
  simp only [Function.comp_apply, MulAut.conj_apply] at this
  simpa [mul_assoc] using this

theorem exists_pow_eq_one {Y : X.Level} (V : Y.Layer ℓ) (hU : U ≤ Y.geom) {σ : GaloisGroup Y.L}
    (hσ : IsInertia u (Y.restrict σ)) : ∃ n ≠ 0, (V.ρ σ).val ^ n = 1 := by
  obtain ⟨r, rfl⟩ := Y.surjective σ
  obtain ⟨n, hn, hfix⟩ := exists_pow_apply_conj Γ hX h ht (Y.restrict_proj r ▸ hσ)
  have hN := ht.normal
  have key (x) (hx : x ∈ U) : (V.ρ (Y.proj r)).val ^ n *ᵥ V.cls x = V.cls x := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, ← V.cls_conj]
    ext i
    simpa [hx, hN.conj_mem x hx, dualClass_apply] using hfix _ (indicator_mem_homs
      (homs_antitone (Set.empty_subset _) (dualClass_mem V (Pi.single i 1))) hU) x
  refine ⟨n, hn, V.matrix_eq_of_cls fun x hx => ?_⟩
  have := key _ (U.pow_relIndex_mem (K := X.Δ) hx.2)
  rw [cls_pow V hx, mulVec_smul] at this
  rw [one_mulVec]
  exact nsmul_right_injective (relIndex_ne_zero ht.isOpenIn X.isClosed_Δ) this

end Roots

open Roots in
theorem goodReductionCriterion_of (h : ClosedDualGraphs) : GoodReductionCriterion := by
  intro K _ _ X hX
  obtain ⟨N, hN⟩ := h K X hX
  obtain ⟨Y, hY⟩ := exists_geom_eq (isOpenIn_squares hX.isHyperbolic)
  have hn : Y.geom.Normal := hY ▸ normal_squares
  refine ⟨Y, {u | ∃ Γ : DualGraph X u, Γ.edges = 0}, hn, fun u ⟨Γ, h⟩ => (Γ.smooth hX.cuspGroups h).1,
    fun ℓ _ Y' V => ?_, fun ℓ _ V ρ hρ => ?_⟩
  · obtain ⟨Z, hZ, hle⟩ := exists_normal_geom_le (isOpenIn_geom Y')
    filter_upwards [eventually_isTame (isOpenIn_geom Z) hZ ℓ,
      eventually_inertia_mem Y' (eventually_eq_one_of_pow V.ρ)] with u ht hu ⟨Γ, h⟩ w hw σ hσ
    have hσ' := isInertia_restrict Y' hw hσ
    obtain ⟨n, hn, h1⟩ := exists_pow_eq_one Γ hX.cuspGroups h ht V hle hσ'
    exact hu σ hσ' n hn h1
  · filter_upwards [hN, eventually_isTame (isOpenIn_geom Y) hn ℓ] with u hu ht hW e he h0
    obtain ⟨Γ, -⟩ := hu hW
    refine ⟨Γ, by_contra fun h => ?_⟩
    have := Γ.cycles hX.cuspGroups h ℓ ht.prime
    rw [← hY, ← finrank_rootPart Γ hρ ht he, h0, finrank_bot] at this
    omega

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
