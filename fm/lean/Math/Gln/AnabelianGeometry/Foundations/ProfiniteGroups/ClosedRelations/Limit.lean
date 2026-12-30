import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.ProfinitePowerExistence
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.LimitPoint

namespace PadicSections
namespace G

theorem continuousHomOfFiniteLevels_holds : ContinuousHomOfFiniteLevels := by
  intro G' G _ _ _ _ D h01 h5
  obtain ⟨_, _, _⟩ := h01.isProfinite₂
  obtain ⟨_, _, _⟩ := h01.prof'
  obtain ⟨U, hU, h5'⟩ := h5
  obtain ⟨f, hf⟩ := exists_map_approx_hom_mod_open_normal D U h5'
  have hmul : ∀ g h, f (g * h) = f g * f h := fun g h =>
    eq_of_forall_openNormal_mem _ _ fun N hN => (hf ⟨N, hN⟩).1 g h
  let th : G' →* G := MonoidHom.mk' f hmul
  have hc : Continuous th := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one]
    intro V hV
    obtain ⟨W, hWV, hWo, h1W⟩ := mem_nhds_iff.mp hV
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo h1W
    have hHe : IsOpenNormalSubgroup H.toSubgroup := ⟨H.isOpen, inferInstance⟩
    refine Filter.mem_map.mpr (Filter.mem_of_superset ((hU _ hHe).1.mem_nhds (U H.toSubgroup).one_mem) ?_)
    intro g hg
    exact hWV (hH ((hf ⟨_, hHe⟩).2.2 g hg))
  refine ⟨th, hc, fun g => ?_⟩
  let K : {N : Subgroup G // IsOpenNormalSubgroup N} → Set G := fun i =>
    {x | (g, x) ∈ D.CC} ∩ {x | ∃ k : ℤ, x⁻¹ * f g ^ k ∈ i.1}
  have hKcl : ∀ i, IsClosed (K i) := by
    intro i
    refine (h01.closed.preimage (continuous_const.prodMk continuous_id)).inter ?_
    refine isClosed_of_saturated_isOpen_subgroup i.1 i.2.1 _ ?_
    intro a z haz hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k, ?_⟩
    have e : a⁻¹ * f g ^ k = (a⁻¹ * z) * (z⁻¹ * f g ^ k) := by group
    rw [e]
    exact i.1.mul_mem haz hk
  have hKmono : ∀ i j : {N : Subgroup G // IsOpenNormalSubgroup N}, i.1 ≤ j.1 → K i ⊆ K j := by
    intro i j hij x hx
    obtain ⟨h1, k, hk⟩ := hx
    exact ⟨h1, k, hij hk⟩
  have hKne : ∀ i, (K i).Nonempty := by
    intro i
    obtain ⟨x, hx, k, hk⟩ := (hf i).2.1 g
    exact ⟨x, hx, k, hk⟩
  obtain ⟨x, hx⟩ := exists_mem_iInter_of_openNormal K hKmono hKne hKcl
  have hz : ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → 0 < N.index →
      (QuotientGroup.mk x : G ⧸ N) ∈ Subgroup.zpowers (QuotientGroup.mk (f g) : G ⧸ N) := by
    intro N _ hN _
    obtain ⟨_, k, hk⟩ := hx ⟨N, hN, inferInstance⟩
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [← QuotientGroup.mk_zpow]
    exact (QuotientGroup.eq.mpr hk).symm
  obtain ⟨a, ha⟩ := exists_isProfinitePow_of_mem_zpowers x (f g) hz
  have htop : IsOpenNormalSubgroup (⊤ : Subgroup G) := ⟨by rw [Subgroup.coe_top]; exact isOpen_univ, inferInstance⟩
  exact ⟨a, x, ha, (hx ⟨⊤, htop⟩).1⟩

end G
end PadicSections
