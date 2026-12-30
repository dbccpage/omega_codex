import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.InvariantCharacters

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nakayama_invariantCharacterExists_holds : nakayamaInvariantCharacterExists p := by
  intro Φ _ _ _ _ _ _ R₀ R hP hR₀n hRn hR₀c hRc hlt
  obtain ⟨y, hyR, hyR₀⟩ := SetLike.exists_of_lt hlt
  have hWo : IsOpen {u : Φ | y * u ∉ R₀} :=
    hR₀c.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1W : (1 : Φ) ∈ {u : Φ | y * u ∉ R₀} := by
    show y * 1 ∉ R₀
    rwa [mul_one]
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo h1W
  have hU₀n : H.toSubgroup.Normal := H.isNormal'
  have hU₀o : IsOpen (H.toSubgroup : Set Φ) := H.isOpen'
  have hHy : ∀ z ∈ H.toSubgroup, y * z ∉ R₀ := fun z hz => hH hz
  have : Finite (Φ ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ hU₀o
  obtain ⟨n, hn⟩ := hP H.toSubgroup hU₀o hU₀n
  have hQ : IsPGroup p (Φ ⧸ H.toSubgroup) :=
    IsPGroup.of_card (show Nat.card (Φ ⧸ H.toSubgroup) = p ^ n from hn)
  have hfs := QuotientGroup.mk'_surjective (N := H.toSubgroup)
  have hN₀n : (R₀.map (QuotientGroup.mk' H.toSubgroup)).Normal := Subgroup.Normal.map hR₀n _ hfs
  have hNn : (R.map (QuotientGroup.mk' H.toSubgroup)).Normal := Subgroup.Normal.map hRn _ hfs
  have hlt' : R₀.map (QuotientGroup.mk' H.toSubgroup) < R.map (QuotientGroup.mk' H.toSubgroup) := by
    refine lt_of_le_of_ne (Subgroup.map_mono hlt.le) ?_
    intro h
    have hy' : QuotientGroup.mk' H.toSubgroup y ∈ R₀.map (QuotientGroup.mk' H.toSubgroup) := by
      rw [h]; exact Subgroup.mem_map_of_mem _ hyR
    obtain ⟨r₀, hr₀, hr₀y⟩ := Subgroup.mem_map.mp hy'
    have hz : y⁻¹ * r₀ ∈ H.toSubgroup := by
      rw [← QuotientGroup.eq_one_iff]
      show QuotientGroup.mk' H.toSubgroup (y⁻¹ * r₀) = 1
      rw [map_mul, map_inv, hr₀y, inv_mul_cancel]
    apply hHy _ hz
    rw [mul_inv_cancel_left]
    exact hr₀
  obtain ⟨χ, hχa, hχc, hχ0, q, hqN, hq⟩ := exists_invariant_character_of_normal_lt p hQ _ _ hlt'
  refine ⟨(R.map (QuotientGroup.mk' H.toSubgroup)).comap (QuotientGroup.mk' H.toSubgroup),
    Subgroup.Normal.comap hNn _, ?_, ?_, fun g => χ (QuotientGroup.mk' H.toSubgroup g), ?_, ?_, ?_,
    ?_, ?_⟩
  · refine Subgroup.isOpen_mono (fun u hu => ?_) hU₀o
    rw [Subgroup.mem_comap]
    have h2 : QuotientGroup.mk' H.toSubgroup u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    rw [h2]
    exact Subgroup.one_mem _
  · intro r hr
    exact Subgroup.mem_comap.mpr (Subgroup.mem_map_of_mem _ hr)
  · have : DiscreteTopology (Φ ⧸ H.toSubgroup) := QuotientGroup.discreteTopology hU₀o
    exact (IsLocallyConstant.of_discrete χ).comp_continuous QuotientGroup.continuous_mk
  · intro a ha b hb
    show χ (QuotientGroup.mk' H.toSubgroup (a * b)) = χ (QuotientGroup.mk' H.toSubgroup a) +
      χ (QuotientGroup.mk' H.toSubgroup b)
    rw [map_mul]
    exact hχa _ (Subgroup.mem_comap.mp ha) _ (Subgroup.mem_comap.mp hb)
  · intro g y hy
    show χ (QuotientGroup.mk' H.toSubgroup (g * y * g⁻¹)) = χ (QuotientGroup.mk' H.toSubgroup y)
    rw [map_mul, map_mul, map_inv]
    exact hχc _ _ (Subgroup.mem_comap.mp hy)
  · intro y hy
    exact hχ0 _ (Subgroup.mem_map_of_mem _ hy)
  · obtain ⟨r, hr, hrq⟩ := Subgroup.mem_map.mp hqN
    refine ⟨r, hr, ?_⟩
    show χ (QuotientGroup.mk' H.toSubgroup r) ≠ 0
    rw [hrq]
    exact hq

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
