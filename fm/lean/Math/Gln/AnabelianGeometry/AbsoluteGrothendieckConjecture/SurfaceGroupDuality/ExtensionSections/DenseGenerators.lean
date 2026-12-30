import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.FormAndCone
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem surface_generators_dense : Dense_Cut p := by
  intro V _ _ _ _ _ _ g n s hP hs
  rw [dense_iff_inter_open]
  rintro U hU ⟨u, hu⟩
  have hU' : (fun v : V => u * v) ⁻¹' U ∈ 𝓝 (1 : V) :=
    (hU.preimage (continuous_const_mul u)).mem_nhds (by simpa using hu)
  obtain ⟨N, hNo, hNn, hNU⟩ := exists_open_normal_subset_of_mem_nhds _ hU'
  have hq := proP_quotient_finite_and_isPGroup p hP N hNo
  have := hq.1
  set q : V →* V ⧸ N := QuotientGroup.mk' N with hqdef
  set K : Subgroup (V ⧸ N) := Subgroup.closure (Set.range fun j => q (s j)) with hK
  have hKp : IsPGroup p K := hq.2.to_subgroup K
  have hbK : ∀ j, q (s j) ∈ K := fun j => Subgroup.subset_closure ⟨j, rfl⟩
  let σ : Gen g n → K := fun j => ⟨q (s j), hbK j⟩
  have hr : surfaceRelator₄ (fun j => q (s j)) = 1 := by
    have h := map_surfaceRelator₅ q s
    rw [hs.1, map_one] at h
    exact h.symm
  have hσ : surfaceRelator₄ σ = 1 := by
    apply Subtype.ext
    have h1 := map_surfaceRelator₅ K.subtype σ
    show ((surfaceRelator₄ σ : K) : V ⧸ N) = 1
    exact h1.trans hr
  obtain ⟨f, hf, hfb⟩ := (hs.2 K hKp σ hσ).exists
  have hql : IsLocallyConstant (q : V → V ⧸ N) := isLocallyConstant_quotientGroup_mk N hNo
  have hg : IsLocallyConstant (K.subtype.comp f : V → V ⧸ N) := by
    rw [MonoidHom.coe_comp]; exact hf.comp _
  have huniq : q = K.subtype.comp f :=
    (hs.2 (V ⧸ N) hq.2 (fun j => q (s j)) hr).unique ⟨hql, fun j => rfl⟩
      ⟨hg, fun j => by simp [hfb j, σ]⟩
  have hKu : q u ∈ K := by
    have e := DFunLike.congr_fun huniq u
    rw [e]
    exact (f u).2
  have hqu : q u ∈ (Subgroup.closure (Set.range s)).map q := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; exact hKu
  obtain ⟨w, hw, hwq⟩ := hqu
  have hmem : u⁻¹ * w ∈ N := QuotientGroup.eq.1 hwq.symm
  refine ⟨w, ?_, hw⟩
  have := hNU hmem
  simpa using this

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
