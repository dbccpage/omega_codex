import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomExistence

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cross_unique {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] {V : Subgroup F} (hVo : IsOpen (V : Set F)) {d : ℕ} {g : Fin d → V}
    (hV : IsFreeProPBasis p V d g) (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ)
    {φ1 φ2 : V → ℂ_[p]} (h1 : φ1 ∈ crossedHomSubmodule p V ψ) (h2 : φ2 ∈ crossedHomSubmodule p V ψ)
    (he : ∀ i, φ1 (g i) = φ2 (g i)) : φ1 = φ2 := by
  obtain ⟨hloc, n, hn⟩ := hψ
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hVo).isCompact
  set ψ' := charToRootsOfUnity (n := n) ψ hn with hψ'
  have hδ := (crossedHomSubmodule p V ψ).sub_mem h1 h2
  set δ := φ1 - φ2 with hδdef
  obtain ⟨hδc, hδm⟩ := mem_crossedHomSubmodule_iff.1 hδ
  have hδg : ∀ i, δ (g i) = 0 := fun i => sub_eq_zero.2 (he i)
  let D : V →* rootsOfUnityAffineGroup p n := MonoidHom.mk' (fun v => (show rootsOfUnityAffineGroup p n from (δ v, ψ' v)))
    (fun v w => rootsOfUnityAffineGroup_ext (hδm v w) (map_mul ψ' v w))
  let E : V →* rootsOfUnityAffineGroup p n := affineOfRootOfUnity.comp ψ'
  have hψc := charToRootsOfUnity_cont ψ hloc hn
  have hDc : Continuous D := by
    show Continuous (fun v => ((δ v, ψ' v) : ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p]))
    exact hδc.prodMk hψc
  have hEc : Continuous E := by
    show Continuous (fun v => (((0 : ℂ_[p]), ψ' v) : ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p]))
    exact continuous_const.prodMk hψc
  set K := D.range with hK
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (by rw [MonoidHom.coe_range]; exact isCompact_range hDc)
  set C0 := Subgroup.closure (Set.range fun i => ψ' (g i)) with hyp100
  have hC0 : ∀ v, ψ' v ∈ C0 := by
    obtain ⟨f0, hf0, hf0g⟩ := (hV C0 (roots_pgroup.to_subgroup C0)
      (fun i => ⟨ψ' (g i), Subgroup.subset_closure ⟨i, rfl⟩⟩)).exists
    have hu := charToRootsOfUnity_unique hV ψ hloc hn (C0.subtype.comp f0)
      (by rw [MonoidHom.coe_comp]; exact hf0.comp _) (fun i => by simp [hf0g, hψ'])
    intro v
    have hv := DFunLike.congr_fun hu v
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hv
    rw [hψ', ← hv]
    exact (f0 v).2
  have hEK : ∀ v, E v ∈ K := by
    have hle : C0 ≤ K.comap affineOfRootOfUnity := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.mem_comap.2 (MonoidHom.mem_range.2 ⟨g i, rootsOfUnityAffineGroup_ext (hδg i) rfl⟩)
    intro v
    exact Subgroup.mem_comap.1 (hle (hC0 v))
  let D' : V →* K := D.rangeRestrict
  let E' : V →* K := E.codRestrict K hEK
  have hD'c : Continuous D' := hDc.subtype_mk _
  have hE'c : Continuous E' := hEc.subtype_mk _
  have hDE := (existsUnique_continuous_hom_proP_of_freeBasis (P := K) hV (sub_proP K) (fun i => D' (g i))).unique
    ⟨hD'c, fun _ => rfl⟩ ⟨hE'c, fun i => Subtype.ext (rootsOfUnityAffineGroup_ext (hδg i).symm rfl)⟩
  funext v
  have hv : δ v = 0 := congrArg (fun h : V →* K => ((h v : K) : rootsOfUnityAffineGroup p n).1) hDE
  exact sub_eq_zero.1 hv

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂
