import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth

theorem profinite_generators_of_finite_quotients : Lim_Cut := by
  intro F _ _ _ _ _ _ d hQ
  let Y : OpenNormalSubgroup F → Set (Fin d → F) :=
    fun N => {y | Subgroup.closure (Set.range y) ⊔ N.toSubgroup = ⊤}
  have key : ∀ (N : OpenNormalSubgroup F) (y y' : Fin d → F),
      (∀ i, (y i)⁻¹ * y' i ∈ N.toSubgroup) → y ∈ Y N → y' ∈ Y N := by
    intro N y y' h hy
    show _ = ⊤
    rw [eq_top_iff, ← show Subgroup.closure (Set.range y) ⊔ N.toSubgroup = ⊤ from hy]
    refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have e : y i = y' i * ((y i)⁻¹ * y' i)⁻¹ := by group
    rw [SetLike.mem_coe, e]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩))
      (Subgroup.mem_sup_right (Subgroup.inv_mem _ (h i)))
  have nbhd : ∀ (N : OpenNormalSubgroup F) (y : Fin d → F),
      IsOpen {y' : Fin d → F | ∀ i, (y i)⁻¹ * y' i ∈ N.toSubgroup} := by
    intro N y
    have e : {y' : Fin d → F | ∀ i, (y i)⁻¹ * y' i ∈ N.toSubgroup} =
        ⋂ i, (fun y' : Fin d → F => (y i)⁻¹ * y' i) ⁻¹' (N.toSubgroup : Set F) := by
      ext y'; simp
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      N.toOpenSubgroup.isOpen.preimage (continuous_const.mul (continuous_apply i))
  have hcl : ∀ N, IsClosed (Y N) := by
    intro N
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨_, ?_, nbhd N y, fun i => by simp⟩
    intro y' hy' hy'Y
    apply hy
    refine key N y' y (fun i => ?_) hy'Y
    have := Subgroup.inv_mem _ (hy' i)
    simpa [mul_inv_rev] using this
  have hne : ∀ N, (Y N).Nonempty := by
    intro N
    have : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
    have : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.toOpenSubgroup.isOpen
    obtain ⟨y', hy'⟩ := hQ (F ⧸ N.toSubgroup) (QuotientGroup.mk' N.toSubgroup)
      ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)
      (QuotientGroup.mk'_surjective _)
    choose y hy using fun i => QuotientGroup.mk'_surjective N.toSubgroup (y' i)
    refine ⟨y, ?_⟩
    show _ = ⊤
    rw [eq_top_iff]
    intro a _
    have ha : QuotientGroup.mk' N.toSubgroup a ∈ Subgroup.closure (Set.range y') := by
      rw [hy']; trivial
    have e : Set.range y' = QuotientGroup.mk' N.toSubgroup '' Set.range y := by
      rw [← Set.range_comp]; congr 1; funext i; exact (hy i).symm
    rw [e, ← MonoidHom.map_closure] at ha
    obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.1 ha
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hba
    have e2 : a = b * (b⁻¹ * a) := by group
    rw [e2]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hba)
  have hdir : Directed (· ⊇ ·) Y := by
    intro N₁ N₂
    refine ⟨N₁ ⊓ N₂, fun y hy => eq_top_mono (sup_le_sup_left (fun a ha => ha.1) _) hy,
      fun y hy => eq_top_mono (sup_le_sup_left (fun a ha => ha.2) _) hy⟩
  have : Nonempty (OpenNormalSubgroup F) := ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Y hdir hne
    (fun N => (hcl N).isCompact) hcl
  rw [Set.mem_iInter] at hy
  refine ⟨y, eq_top_iff.2 fun a _ => ?_⟩
  by_contra ha
  set K := (Subgroup.closure (Set.range y)).topologicalClosure with hK
  have hKc : IsClosed (K : Set F) := Subgroup.isClosed_topologicalClosure _
  have hU : IsOpen {n : F | a * n ∉ K} :=
    hKc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa using ha)
  have hyN : Subgroup.closure (Set.range y) ⊔ N.toSubgroup = ⊤ := hy N
  have haN : a ∈ Subgroup.closure (Set.range y) ⊔ N.toSubgroup := by rw [hyN]; trivial
  obtain ⟨b, hb, n, hn, hbn⟩ := Subgroup.mem_sup_of_normal_right.1 haN
  have hn' : n⁻¹ ∈ (N : Set F) := N.toSubgroup.inv_mem hn
  have hb' : b ∈ K := Subgroup.le_topologicalClosure _ hb
  apply hN hn'
  have e : a * n⁻¹ = b := by rw [← hbn]; group
  rw [e]
  exact hb'

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
