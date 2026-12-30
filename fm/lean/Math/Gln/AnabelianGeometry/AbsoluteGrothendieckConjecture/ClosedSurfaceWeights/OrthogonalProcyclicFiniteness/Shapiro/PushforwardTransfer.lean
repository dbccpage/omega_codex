import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem quotientMapOfLE_smul {F : Type} [Group F] {U' U : Subgroup F} (hle : U' ≤ U) (a : F)
    (q : F ⧸ U') :
    Subgroup.quotientMapOfLE hle (a • q) = a • Subgroup.quotientMapOfLE hle q := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [MulAction.Quotient.smul_mk, Subgroup.quotientMapOfLE_apply_mk]

theorem cosetPushforward_eq_sum_fiber {F : Type} [Group F] {U' U : Subgroup F} (hle : U' ≤ U)
    [Fintype (F ⧸ U')] [DecidableEq (F ⧸ U)] (u : F → F ⧸ U' → ZMod p) (g : F) (q : F ⧸ U) :
    cosetPushforward p hle u g q = ∑ q', if Subgroup.quotientMapOfLE hle q' = q then u g q' else 0 := by
  unfold cosetPushforward
  rw [finsum_eq_sum_of_fintype]
  congr 1; funext q'; exact finsum_eq_if

theorem shapiroTransfer_holds : pushforwardEqTransfer p := by
  intro F _ _ _ _ _ _ U' U hle hU' u hu
  classical
  have hfin : Finite (F ⧸ U') := Subgroup.quotient_finite_of_isOpen U' hU'
  letI : Fintype (F ⧸ U') := Fintype.ofFinite _
  refine ⟨⟨fun q => ?_, fun g h => ?_⟩, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]; intro g
    have : ∀ q' : F ⧸ U', ∀ᶠ g' in 𝓝 g, u g' q' = u g q' := fun q' =>
      (IsLocallyConstant.iff_eventually_eq _).1 (hu.1 q') g
    filter_upwards [Filter.eventually_all.2 this] with g' hg'
    simp only [cosetPushforward, hg']
  · funext q
    simp only [Pi.add_apply]
    rw [cosetPushforward_eq_sum_fiber, cosetPushforward_eq_sum_fiber, cosetPushforward_eq_sum_fiber]
    have e1 : ∀ q', (if Subgroup.quotientMapOfLE hle q' = q then u (g * h) q' else 0) =
        (if Subgroup.quotientMapOfLE hle q' = q then u g q' else 0) +
        (if Subgroup.quotientMapOfLE hle q' = q then u h (g⁻¹ • q') else 0) := by
      intro q'; rw [hu.2 g h]; split_ifs <;> simp
    rw [Fintype.sum_congr _ _ e1, Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun q' => by
      simp only [MulAction.toPerm_apply, quotientMapOfLE_smul, smul_left_cancel_iff])
  · intro _ ϕ hϕ h
    letI : Fintype (U ⧸ U'.subgroupOf U) := (U'.subgroupOf U).fintypeQuotientOfFiniteIndex
    let s : U ⧸ U'.subgroupOf U → U := fun q => q.out
    have hs : ∀ q, ((s q : U) : U ⧸ U'.subgroupOf U) = q := fun q => QuotientGroup.out_eq' q
    let T : (U'.subgroupOf U).LeftTransversal := ⟨Set.range s, Subgroup.isComplement_range_left hs⟩
    have hT : ∀ q, ((T.2.leftQuotientEquiv q : U)) = s q := fun q =>
      Subgroup.IsComplement.leftQuotientEquiv_apply hs q
    have hhT : ∀ q, (((h • T).2.leftQuotientEquiv q : U)) = h * s (h⁻¹ • q) := fun q => by
      rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hT]; rfl
    have htr : Multiplicative.toAdd (ϕ.transfer h) =
        ∑ q : U ⧸ U'.subgroupOf U, u (((s q : U) : F)⁻¹ * ((h : F) * ((s (h⁻¹ • q) : U) : F)))
          ((1 : F) : F ⧸ U') := by
      rw [MonoidHom.transfer_def ϕ T h]
      simp only [Subgroup.leftTransversals.diff, toAdd_prod, hϕ]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hT, hhT]
    have hq1 : ∀ q : U ⧸ U'.subgroupOf U,
        Subgroup.quotientMapOfLE hle (((s q : U) : F) : F ⧸ U') = ((1 : F) : F ⧸ U) := fun q => by
      rw [Subgroup.quotientMapOfLE_apply_mk, quotient_mk_eq_mk_one_iff_mem]; exact (s q).2
    let e : U ⧸ U'.subgroupOf U → F ⧸ U' := fun q => (((s q : U) : F) : F ⧸ U')
    have he : Function.Injective e := by
      intro q₁ q₂ h12
      rw [← hs q₁, ← hs q₂]
      simp only [e] at h12
      rw [QuotientGroup.eq] at h12 ⊢
      rw [Subgroup.mem_subgroupOf]; simpa using h12
    have hrange : ∀ q' : F ⧸ U', Subgroup.quotientMapOfLE hle q' = ((1 : F) : F ⧸ U) →
        ∃ q, e q = q' := by
      intro q' hq'
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q'
      rw [Subgroup.quotientMapOfLE_apply_mk, quotient_mk_eq_mk_one_iff_mem] at hq'
      refine ⟨((⟨t, hq'⟩ : U) : U ⧸ U'.subgroupOf U), ?_⟩
      have h2 := hs ((⟨t, hq'⟩ : U) : U ⧸ U'.subgroupOf U)
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h2
      simp only [e]; rw [QuotientGroup.eq]; simpa using h2
    have hL : cosetPushforward p hle u h ((1 : F) : F ⧸ U) = ∑ q : U ⧸ U'.subgroupOf U, u h (e q) := by
      rw [cosetPushforward_eq_sum_fiber, ← Finset.sum_filter]
      have : Finset.univ.filter (fun q' => Subgroup.quotientMapOfLE hle q' = ((1 : F) : F ⧸ U)) =
          Finset.univ.image e := by
        ext q'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hq; exact hrange q' hq
        · rintro ⟨q, rfl⟩; exact hq1 q
      rw [this, Finset.sum_image (fun a _ b _ hab => he hab)]
    have hterm : ∀ q, u h (e q) =
        u (((s q : U) : F)⁻¹ * ((h : F) * ((s (h⁻¹ • q) : U) : F))) ((1 : F) : F ⧸ U') +
        u ((s (h⁻¹ • q) : U) : F)⁻¹ ((1 : F) : F ⧸ U') - u ((s q : U) : F)⁻¹ ((1 : F) : F ⧸ U') := by
      intro q
      have h3 : ((h⁻¹ * s q : U) : U ⧸ U'.subgroupOf U) = ((s (h⁻¹ • q) : U) : U ⧸ U'.subgroupOf U) := by
        rw [hs, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hs]
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h3
      have hx : ((s q : U) : F)⁻¹ * ((h : F) * ((s (h⁻¹ • q) : U) : F)) ∈ U' := by
        simpa [mul_assoc] using h3
      have e2 : ((s q : U) : F)⁻¹ * (h : F) =
          (((s q : U) : F)⁻¹ * ((h : F) * ((s (h⁻¹ • q) : U) : F))) * ((s (h⁻¹ • q) : U) : F)⁻¹ := by
        group
      simp only [e]
      rw [cosetCrossedMap_apply_coset hu, e2, cosetCrossedMap_mul_of_mem hu _ _ hx]
    have hre : ∑ q : U ⧸ U'.subgroupOf U, u ((s (h⁻¹ • q) : U) : F)⁻¹ ((1 : F) : F ⧸ U') =
        ∑ q : U ⧸ U'.subgroupOf U, u ((s q : U) : F)⁻¹ ((1 : F) : F ⧸ U') :=
      Fintype.sum_equiv (MulAction.toPerm h⁻¹) _ _ (fun q => rfl)
    rw [hL, htr, Fintype.sum_congr _ _ hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hre]
    ring

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
