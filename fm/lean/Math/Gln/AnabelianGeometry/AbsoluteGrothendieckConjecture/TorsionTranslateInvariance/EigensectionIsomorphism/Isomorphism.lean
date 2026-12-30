import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.Surjective

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem map_sum_and_pred_sum {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {P : PowerSeries CC → Prop}
    (F : PowerSeries CC → CC) (hadd : ∀ f g, P f → P g → F (f + g) = F f + F g ∧ P (f + g))
    (hP0 : P 0) (h0 : F 0 = 0) {ι : Type*} (s : Finset ι) (u : ι → PowerSeries CC)
    (hu : ∀ i ∈ s, P (u i)) : F (∑ i ∈ s, u i) = ∑ i ∈ s, F (u i) ∧ P (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0, hP0]
  | insert a s ha ih =>
    obtain ⟨e, hs⟩ := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨e2, h2⟩ := hadd _ _ (hu a (Finset.mem_insert_self a s)) hs
    exact ⟨by rw [e2, e], h2⟩

variable (p : ℕ) [Fact p.Prime]

theorem iso_main : EigensectionIsoReduction p := by
  intro hF hD CC _ _ _ _ _ io h h' k R R' β β0 c T δ T0 δ0 hio hL hL0 hc hcb hrng hT0 hIsoD x hFD
  obtain ⟨m, n, q, ξ, Ψ, Θ, Θ', hq1, hq2, hξ1, hξ2, hΨ, hΘ, hΨΘ, hΘΘ', hdl, hdj, hTh⟩ := hIsoD
  obtain ⟨hIsHolomorphicOverRadius, hPsi, -⟩ := hF CC io h β hio hL
  obtain ⟨hyp180, -⟩ := hF CC io h' β0 hio hL0
  obtain ⟨hDA, hDB⟩ := hD CC io h h' k β β0 c hio hL hL0 hc hcb hrng
  have hindn := (hDB (Fin n) ξ hξ2).1
  have hdec := (hDB (Fin n) ξ hξ2).2 hξ1
  have hindq := (hDB (Option (Fin m)) (fun o => Option.elim o 0 q) (opt_dist hq1 hq2)).1
  have hK := holomorphicClosure_mem_KK_iff hIsHolomorphicOverRadius hL T δ x
  have hK0 := holomorphicClosure_mem_KK_iff hyp180 hL0 T0 δ0 x
  have hinto : ∀ w ∈ KK β0 T0 δ0 x, izΦ Ψ w ∈ KK β T δ x := fun w hw =>
    (hK _).2 (comparisonMap_isEig_and_dd_eq_zero hIsHolomorphicOverRadius (fun f hf => (hDA f hf).1) hΨ hdl hTh ((hK0 w).1 hw))
  have hinj0 : ∀ w ∈ KK β0 T0 δ0 x, izΦ Ψ w = 0 → w = 0 := by
    intro w hw h0
    have hH := ((hK0 w).1 hw).1.1
    have := eq_zero_of_hol_of_mulVec_eq_zero hyp180 hindn hΘ hΨΘ hΘΘ' (Sum.elim w (0 : Fin m → PowerSeries CC))
      (by rintro (l | j); exacts [hH l, hol_zero_series]) (by rw [mulVec_sum_elim_zero_eq_comparisonMap]; exact h0)
    funext l; exact congrFun this (Sum.inl l)
  let f0 : KK β0 T0 δ0 x →ₗ[CC] KK β T δ x :=
    ((comparisonLinearMap Ψ).domRestrict (KK β0 T0 δ0 x)).codRestrict (KK β T δ x) fun w => hinto w.1 w.2
  have hinj : Function.Injective f0 :=
    (injective_iff_map_eq_zero f0).2 fun a ha => Subtype.ext (hinj0 a.1 a.2 (congrArg Subtype.val ha))
  have hsurj : Function.Surjective f0 := by
    rintro ⟨w, hw⟩
    obtain ⟨u', hu', hwu⟩ := eigensection_comparison_surjective hyp180 hL hL0 hdec hindn hindq hΘ hΨΘ hΘΘ' hdl hdj hTh hT0 ((hK w).1 hw)
    exact ⟨⟨u', (hK0 _).2 hu'⟩, Subtype.ext hwu.symm⟩
  let e := LinearEquiv.ofBijective f0 ⟨hinj, hsurj⟩
  haveI : FiniteDimensional CC (KK β0 T0 δ0 x) := LinearEquiv.finiteDimensional e.symm
  refine ⟨this, e.finrank_eq, ?_⟩
  have hKY : KernelEigensectionsVanishingAtZero β0 T0 δ0 x ≤ KK β0 T0 δ0 x := Submodule.span_le.2 fun w hw => hw.1
  have hJK : KernelEigensectionsVanishingAtTorsion β T δ k x ≤ KK β T δ x := Submodule.span_le.2 fun w hw => hw.1
  haveI : FiniteDimensional CC (KernelEigensectionsVanishingAtTorsion β T δ k x) := Submodule.finiteDimensional_of_le hJK
  have hmap : Submodule.map (comparisonLinearMap Ψ) (KernelEigensectionsVanishingAtZero β0 T0 δ0 x) ≤ KernelEigensectionsVanishingAtTorsion β T δ k x := by
    unfold KernelEigensectionsVanishingAtZero
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨w, ⟨hwK, hw0⟩, rfl⟩
    refine Submodule.subset_span ⟨hinto w hwK, fun ψ hψ r => ?_⟩
    have hT : Tors β ψ := by
      refine ⟨⟨k, hψ⟩, fun a ha => ?_⟩
      have h1 := hcb a
      rw [ha, norm_zero] at h1
      have h2 : ‖a‖ ≤ 0 := by nlinarith [norm_nonneg a]
      rw [norm_le_zero_iff.1 h2, AddChar.map_zero_eq_one]
    obtain ⟨-, -, hvm, hvC, -⟩ := hPsi ψ hT
    have hH := ((hK0 w).1 hwK).1.1
    have hv0 : val β ψ 0 = 0 := by simpa using hvC 0
    have := map_sum_and_pred_sum (val β ψ) (fun f g hf hg => ⟨(hvm f g hf hg).1, hol_add_of_closed hIsHolomorphicOverRadius hf hg⟩) hol_zero_series hv0
      Finset.univ (fun l => Ψ r (Sum.inl l) * w l)
      fun l _ => hol_mul_of_closed hIsHolomorphicOverRadius (hΨ r _) ((hDA _ (hH l)).1)
    change val β ψ (∑ l, Ψ r (Sum.inl l) * w l) = 0
    rw [this.1]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [(hvm _ _ (hΨ r _) ((hDA _ (hH l)).1)).2, (hDA _ (hH l)).2 ψ hψ, hw0 l, mul_zero]
  let f1 : KernelEigensectionsVanishingAtZero β0 T0 δ0 x →ₗ[CC] KernelEigensectionsVanishingAtTorsion β T δ k x :=
    ((comparisonLinearMap Ψ).domRestrict (KernelEigensectionsVanishingAtZero β0 T0 δ0 x)).codRestrict (KernelEigensectionsVanishingAtTorsion β T δ k x)
      fun w => hmap (Submodule.mem_map_of_mem w.2)
  have hinj1 : Function.Injective f1 :=
    (injective_iff_map_eq_zero f1).2 fun a ha =>
      Subtype.ext (hinj0 a.1 (hKY a.2) (congrArg Subtype.val ha))
  exact LinearMap.finrank_le_finrank_of_injective hinj1

end
end AbsoluteGrothendieck.W72.Iso
