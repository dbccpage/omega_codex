import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.NormalSubgroupCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Dimension

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : Base p} (c : Cap p B)

theorem eigen_conj_cusp_eq_zero_of_weight_ne_one {M : Subgroup c.F} (hMn : M.Normal) (hMo : IsOpen (M : Set c.F)) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ B.H0) {k : ℤ} {φ : M → ℂ_[p]} (hφ : isCyclotomicEigenHom p c.ρ M H k φ)
    (hk : k ≠ 1) (i : Fin c.n) (t : c.F) (hd : t * c.x i * t⁻¹ ∈ M) : φ ⟨_, hd⟩ = 0 := by
  obtain ⟨⟨p2, hH0o, hPro, -, hAct, -⟩, hMS, hMk⟩ := c.hyp
  choose e he he1 _ using id hMk
  obtain ⟨H', hH', -, hL⟩ := CuspGroups₂.cuspConjugatorsInNormalSubgroup_of_markSys p c.ρ (SurfaceGroupDouble.dbl_main p) p2 hH0o hPro hMS hAct hMk e he he1 M hMn hMo
  have haM : t * e i (Multiplicative.ofAdd 1) * t⁻¹ ∈ M := by rw [he1]; exact hd
  have hda : (⟨_, hd⟩ : M) = ⟨_, haM⟩ := Subtype.ext (by simp only [he1])
  rw [hda]
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two p2) (H ⊓ H') (FiniteFunctionAlgebra.alg_open_inf p hH hH') (1 - k) (by omega) _ ?_
  intro σ hσ
  set σ0 : B.H0 := ⟨σ, hH0 hσ.1⟩ with hσ0
  obtain ⟨h1, h2⟩ := hL σ0 hσ.2
  obtain ⟨s, hs, hs'⟩ := h2 i
  obtain ⟨hu, hφu⟩ := CuspWeights.hom_conj_padic_power_mul p M hMo hφ.1 (e i) (he i) t 1 haM (inertiaCyclotomicCharVal p σ)
  have hw : t * ((t⁻¹ * c.ρ σ0 t) * s) * t⁻¹ ∈ M := hMn.conj_mem _ (M.mul_mem (h1 t) hs) t
  have hρ : c.ρ σ0 (t * e i (Multiplicative.ofAdd 1) * t⁻¹) = (t * ((t⁻¹ * c.ρ σ0 t) * s) * t⁻¹) *
      (t * e i (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * 1)) * t⁻¹) *
      (t * ((t⁻¹ * c.ρ σ0 t) * s) * t⁻¹)⁻¹ := by
    rw [map_mul, map_mul, map_inv, hs']
    show _ * (s * e i (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * 1)) * s⁻¹) * _ = _
    generalize e i (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * 1)) = y
    group
  have hρM : c.ρ σ0 (t * e i (Multiplicative.ofAdd 1) * t⁻¹) ∈ M := by
    rw [hρ]
    exact M.mul_mem (M.mul_mem hw hu) (M.inv_mem hw)
  have E1 := hφ.2 σ0 hσ.1 ⟨_, haM⟩ hρM
  have E2 : φ ⟨_, hρM⟩ = φ ⟨_, hu⟩ := by
    rw [← CuspWeights.cpHom_map_conj p hφ.1 ⟨_, hw⟩ ⟨_, hu⟩]
    congr 1
    exact Subtype.ext hρ
  rw [E2, hφu] at E1
  have E3 : cyclotomicCharPow p σ 1 * φ ⟨_, haM⟩ = cyclotomicCharPow p σ k * σ • φ ⟨_, haM⟩ := by
    simp only [cyclotomicCharPow, zpow_one]
    exact E1
  have h3 := congrArg (fun z => cyclotomicCharPow p σ (-k) * z) E3
  simp only [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul] at h3
  rw [← h3]
  congr 2
  ring

theorem killsInterCuspSubgroup_of_weight_ne_one {M : Subgroup c.F} (hMn : M.Normal) (hMo : IsOpen (M : Set c.F))
    (hN : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ M) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ B.H0) {k : ℤ} {φ : M → ℂ_[p]} (hφ : isCyclotomicEigenHom p c.ρ M H k φ)
    (hk : k ≠ 1) : KillsInterCuspSubgroup M φ := by
  have hle : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ GenusZeroAndOpenSubgroups.CappedGroupWeights.homKernelSubgroup p M φ hφ.1 := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z hz => ?_)
      (GenusZeroAndOpenSubgroups.CappedGroupWeights.isClosed_homKernelSubgroup p M (M.isClosed_of_isOpen hMo) φ hφ.1)
    obtain ⟨_, ⟨i, rfl⟩, hcj⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨t, rfl⟩ := isConj_iff.1 hcj
    have hd := hN (ClosedSurfaceGroupGalois.CycleJets.cyc_rad c.x t i (CuspGroups₂.grp_self _))
    exact ⟨hd, eigen_conj_cusp_eq_zero_of_weight_ne_one c hMn hMo hH hH0 hφ hk i t hd⟩
  intro r hr
  obtain ⟨_, h0⟩ := hle hr
  exact h0

theorem finiteDimensional_homs_of_isOpen {M : Subgroup c.F} (hMo : IsOpen (M : Set c.F)) : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) := by
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p c.F c.hyp.1.2.2.1 c.hyp.1.2.2.2.1 M hMo
  let L : ContinuousPadicComplexHoms p M →ₗ[ℂ_[p]] (Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : M → ℂ_[p]) (a i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  refine FiniteDimensional.of_injective L ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun f hf => Subtype.ext (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_zero_of_free M hMo a ha f f.2 fun i => congrFun hf i)

theorem exists_character_descent_projToImage (V : Subgroup c.F) (ψ : V →* ℂ_[p]ˣ) (h0 : ∀ r : V, (r : c.F) ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x → ψ r = 1) :
    ∃ χ : V.map c.pr →* ℂ_[p]ˣ, ∀ v, χ (projToImage c V v) = ψ v := by
  let q : V →* V.map c.pr := c.pr.subgroupMap V
  refine ⟨q.liftOfSurjective (projToImage_surjective c V) ⟨ψ, fun r hr => h0 r ((c.pr_ker _).1 (congrArg Subtype.val hr))⟩,
    fun v => ?_⟩
  exact q.liftOfRightInverse_comp_apply _ _ _ v

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
