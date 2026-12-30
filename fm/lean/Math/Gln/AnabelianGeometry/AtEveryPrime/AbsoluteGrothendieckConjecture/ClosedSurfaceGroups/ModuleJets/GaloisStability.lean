import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {B : BaseAtEveryPrime p} (c : CapAtEveryPrime p B)

theorem rad_keep_atEveryPrime (σ : B.H0) (y : c.F) (hy : y ∈ Up.L0.Rad c.x) : c.ρ σ y ∈ Up.L0.Rad c.x := by
  rw [← c.pr_ker] at hy ⊢
  rw [c.pr_eq, hy, map_one]

theorem isQuotientMap_pr_atEveryPrime : IsQuotientMap c.pr := c.pr_cont.isClosedMap.isQuotientMap c.pr_cont c.pr_surjective₅

theorem bar_open_atEveryPrime {V : Subgroup c.F} (hVo : IsOpen (V : Set c.F)) (hN : Up.L0.Rad c.x ≤ V) :
    IsOpen (V.map c.pr : Set B.F) := by
  rw [← (isQuotientMap_pr_atEveryPrime c).isOpen_preimage, ← Subgroup.coe_comap, Subgroup.comap_map_eq_self fun y hy =>
    hN ((c.pr_ker y).1 hy)]
  exact hVo

theorem mem_iSup_eigenspace_of_rad_invariant_atEveryPrime (hH : AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ) {V : Subgroup c.F} (hVn : V.Normal) (hVo : IsOpen (V : Set c.F))
    (hN : Up.L0.Rad c.x ≤ V) {T : Module.End ℂ_[p] (c.F → ℂ_[p])} (hT : IsSen p (ac p c.ρ) T) {j : ℕ}
    (hFn : ∀ g, IsQuotientJetFunctional p (Up.L0.Rad c.x) V j g → g ∈ Fn p (ac p c.ρ)) {f : c.F → ℂ_[p]}
    (hf : IsQuotientJetFunctional p (Up.L0.Rad c.x) V j f) (h0 : ∀ v : V, ∀ r ∈ Up.L0.Rad c.x, f (v * r) = f v) :
    f ∈ ⨆ ν, T.eigenspace ν := by
  have h1 : ∀ y y', c.pr y = c.pr y' → f y = f y' := fun y y' h => by
    have hr : y * y'⁻¹ ∈ Up.L0.Rad c.x := (c.pr_ker _).1 (by simp [h])
    have e1 := hf.2 _ hr 1 V.one_mem y'
    have e2 := h0 1 _ hr
    simp only [one_mul, inv_mul_cancel_right, OneMemClass.coe_one] at e1 e2
    linear_combination e1 + e2
  let g : B.F → ℂ_[p] := fun z => f (Function.surjInv c.pr_surjective₅ z)
  have hg : ∀ y, g (c.pr y) = f y := fun y => h1 _ _ (Function.surjInv_eq c.pr_surjective₅ _)
  have hJ : IsJetFunctional p (V.map c.pr) j g := by
    refine ⟨(isQuotientMap_pr_atEveryPrime c).continuous_iff.2 (hf.1.1.congr fun y => (hg y).symm), by rw [← map_one c.pr, hg, hf.1.2.1],
      ?_, fun l hl hlen y => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ y
      obtain ⟨y, rfl⟩ := c.pr_surjective₅ y
      simp only [← map_mul, hg]
      exact hf.1.2.2.1 u hu v hv w hw y
    · obtain ⟨l', hl', rfl⟩ := exists_list_lift_of_mem_map c.pr V l hl
      obtain ⟨y, rfl⟩ := c.pr_surjective₅ y
      rw [← dif_comp_map]
      simp only [← map_mul, hg]
      exact hf.1.2.2.2 l' hl' (by simpa using hlen) y
  obtain ⟨H, hHo, hH0, hS⟩ := hH _ (hVn.map _ c.pr_surjective₅) (bar_open_atEveryPrime c hVo hN) j
  have h2 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] c.pr) (hS g hJ)
  rw [Submodule.map_span, show LinearMap.funLeft ℂ_[p] ℂ_[p] c.pr g = f from funext hg] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨g', ⟨h3, k, hk⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (k : ℂ_[p]) (Module.End.mem_eigenspace_iff.2
    (Top.weightVectorIsEigenvector_holds_atEveryPrime p c.hyp.1.1 _ _ T hT _ (hFn _ ⟨jetF_comp c.pr c.pr_cont (fun v hv => Subgroup.mem_map_of_mem _ hv)
      (AddMonoidHom.id _) continuous_id h3, fun r hr w _ y => ?_⟩) H k hHo fun σ hσ y => ?_))
  · simp [(c.pr_ker r).2 hr]
  · simp only [ac, dif_pos (hH0 hσ), LinearMap.funLeft_apply, c.pr_eq]
    exact hk ⟨σ, hH0 hσ⟩ hσ _

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
