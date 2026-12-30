import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.SenOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.QuotientFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.Differences

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dif_comp_map {G G' A : Type} [Group G] [Group G'] [AddCommGroup A] (φ : G →* G') (l : List G) :
    ∀ k : G' → A, dif l (fun z => k (φ z)) = dif (l.map φ) k := by
  induction l with
  | nil => intro k; simp [dif]
  | cons v l ih => intro k; simp only [dif, List.map_cons, map_mul]; exact ih fun y => k (φ v * y) - k y

theorem exists_list_lift_of_mem_map {G G' : Type} [Group G] [Group G'] (φ : G →* G') (V : Subgroup G) :
    ∀ l : List G', (∀ v ∈ l, v ∈ V.map φ) → ∃ l' : List G, (∀ v ∈ l', v ∈ V) ∧ l'.map φ = l
  | [], _ => ⟨[], by simp, rfl⟩
  | v :: l, h => by
    obtain ⟨l', h1, h2⟩ := exists_list_lift_of_mem_map φ V l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    obtain ⟨u, hu, rfl⟩ := h v (by simp)
    exact ⟨u :: l', by simpa using ⟨hu, h1⟩, by simp [h2]⟩

theorem jetF_comp {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (φ : G →* G')
    (hφ : Continuous φ) {V : Subgroup G} {V' : Subgroup G'} (hV : ∀ v ∈ V, φ v ∈ V') (τ : ℂ_[p] →+ ℂ_[p])
    (hτ : Continuous τ) {j : ℕ} {f : G' → ℂ_[p]} (hf : IsJetFunctional p V' j f) : IsJetFunctional p V j fun y => τ (f (φ y)) := by
  refine ⟨hτ.comp (hf.1.comp hφ), by simp [hf.2.1], fun u hu v hv w hw y => ?_, fun l hl hlen y => ?_⟩
  · simp only [map_mul, ← map_sub, hf.2.2.1 _ (hV u hu) _ (hV v hv) _ (hV w hw)]
  · simp only [map_mul, ← map_sub]
    rw [AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_map τ, dif_comp_map φ l fun z => f (z * φ y) - f z, hf.2.2.2 _ (fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact hV u (hl u hu)) (by simpa using hlen), map_zero]

theorem isQuotientJetFunctional_galois_twist {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}
    (hAct : isJointlyContinuousAction p H0 F ρ) {N V : Subgroup F} {σ : padicInertiaSubgroup p} (h0 : σ ∈ H0) (hV : ∀ v ∈ V, ρ ⟨σ, h0⟩ v ∈ V)
    (hN : ∀ v ∈ N, ρ ⟨σ, h0⟩ v ∈ N) {j : ℕ} {f : F → ℂ_[p]} (hf : IsQuotientJetFunctional p N V j f) :
    IsQuotientJetFunctional p N V j fun y => σ⁻¹ • f (ac p ρ σ y) := by
  simp only [ac, dif_pos h0]
  have hc : Continuous fun z : ℂ_[p] => σ⁻¹ • z := continuous_const_smul σ⁻¹
  refine ⟨jetF_comp (ρ ⟨σ, h0⟩).toMonoidHom (hAct.comp (continuous_const.prodMk continuous_id)) hV
    (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹).toAddMonoidHom hc hf.1,
    fun r hr w hw y => ?_⟩
  have := congrArg (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹) (hf.2 _ (hN r hr) _ (hV w hw) (ρ ⟨σ, h0⟩ y))
  simp only [map_sub, ← map_mul] at this
  exact this

variable {B : Base p} (c : Cap p B)

theorem rad_keep (σ : B.H0) (y : c.F) (hy : y ∈ Up.L0.Rad c.x) : c.ρ σ y ∈ Up.L0.Rad c.x := by
  rw [← c.pr_ker] at hy ⊢
  rw [c.pr_eq, hy, map_one]

theorem isQuotientMap_pr : IsQuotientMap c.pr := c.pr_cont.isClosedMap.isQuotientMap c.pr_cont c.pr_surjective₅

theorem bar_open {V : Subgroup c.F} (hVo : IsOpen (V : Set c.F)) (hN : Up.L0.Rad c.x ≤ V) :
    IsOpen (V.map c.pr : Set B.F) := by
  rw [← (isQuotientMap_pr c).isOpen_preimage, ← Subgroup.coe_comap, Subgroup.comap_map_eq_self fun y hy =>
    hN ((c.pr_ker y).1 hy)]
  exact hVo

theorem mem_iSup_eigenspace_of_rad_invariant (hH : AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ) {V : Subgroup c.F} (hVn : V.Normal) (hVo : IsOpen (V : Set c.F))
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
    refine ⟨(isQuotientMap_pr c).continuous_iff.2 (hf.1.1.congr fun y => (hg y).symm), by rw [← map_one c.pr, hg, hf.1.2.1],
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
  obtain ⟨H, hHo, hH0, hS⟩ := hH _ (hVn.map _ c.pr_surjective₅) (bar_open c hVo hN) j
  have h2 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] c.pr) (hS g hJ)
  rw [Submodule.map_span, show LinearMap.funLeft ℂ_[p] ℂ_[p] c.pr g = f from funext hg] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨g', ⟨h3, k, hk⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (k : ℂ_[p]) (Module.End.mem_eigenspace_iff.2
    (Top.weightVectorIsEigenvector_holds p c.hyp.1.1 _ _ T hT _ (hFn _ ⟨jetF_comp c.pr c.pr_cont (fun v hv => Subgroup.mem_map_of_mem _ hv)
      (AddMonoidHom.id _) continuous_id h3, fun r hr w _ y => ?_⟩) H k hHo fun σ hσ y => ?_))
  · simp [(c.pr_ker r).2 hr]
  · simp only [ac, dif_pos (hH0 hσ), LinearMap.funLeft_apply, c.pr_eq]
    exact hk ⟨σ, hH0 hσ⟩ hσ _

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
