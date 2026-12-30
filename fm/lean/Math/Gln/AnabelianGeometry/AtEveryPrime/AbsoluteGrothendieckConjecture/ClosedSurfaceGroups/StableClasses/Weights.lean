import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Weights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Transfer


namespace AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem cs_eig_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) {d : F} (hd1 : d ≠ 1) :
    ∃ (N V0 : Subgroup F) (hdV : d ∈ V0) (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (ψ : V0 → ℂ_[p]),
      N.Normal ∧ IsOpen (N : Set F) ∧ (∀ x ∈ N, x ∈ V0) ∧ IsOpen (V0 : Set F) ∧
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V0 ∧ isCyclotomicEigenHom p ρ V0 H w ψ ∧
      ψ ⟨d, hdV⟩ ≠ 0 := by
  have hP : ProP p F := hG.2.2.1
  have hG1 := hG.2.2.2.2.2
  obtain ⟨V0, hV0o, hdV, hprim⟩ := u0_wt_prim p F hP hG.2.2.2.1 d hd1
  obtain ⟨lam, hlam, hl⟩ := hprim V0 hV0o hdV le_rfl
  obtain ⟨H, hHo, hHle, hK, hdec⟩ := hG1 _ hV0o
  obtain ⟨n, cc, ψ, k, hψ, heq⟩ := hdec _ (u0_h2_isHomC p hlam)
  have hne : ∃ i, ψ i ⟨d, hdV⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := congrFun heq ⟨d, hdV⟩
    simp only [hall, mul_zero, Finset.sum_const_zero] at h1
    exact u0_tr_iota_ne p _ hl h1
  obtain ⟨i, hi⟩ := hne
  exact ⟨V0.normalCore, V0, hdV, H, k i, ψ i, V0.normalCore_normal, cs_core V0 hV0o,
    fun x hx => V0.normalCore_le hx, hV0o, hHo, hHle, hK, hψ i, hi⟩

theorem cs_weight_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) {d : F} (hd : d ∈ GaloisEigenclassElements p ρ) (hd1 : d ≠ 1) :
    ∃ w : ℤ, ∀ c, d ∈ Cyc c → WtC p ρ c w := by
  have hP : ProP p F := hG.2.2.1
  obtain ⟨N, V0, hdV, H, w, ψ, hNn, hNo, hNV, hV0o, hHo, hHle, hK, hψ, hψd⟩ := cs_eig_atEveryPrime p hG hd1
  refine ⟨w, fun c hdc W hWn hWo y hy => ?_⟩
  obtain ⟨t, ht⟩ := hy
  have := hWn
  have := hNn
  have hW1o : IsOpen ((W ⊓ N : Subgroup F) : Set F) := by
    rw [Subgroup.coe_inf]; exact hWo.inter hNo
  obtain ⟨H2, hH2o, hyp174, hK2W, hK2V, hrel⟩ :=
    cs_rel_atEveryPrime p hG hd hd1 hdc hWn hWo ht hW1o inf_le_left
  have hVle : u0_tr_V (W ⊓ N) d ≤ V0 :=
    adjoin_le_of_mem_of_forall_mem hdV (fun x hx => hNV x (Subgroup.mem_inf.mp hx).2)
  have hdV1 : d ∈ u0_tr_V (W ⊓ N) d := (mem_preimage_iff_mk_mem d).2 (Subgroup.mem_zpowers _)
  have hWV : W ⊓ N ≤ u0_tr_V (W ⊓ N) d := fun x hx => (mem_preimage_iff_mk_mem x).2 (by
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    exact Subgroup.one_mem _)
  have hVo : IsOpen (u0_tr_V (W ⊓ N) d : Set F) := Subgroup.isOpen_mono hWV hW1o
  refine ⟨H ⊓ H2, ψ ⟨d, hdV⟩, ?_, fun x hx => hHle (Subgroup.mem_inf.mp hx).1,
    fun σ hσ => hK2W σ (Subgroup.mem_inf.mp hσ).2, hψd, fun σ hσ => ?_⟩
  · rw [Subgroup.coe_inf]; exact hHo.inter hH2o
  obtain ⟨u, hu1, hu2⟩ := hrel σ (Subgroup.mem_inf.mp hσ).2
  refine ⟨u, ?_, hu2⟩
  have hx : ρ σ d ∈ u0_tr_V (W ⊓ N) d := (hK2V σ (Subgroup.mem_inf.mp hσ).2 d).2 hdV1
  let φ : u0_tr_V (W ⊓ N) d → ℂ_[p] := fun v => ψ ⟨v, hVle v.2⟩
  have hφ : isContinuousHomToCp p (u0_tr_V (W ⊓ N) d) φ :=
    ⟨hψ.1.1.comp (Continuous.subtype_mk continuous_subtype_val _),
      fun a b => hψ.1.2 ⟨a, hVle a.2⟩ ⟨b, hVle b.2⟩⟩
  obtain ⟨g', a', b', hS'⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hG.2.2.2.1 _ hVo
  have e1 := u0_wt_ext p hVo hS' hdV1 hx hu1 hφ
  have hx0 : ρ σ d ∈ V0 := hVle hx
  have e2 := hψ.2 σ (Subgroup.mem_inf.mp hσ).1 ⟨d, hdV⟩ hx0
  rw [← e2]
  exact e1.symm

theorem cs_move_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (τ : H0) (c : F) (w : ℤ) (h : WtC p ρ c w) :
    WtC p ρ (ρ τ c) w := by
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  have hH0o : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  intro W hWn hWo y hy
  obtain ⟨t, ht⟩ := hy
  let W' : Subgroup F := W.comap ((ρ τ : MulAut F) : F →* F)
  have memW' : ∀ u : F, u ∈ W' ↔ ρ τ u ∈ W := fun u => Iff.rfl
  have hWn' : W'.Normal := hWn.comap _
  have hWo' : IsOpen (W' : Set F) := hWo.preimage (continuous_action_mulAut p hA τ)
  have hlift : IsLift W' c (ρ τ⁻¹ y) := by
    refine ⟨ρ τ⁻¹ t, ?_⟩
    have e : ρ τ⁻¹ t * c * (ρ τ⁻¹ t)⁻¹ = ρ τ⁻¹ (t * ρ τ c * t⁻¹) := by
      simp [map_mul, map_inv]
    ext z
    rw [e, Subgroup.mem_inf, u0_tr_cyc_iff p hA, u0_tr_cyc_iff p hA, ht, Subgroup.mem_inf]
    rfl
  obtain ⟨H, a, hHo, hHle, hK, ha, hrel⟩ := h W' hWn' hWo' _ hlift
  set τ' : padicInertiaSubgroup p := ((τ : H0) : padicInertiaSubgroup p) with hτ'
  let H' : Subgroup (padicInertiaSubgroup p) := H.comap (MulAut.conj τ'⁻¹).toMonoidHom ⊓ H0
  have memH' : ∀ x : padicInertiaSubgroup p, x ∈ H' ↔ τ'⁻¹ * x * τ'⁻¹⁻¹ ∈ H ∧ x ∈ H0 := fun x => Iff.rfl
  have hH'o : IsOpen (H' : Set (padicInertiaSubgroup p)) := by
    have hc : Continuous fun x : padicInertiaSubgroup p => τ'⁻¹ * x * τ'⁻¹⁻¹ := by fun_prop
    exact IsOpen.inter (hHo.preimage hc) hH0o
  have hW'iff : ∀ u, u ∈ W ↔ ρ τ⁻¹ u ∈ W' := fun u => by rw [memW', action_apply_inv_apply₂]
  have hconj : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' → ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) ∈ H := by
    intro σ hσ
    have h1 := ((memH' _).1 hσ).1
    rw [inv_inv] at h1
    simpa [hτ'] using h1
  have hrho : ∀ (σ : H0) (u : F), ρ τ⁻¹ (ρ σ u) = ρ (τ⁻¹ * σ * τ) (ρ τ⁻¹ u) := by
    intro σ u
    simp only [map_mul, MulAut.mul_apply, action_apply_inv_apply₂]
  refine ⟨H', τ' • a, hH'o, fun x hx => hx.2, ?_, (smul_ne_zero_iff_ne _).2 ha, ?_⟩
  · intro σ hσ u
    rw [hW'iff, hW'iff u, hrho]
    exact hK _ (hconj σ hσ) _
  · intro σ hσ
    obtain ⟨u, h1, h2⟩ := hrel _ (hconj σ hσ)
    refine ⟨u, ?_, ?_⟩
    · have hc : inertiaCyclotomicChar p ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) = inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) := by
        have := u0_tr_chi_conj p τ'⁻¹ (σ : padicInertiaSubgroup p)
        rw [inv_inv] at this
        simpa [hτ'] using this
      rw [hc] at h1
      have step : ∀ (c : ℤ_[p]) (a b : padicInertiaSubgroup p) (z : ℂ_[p]),
          a • ((rankOneBaseCp p).ι c * b • z) = (rankOneBaseCp p).ι c * ((a * b) • z) := by
        intro c a b z
        have h1 : a • ((rankOneBaseCp p).ι c * b • z) =
            a • (rankOneBaseCp p).ι c * a • b • z := smul_mul' a _ _
        have h2 : a • (rankOneBaseCp p).ι c = (rankOneBaseCp p).ι c :=
          AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) a c
        have h3 : a • b • z = (a * b) • z := smul_smul a b z
        rw [h1, h2, h3]
      have h3 := congrArg (fun z => τ' • z) h1
      have hl : τ' • ((rankOneBaseCp p).ι u * a) = (rankOneBaseCp p).ι u * (τ' • a) := by
        have hfix : τ' • (rankOneBaseCp p).ι u = (rankOneBaseCp p).ι u := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) τ' u
        rw [show τ' • ((rankOneBaseCp p).ι u * a) = τ' • (rankOneBaseCp p).ι u * τ' • a from smul_mul' τ' _ _,
          hfix]
      rw [hl, step] at h3
      rw [h3]
      have h5 : (σ : padicInertiaSubgroup p) • (τ' • a) = ((σ : padicInertiaSubgroup p) * τ') • a := smul_smul _ _ _
      rw [h5, show τ' * ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) = (σ : padicInertiaSubgroup p) * τ' by
        simp [hτ', mul_assoc]]
    · intro l hl
      let l' : F → ℤ_[p] := fun x => l (ρ τ x)
      have hl' : IsHom p W' l' := by
        refine ⟨hl.1.comp (continuous_action_mulAut p hA τ).continuousOn (fun x hx => (memW' x).1 hx),
          fun x hx x' hx' => ?_⟩
        show l (ρ τ (x * x')) = l (ρ τ x) + l (ρ τ x')
        rw [map_mul]
        exact hl.2 _ hx _ hx'
      have h4 := h2 l' hl'
      simp only [l'] at h4
      rw [← hrho, action_apply_inv_apply₂, action_apply_inv_apply₂] at h4
      exact h4

end

theorem elementHasWeightClosed_holds_atEveryPrime : ElementHasWeightClosedAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC
  refine ⟨fun d hd hd1 c hdc => ?_, fun τ c w h => cs_move_atEveryPrime p hC.1 τ c w h⟩
  obtain ⟨w, hw⟩ := cs_weight_atEveryPrime p hC.1 hd hd1
  exact ⟨w, hw c hdc⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
