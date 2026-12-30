import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.GenusAndWeights

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem hom_eq_zero_of_vanish_on_open_subgroup {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    {V U : Subgroup F} (hU : IsOpen (U : Set F)) (ψ : V → ℂ_[p])
    (hψ : ∀ u v : V, ψ (u * v) = ψ u + ψ v) (h0 : ∀ v : V, (v : F) ∈ U → ψ v = 0) : ψ = 0 := by
  have hfin : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have hFI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hK : IsOpen ((U.normalCore : Subgroup F) : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed U (U.isClosed_of_isOpen hU))
  have hKfin : Finite (F ⧸ U.normalCore) := Subgroup.quotient_finite_of_isOpen _ hK
  have hn : U.normalCore.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  funext v
  have h1 : ψ (v ^ U.normalCore.index) = 0 := by
    apply h0
    rw [Subgroup.coe_pow]
    exact U.normalCore_le (Subgroup.pow_index_mem _ _)
  rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_hom_pow hψ] at h1
  have hc : ((U.normalCore.index : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast hn
  exact (mul_eq_zero.1 h1).resolve_left hc

theorem surfaceQuotientGenus_holds : DemushkinSurfaceQuotientGenus p := by
  intro hSub hSym hTow H0 F _ _ _ _ _ _ ρ g a b s hH hNN hDem
  classical
  refine ⟨fun V hV => (genus_and_weights_of_open_subgroup hSym hTow hH hNN V hV (hDem V hV)).1, ?_⟩
  intro W V hW hV hWV l hl
  have hG := hH.1
  have hU : IsOpen (((W ⊓ V : Subgroup F)) : Set F) := by rw [Subgroup.coe_inf]; exact hW.inter hV
  have hTW := hTow H0 F ρ g a b s hH W hW
  have hWU : TowerIntersection p ρ W ≤ W ⊓ V := le_inf (NV_le_self p ρ W) hWV
  have hNU : TowerIntersection p ρ (W ⊓ V) = TowerIntersection p ρ W := ((hTW.2.2.2 _ hU hWU).2.2.1) inf_le_left
  obtain ⟨HW, hHWo, -, hHWK⟩ := hTW.2.2.1
  have hTV := hTow H0 F ρ g a b s hH V hV
  have hw1 : ∀ φ ∈ HomsOfWeight₂ p ρ V 1, ∀ y : V, (y : F) ∈ TowerIntersection p ρ V → φ y = 0 :=
    (hTV.2.2.2 V hV (NV_le_self p ρ V)).2.2.2
  have strV := genus_and_weights_of_open_subgroup hSym hTow hH hNN V hV (hDem V hV)
  have strU := genus_and_weights_of_open_subgroup hSym hTow hH hNN (W ⊓ V) hU (hDem _ hU)
  obtain ⟨HU, hHUo, -, hHUK, -⟩ := hG.2.2.2.2.2 (W ⊓ V) hU
  have hclaim : ∀ ψ ∈ weightHomsKilling ρ V (TowerIntersection p ρ W), ∀ v : V, (v : F) ∈ TowerIntersection p ρ V → ψ v = 0 := by
    rintro ψ ⟨hkill, H, k, hHo, hHH0, hK, hE⟩ v hv
    by_cases hk1 : k = 1
    · subst hk1; exact hw1 ψ ⟨H, hHo, hHH0, hE⟩ v hv
    by_cases hk0 : k = 0
    · subst hk0; exact strV.2.2 H ψ hHo hHH0 hK hE v hv
    have hψ0 : ψ = 0 := by
      refine hom_eq_zero_of_vanish_on_open_subgroup p hU ψ hE.1.2 fun u hu => ?_
      let ψU : (W ⊓ V : Subgroup F) → ℂ_[p] := fun x => ψ ⟨x, (inf_le_right : W ⊓ V ≤ V) x.2⟩
      have hHo' : IsOpen ((H ⊓ HU : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]; exact hHo.inter hHUo
      have hEU : isCyclotomicEigenHom p ρ (W ⊓ V) (H ⊓ HU) k ψU := by
        refine ⟨⟨hE.1.1.comp (Continuous.subtype_mk continuous_subtype_val _), fun x y => hE.1.2 ⟨x, (inf_le_right : W ⊓ V ≤ V) x.2⟩ ⟨y, (inf_le_right : W ⊓ V ≤ V) y.2⟩⟩, ?_⟩
        intro σ hσ x hx
        exact hE.2 σ hσ.1 ⟨x, (inf_le_right : W ⊓ V ≤ V) x.2⟩ ((inf_le_right : W ⊓ V ≤ V) hx)
      have hz := strU.2.1 (H ⊓ HU) k ψU hHo' (fun σ hσ => hHH0 hσ.1) (fun σ hσ => hHUK σ hσ.2) hEU
        (fun x hx => hkill _ (by rw [← hNU]; exact hx)) hk0 hk1
      exact congrFun hz ⟨u, hu⟩
    rw [hψ0]; rfl
  refine ⟨hl.1, fun y hy => ?_⟩
  have hyV : y ∈ V := NV_le_self p ρ V hy
  have hφ := mem_span_weightHomsKilling ρ hG.1 hG.2.2.2.2.2 hV hHWo hHWK (fun u : V => (rankOneBaseCp p).ι (l u))
    (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_isHomC p hl.1) (fun u hu => by simp only [hl.2 u hu, map_zero])
  have hle : Submodule.span ℂ_[p] (weightHomsKilling ρ V (TowerIntersection p ρ W)) ≤
      LinearMap.ker (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : V => ℂ_[p]) (⟨y, hyV⟩ : V)) :=
    Submodule.span_le.2 fun ψ hψ => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
      exact hclaim ψ hψ ⟨y, hyV⟩ hy
  have h1 := hle hφ
  rw [LinearMap.mem_ker, LinearMap.proj_apply] at h1
  exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_iota_inj p h1

end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights
