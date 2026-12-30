import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.EigenvectorSubgroups

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FreeProPHodgeTateWeights

variable {p : ℕ} [Fact p.Prime]

theorem exists_open_subgroup_eigenvector_norm_sub_le₂ {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
    (hAct : AbsoluteGrothendieck.PuncturedLineInertia.Act1 p ρ1 ρ) (V : Subgroup F) (hVo : IsOpen (V : Set F)) [CompactSpace V]
    (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (k : ℤ) (ψ : V → ℂ_[p])
    (hψ : isCyclotomicEigenHom p ρ V H k ψ) (η : ℝ) (hη : 0 < η) :
    ∃ φ : C(V, ℂ_[p]), φ ∈ continuousHomSubmodule₄ V ∧ (∃ H' : Subgroup (padicAbsGaloisGroup p), IsOpen (H' : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H' → ∀ u : V, ∃ hu : ρ1 σ (u : F) ∈ V,
        φ ⟨ρ1 σ (u : F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • φ u) ∧
      ‖φ - ⟨ψ, hψ.1.1⟩‖ ≤ η := by
  obtain ⟨galoisSubgroup_isOpen, hcont, hmem, hres⟩ := hAct
  haveI : CompactSpace G1 := compact_of_open G1 galoisSubgroup_isOpen
  obtain ⟨O, hOo, hOH⟩ := exists_isOpen_subgroup_inter_inertia_le H hHo
  let K2 : Subgroup G1 := subgroupStabilizerOfAction₂ ρ1 V ⊓ O.comap G1.subtype
  have hK2 : isContinuousStabilizingAction ρ1 V K2 := ⟨hcont, fun σ hσ => hσ.1⟩
  have hK2o : IsOpen (K2 : Set G1) :=
    (isOpen_subgroupStabilizerOfAction ρ1 hcont V hVo).inter (hOo.preimage continuous_subtype_val)
  haveI : CompactSpace K2 := compact_of_open K2 hK2o
  let A2 := twistedSemilinearIsometricAction hK2 k
  let ψc : C(V, ℂ_[p]) := ⟨ψ, hψ.1.1⟩
  let B := almostFixingSubgroup A2 ψc η hη.le
  have hBo : IsOpen (B : Set K2) := isOpen_almostFixingSubgroup A2 ψc η hη
  haveI : CompactSpace B := compact_of_open B hBo
  let jB : B →* padicAbsGaloisGroup p := G1.subtype.comp (K2.subtype.comp B.subtype)
  have hjB : Continuous jB :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  let AB := semilinearIsometricActionComap A2 B.subtype continuous_subtype_val
  have hT : hasTraceOneAveragingElements AB ((padicInertiaSubgroup p).comap jB) := hasTraceOneAveragingElements_comap_inertia jB hjB AB fun σ c => rfl
  have hI : ((padicInertiaSubgroup p).comap jB).Normal := padicInertiaSubgroup_normal.comap jB
  have hψI : ∀ i ∈ (padicInertiaSubgroup p).comap jB, AB.a i ψc = ψc := by
    intro i hi
    let σ : G1 := ((i : K2) : G1)
    have hσH : (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p := hi
    let τ0 : padicInertiaSubgroup p := ⟨σ, hσH⟩
    have hτ0 : τ0 ∈ H0 := (hmem τ0).mpr σ.2
    let τ : H0 := ⟨τ0, hτ0⟩
    have hτH : (τ : padicInertiaSubgroup p) ∈ H := hOH _ (i : K2).2.2 hσH
    have hρ : ρ1 σ = ρ τ := hres τ σ rfl
    ext u
    show chi p (σ : padicAbsGaloisGroup p) ^ k * ((σ : padicAbsGaloisGroup p) • ψ (inverseActionOnSubgroup hK2 (i : K2) u)) = ψ u
    let u' : V := inverseActionOnSubgroup hK2 (i : K2) u
    have h1 : ρ τ (u' : F) ∈ V := by
      rw [← hρ]
      have : ρ1 σ (u' : F) = u := by
        show ρ1 σ (ρ1 σ⁻¹ (u : F)) = u
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      rw [this]; exact u.2
    have e := hψ.2 τ hτH u' h1
    have e2 : (⟨ρ τ (u' : F), h1⟩ : V) = u := by
      apply Subtype.ext
      show ρ τ (ρ1 σ⁻¹ (u : F)) = u
      rw [← hρ, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [e2] at e
    rw [e]
    change _ = GaussFieldAbelConverse.zc p ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) * _
    rw [zc_padicCyclotomicChar_zpow]
    rfl
  obtain ⟨φ, hφP, hφfix, hφd⟩ := exists_fixed_norm_sub_le_of_almost_fixed AB (padicInertiaSubgroup p |>.comap jB) hI hT (continuousHomSubmodule₄ V) (isClosed_continuousHomSubmodule V)
    (fun σ x hx => cyclotomicTwistedAction_mem_continuousHomSubmodule hK2 k _ x hx) ψc hψ.1.2 hψI η hη (fun σ => σ.2)
  refine ⟨φ, hφP, ⟨(B.map K2.subtype).map G1.subtype, ?_, ?_⟩, hφd⟩
  · rw [Subgroup.coe_map, Subgroup.coe_map]
    exact galoisSubgroup_isOpen.isOpenMap_subtype_val _ (hK2o.isOpenMap_subtype_val _ hBo)
  · intro σ hσ u
    obtain ⟨x, hx, hxσ⟩ := Subgroup.mem_map.mp hσ
    obtain ⟨y, hyB, rfl⟩ := Subgroup.mem_map.mp hx
    have hσy : σ = (y : G1) := (Subtype.ext hxσ).symm
    subst hσy
    have hu : ρ1 (y : G1) (u : F) ∈ V := (hK2.keep _ y.2 u).mpr u.2
    refine ⟨hu, ?_⟩
    have h := DFunLike.congr_fun (hφfix ⟨y, hyB⟩) ⟨ρ1 (y : G1) (u : F), hu⟩
    rw [← h]
    show chi p ((y : G1) : padicAbsGaloisGroup p) ^ k * (((y : G1) : padicAbsGaloisGroup p) • φ (inverseActionOnSubgroup hK2 y _)) = _
    congr 3
    apply Subtype.ext
    show ρ1 (y : G1)⁻¹ (ρ1 (y : G1) (u : F)) = u
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
