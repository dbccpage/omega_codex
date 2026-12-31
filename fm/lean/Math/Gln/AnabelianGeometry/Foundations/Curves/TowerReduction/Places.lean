import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.PlacesEquivariance

noncomputable section
namespace PadicSections
namespace G
namespace TowerPlacesReduction

open PadicSections.B PadicSections.V

theorem towerPlacesReduce_holds : TowerReductionParts.TowerPlacesReduce := by
  intro l n g E F A _ _ _ _ _ O S Fb _ _ R hH W hBc hBu Sb hSb hrs0 r hrs hrk hrF be hbe i Wp hWp
  obtain ⟨hl, hE, hl0, hC, -⟩ := hH
  let _ : Algebra E A := ((algebraMap F A).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAc : IsAlgClosed A := hC.2.2.2.2.1
  have halgA : Algebra.IsAlgebraic F A := hC.2.2.2.2.2
  have halgT : Algebra.IsAlgebraic Fb
      (twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb)) :=
    (isGalois_proLTower _ Fb _ l _).to_normal.toIsAlgebraic
  have hσB : ∀ (σ : towerGaloisGroup₂ E F A l (Set.range S)) (b : W), σ b ∈ W := by
    intro σ b
    have e := hBu (W.comap σ.toRingEquiv.toRingHom) (by
      rw [← hBc]; ext x
      show σ (algebraMap F _ x) ∈ W ↔ algebraMap F _ x ∈ W
      rw [AlgEquiv.commutes])
    have : (b : twT E F A l (Set.range S)) ∈ W.comap σ.toRingEquiv.toRingHom := by
      rw [e]; exact b.2
    exact this
  have hσ : ∀ (σ : towerGaloisGroup₂ E F A l (Set.range S)) (b : W), ∃ h : σ b ∈ W,
      r ⟨σ b, h⟩ = (be σ).toRingEquiv (r b) := fun σ b => ⟨hσB σ b, hbe σ b _⟩
  obtain ⟨V, hVg, hVR⟩ := TowerPlaceReductionExists₂.ex halgT hAc halgA hE hl hl0 R W hBc r hrs hrk hrF
    Wp.1 Wp.2.1 Wp.2.2
  let Wq : towerPlace (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb) :=
    ⟨V, hVg.1, hVg.2⟩
  have hSi : Wp.1.comap (algebraMap F _) = (S i).1 := by
    obtain ⟨V', hV', e⟩ := hWp
    rw [Set.mem_singleton_iff.1 hV'] at e
    exact e
  have hOv : twOverSet E F (Set.range S) _ Wp.1 := ⟨S i, ⟨i, rfl⟩, hSi⟩
  refine ⟨Wq, ⟨Sb i, Set.mem_singleton _, ?_⟩, ?_⟩
  · have hEc : IsAlgClosed E := hE.1
    let Q : HPlace (IsLocalRing.ResidueField O) Fb :=
      ⟨V.comap (algebraMap Fb _), fun c => hVg.2 c, valuationSubring_comap_ne_top_of_isAlgebraic halgT V hVg.1⟩
    have hQ := TowerPlaceReductionUnique₂.tower_reduction_place_lies_over halgT hAc halgA hE hl hl0 R W hBc r hrs hrk hrF Wp.1 Wp.2.1 Wp.2.2
      V hVg hVR (S i) hSi.symm Q rfl
    have hdeg : (S i).deg = 1 := (CBaseT_base E F R.Gr.fun_F).2.2.2.2.2.1 (S i)
    have := (R.h (S i) hdeg).2 Q (Sb i) hQ (hSb i)
    exact congrArg Subtype.val this
  · ext τ
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨σ, hσs, rfl⟩
      rw [mem_twStab_iff_towerPlaceSmul_eq] at hσs
      have h1 := TowerReductionEquivariant.mv hAc halgA W r σ (be σ).toRingEquiv (hσ σ) Wp V hVR
      rw [hσs] at h1
      rw [mem_twStab_iff_towerPlaceSmul_eq]
      let Wq' := TowerPlaceSmul (be σ) Wq
      apply Subtype.ext
      exact TowerPlaceReductionUnique₂.un halgT hAc halgA hE hl hl0 R W hBc r hrs hrk hrF Wp.1 Wp.2.1 Wp.2.2
        _ V ⟨Wq'.2.1, Wq'.2.2⟩ hVg h1 hVR
    · intro hτ
      refine ⟨be.symm τ, ?_, be.apply_symm_apply τ⟩
      have h1 := TowerReductionEquivariant.mv hAc halgA W r (be.symm τ) (be (be.symm τ)).toRingEquiv
        (hσ _) Wp V hVR
      have e : be (be.symm τ) = τ := be.apply_symm_apply τ
      rw [mem_twStab_iff_towerPlaceSmul_eq] at hτ
      have hV' : V.comap (be (be.symm τ)).toRingEquiv.symm.toRingHom = V := by
        rw [e]; exact congrArg Subtype.val hτ
      rw [hV'] at h1
      rw [mem_twStab_iff_towerPlaceSmul_eq]
      let Wm := TowerPlaceSmul (be.symm τ) Wp
      exact Subtype.ext (TowerPlaceReductionUnique₂.inj halgT hAc halgA hE hl hl0 R W hBc r hrs hrk hrF Wm.1 Wp.1
        Wm.2.1 Wp.2.1 Wm.2.2 Wp.2.2 ((twOverSet_towerPlaceSmul_iff _ _).2 hOv) hOv V hVg h1 hVR)

end TowerPlacesReduction
end G
end PadicSections
