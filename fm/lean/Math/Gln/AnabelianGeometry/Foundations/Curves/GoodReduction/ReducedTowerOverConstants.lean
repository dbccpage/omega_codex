import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ResidueFieldIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ReducedTowerOverConstants

open B TowerReductionStatements GoodReductionOverClosure ResidueTowerPlaces

theorem resTr_holds : ReducedTowerOverConstants₂ := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC u hu W hov hSt hT
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨Lb, Ab, _, _, _, _, Sb, hCb, r, hsurj, hker, hres, hL1, hL2, be, hrel, hlab⟩ := hT
  let ψ := resE p hK u hu
  let iK : Algebra (HR.kF (K := K) p) Lb := algebraViaConstantIso ψ
  let S' : Fin n → HPlace (HR.kF (K := K) p) Lb := plK ψ Sb
  have hCurveProperty : HR.IsHyperbolicCurveData (HR.kF (K := K) p) Lb Ab g S' := curveK ψ g Sb hCb
  have hTT : twT (IsLocalRing.ResidueField u) Lb Ab l (Set.range Sb) =
      twT (HR.kF (K := K) p) Lb Ab l (Set.range S') := reducedTower_residueField_iso ψ l Sb
  let φT := IntermediateField.equivOfEq hTT
  have hk : ∀ c : HR.kF (K := K) p, ∃ c0 : IsLocalRing.ResidueField u,
      algebraMap (HR.kF (K := K) p) Lb c = algebraMap (IsLocalRing.ResidueField u) Lb c0 :=
    fun c => ⟨ψ c, algebraViaConstantIso_apply ψ c⟩
  refine ⟨Lb, Ab, inferInstance, inferInstance, iK, inferInstance, S', (φT : _ →+* _).comp r,
    be.trans (galoisGroupCongr φT), hCurveProperty, ?_, ?_, ?_, ?_, ?_, hSt, ?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := hsurj (φT.symm b)
    exact ⟨a, by show φT (r a) = b; rw [ha, AlgEquiv.apply_symm_apply]⟩
  · intro a
    show φT (r a) = 0 ↔ _
    rw [map_eq_zero_iff φT φT.injective]
    exact hker a
  · intro c h
    show φT (r ⟨_, h⟩) = _
    rw [hres (c : HE.Cl K) (constant_mem_valuationSubring₄ p u c) h, φT.commutes, algebraViaConstantIso_apply]
    rfl
  · intro x h
    obtain ⟨y, hy⟩ := hL1 x h
    exact ⟨y, by show φT (r _) = _; rw [hy, φT.commutes]⟩
  · intro y
    obtain ⟨x, h, hy⟩ := hL2 y
    exact ⟨x, h, by show φT (r _) = _; rw [hy, φT.commutes]⟩
  · intro σ a h
    show φT (r ⟨σ a, h⟩) = galoisGroupCongr φT (be σ) (φT (r a))
    rw [galoisGroupCongr_apply, AlgEquiv.symm_apply_apply, hrel σ a h]
  · intro i Wp hWp
    obtain ⟨Wq, hWq, hst⟩ := hlab i Wp hWp
    refine ⟨plT φT hk Wq, ?_, ?_⟩
    · obtain ⟨V, hV, hVe⟩ := hWq
      rw [Set.mem_singleton_iff] at hV
      subst hV
      refine ⟨S' i, rfl, ?_⟩
      rw [towerPlaceCongr_comap, hVe]
      rfl
    · rw [show (be.trans (galoisGroupCongr φT)).toMulEquiv.toMonoidHom =
          (galoisGroupCongr φT).toMulEquiv.toMonoidHom.comp be.toMulEquiv.toMonoidHom from rfl, ← Subgroup.map_map, hst]
      exact stabilizer_map_galoisGroupCongr φT hk Wq

end ReducedTowerOverConstants
end G
end PadicSections
