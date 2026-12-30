import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.InertiaKernel.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.InertiaLifting

noncomputable section

namespace PadicSections
namespace G

open GeometricTowerFields FunctionFieldLFunctionRoots

theorem inertiaLiftsToClosure_holds : InertiaLiftsToClosure := by
  intro p hp ka K _ _ _ _ _ hfun L' _ hkL F hFd hFg W hW τ hτ
  have : Algebra.IsAlgebraic (L') (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) (L')
  have : IsAlgClosure (L') (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  have : Normal (L') (HE.Cl K) := IsAlgClosure.normal (L') (HE.Cl K)
  obtain ⟨s, hsW⟩ := InertiaElementLift.exists_over (F := F) (F' := HE.Cl K) W
  have hsTop : s ≠ ⊤ := by
    rintro rfl
    apply hW
    rw [← hsW]
    ext x
    simp
  have hmemW : ∀ y : F, (y : HE.Cl K) ∈ s ↔ y ∈ W := by
    intro y
    rw [← hsW]
    rfl
  let g0 : HE.Cl K ≃ₐ[L'] HE.Cl K := τ.liftNormal (HE.Cl K)
  have hg0 : ∀ y : F, g0 (y : HE.Cl K) = ((τ y : F) : HE.Cl K) :=
    fun y => AlgEquiv.liftNormal_commutes τ (HE.Cl K) y
  have hg0s : ∀ y : F, g0.symm (y : HE.Cl K) = ((τ.symm y : F) : HE.Cl K) := by
    intro y
    rw [AlgEquiv.symm_apply_eq, hg0, AlgEquiv.apply_symm_apply]
  let t : ValuationSubring (HE.Cl K) := s.comap (g0.symm : HE.Cl K →+* HE.Cl K)
  let F' : IntermediateField K (HE.Cl K) := F.restrictScalars K
  have ht : t.comap F'.val.toRingHom = s.comap F'.val.toRingHom := by
    ext y
    simp only [ValuationSubring.mem_comap]
    let yF : F := ⟨y, y.2⟩
    change g0.symm (yF : HE.Cl K) ∈ s ↔ (yF : HE.Cl K) ∈ s
    rw [hg0s, hmemW, hmemW]
    have := hτ.1 (τ.symm yF)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨h, hfixF, hact⟩ := valuationSubringsConjugate_holds K F' t s ht
  have hfixL : ∀ x : L', h.toRingEquiv (algebraMap (L') (HE.Cl K) x) =
      algebraMap (L') (HE.Cl K) x := by
    intro x
    exact hfixF _ (algebraMap (L') F x).2
  let hh : HE.Cl K ≃ₐ[L'] HE.Cl K := AlgEquiv.ofRingEquiv (f := h.toRingEquiv) hfixL
  have hhapp : ∀ a, hh a = h a := fun a => rfl
  let g : HE.Cl K ≃ₐ[L'] HE.Cl K := hh * g0
  have happ : ∀ a, g a = h (g0 a) := fun a => rfl
  have hpres : ∀ a, g a ∈ s ↔ a ∈ s := by
    intro a
    rw [happ]
    have e : s = t.comap (h.symm : HE.Cl K →+* HE.Cl K) := hact.symm
    conv_lhs => rw [e]
    simp only [t, ValuationSubring.mem_comap]
    change g0.symm (h.symm (h (g0 a))) ∈ s ↔ a ∈ s
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  refine ⟨g, s, hsW, ⟨hpres, fun a ha => ?_⟩, fun y => ?_⟩
  · obtain ⟨c, hc, hv⟩ := ResidueCongruentConstant.res_const hp hfun s hsTop a ha
    have hgc : g c = c := by
      have := g.commutes (algebraMap (kk p K) L' ⟨c, Subfield.subset_closure hc⟩)
      rw [show ((algebraMap L' (HE.Cl K)) (algebraMap (kk p K) L' ⟨c, Subfield.subset_closure hc⟩)) = c
        from hkL _] at this
      exact this
    have hgv : ∀ z, s.valuation z < 1 → s.valuation (g z) < 1 := by
      intro z hz
      rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇] at hz ⊢
      rcases hz with hz | hz
      · left; rw [hz, map_zero]
      · right
        rw [← map_inv₀, hpres]
        exact hz
    have e : g a - a = g (a - c) - (a - c) := by
      rw [map_sub, hgc]; ring
    change s.valuation (g a - a) < 1
    rw [e]
    exact Valuation.map_sub_lt _ (hgv _ hv) hv
  · change h (g0 (y : HE.Cl K)) = _
    rw [hg0]
    exact hfixF _ (τ y).2

end G
end PadicSections
