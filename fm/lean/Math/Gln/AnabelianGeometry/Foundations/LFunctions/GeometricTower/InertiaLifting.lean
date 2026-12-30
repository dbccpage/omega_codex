import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.KernelStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.ResidueConstants
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

namespace PadicSections
namespace G
namespace InertiaElementLift

open GeometricTowerFields

theorem exists_over {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (W : ValuationSubring F) : ∃ V : ValuationSubring F', V.comap (algebraMap F F') = W := by
  obtain ⟨V, hV⟩ := (LocalSubring.map (algebraMap F F') W.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have himg : ∀ x ∈ W, algebraMap F F' x ∈ V := fun x hx =>
    hle ⟨x, hx, rfl⟩
  have hcomap : V.comap (algebraMap F F') = W := by
    ext x
    rw [ValuationSubring.mem_comap]
    refine ⟨fun hx => ?_, himg x⟩
    by_contra hxQ
    have hx0 : x ≠ 0 := fun h => hxQ (h ▸ W.zero_mem)
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxQ
    let y : (LocalSubring.map (algebraMap F F') W.toLocalSubring).toSubring :=
      ⟨algebraMap F F' x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F F' x, hx⟩, Subtype.ext ?_⟩
      change algebraMap F F' x⁻¹ * algebraMap F F' x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hu' : IsUnit y := hloc.map_nonunit y hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu'
    obtain ⟨w, hw, hwz⟩ := z.2
    have : algebraMap F F' x⁻¹ * algebraMap F F' w = 1 := by
      have := congrArg Subtype.val hz
      simp only [Subring.coe_mul, Subring.coe_one] at this
      rw [hwz]; exact this
    rw [← map_mul, ← map_one (algebraMap F F')] at this
    have h2 := (algebraMap F F').injective this
    have : w = x := by
      field_simp at h2; exact h2
    exact hxQ (this ▸ hw)
  exact ⟨V, hcomap⟩

theorem inertia_lifting_holds : PadicSections.G.InertiaKernelSplit.LiftInP := by
  intro p hp ka K _ _ _ _ _ hfun F hFd hFg W hW τ hτ
  have : Algebra.IsAlgebraic (LL p K) (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) (LL p K)
  have : IsAlgClosure (LL p K) (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  have : Normal (LL p K) (HE.Cl K) := IsAlgClosure.normal (LL p K) (HE.Cl K)
  obtain ⟨s, hsW⟩ := exists_over (F := F) (F' := HE.Cl K) W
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
  let g0 : HE.Cl K ≃ₐ[LL p K] HE.Cl K := τ.liftNormal (HE.Cl K)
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
  have hfixL : ∀ x : LL p K, h.toRingEquiv (algebraMap (LL p K) (HE.Cl K) x) =
      algebraMap (LL p K) (HE.Cl K) x := by
    intro x
    exact hfixF _ (algebraMap (LL p K) F x).2
  let hh : HE.Cl K ≃ₐ[LL p K] HE.Cl K := AlgEquiv.ofRingEquiv (f := h.toRingEquiv) hfixL
  have hhapp : ∀ a, hh a = h a := fun a => rfl
  let g : HE.Cl K ≃ₐ[LL p K] HE.Cl K := hh * g0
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
    have hcL : c ∈ LL p K :=
      IntermediateField.subset_adjoin K _ (Subfield.subset_closure hc)
    have hgc : g c = c := by
      have := g.commutes (⟨c, hcL⟩ : LL p K)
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

end InertiaElementLift
end G
end PadicSections
