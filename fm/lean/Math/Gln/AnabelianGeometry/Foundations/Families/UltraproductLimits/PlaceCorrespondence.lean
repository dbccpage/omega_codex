import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace CarriedPlaceExistsUnique

open B FamilyLimitIsomorphism

variable {K Sf Sf' As As' : Type} [Field K] [Field Sf] [Field Sf'] [Field As] [Field As']
  [Algebra Sf As] [Algebra Sf' As'] [Algebra K Sf] [Algebra K Sf']

theorem carriesPlace_unique_left (th : As ≃+* As')
    (preservesFunctionField : ∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ th x ∈ Set.range (algebraMap Sf' As'))
    {V W : HPlace K Sf} {V' : HPlace K Sf'} (hV : CarriesPlace₄ th V V') (hW : CarriesPlace₄ th W V') : V = W := by
  apply Subtype.ext
  ext y
  obtain ⟨y', hy'⟩ := (preservesFunctionField (algebraMap Sf As y)).1 ⟨y, rfl⟩
  rw [hV y y' hy'.symm, hW y y' hy'.symm]

theorem exists_carriesPlace (thK : K ≃+* K) (th : As ≃+* As')
    (ovK : ∀ c : K, th (algebraMap Sf As (algebraMap K Sf c)) =
      algebraMap Sf' As' (algebraMap K Sf' (thK c)))
    (preservesFunctionField : ∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ th x ∈ Set.range (algebraMap Sf' As'))
    (V : HPlace K Sf) : ∃ V' : HPlace K Sf', CarriesPlace₄ th V V' := by
  have hg : ∀ y : Sf', (th.symm.toRingHom.comp (algebraMap Sf' As')) y ∈ (algebraMap Sf As).range := by
    intro y
    have : th (th.symm (algebraMap Sf' As' y)) ∈ Set.range (algebraMap Sf' As') := by simp
    obtain ⟨x, hx⟩ := (preservesFunctionField _).2 this
    exact RingHom.mem_range.mpr ⟨x, hx⟩
  let e : Sf ≃+* (algebraMap Sf As).range := RingEquiv.ofBijective (algebraMap Sf As).rangeRestrict
    ⟨fun a b h => (algebraMap Sf As).injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  let τ : Sf' →+* Sf := e.symm.toRingHom.comp ((th.symm.toRingHom.comp (algebraMap Sf' As')).codRestrict _ hg)
  have hτ : ∀ y, algebraMap Sf As (τ y) = th.symm (algebraMap Sf' As' y) := by
    intro y
    have h1 := e.apply_symm_apply ((th.symm.toRingHom.comp (algebraMap Sf' As')).codRestrict _ hg y)
    have h2 : ((e (e.symm ((th.symm.toRingHom.comp (algebraMap Sf' As')).codRestrict _ hg y)) : As)) =
      algebraMap Sf As (e.symm ((th.symm.toRingHom.comp (algebraMap Sf' As')).codRestrict _ hg y)) := rfl
    exact h2.symm.trans (congrArg Subtype.val h1)
  have hK : ∀ c, τ (algebraMap K Sf' c) = algebraMap K Sf (thK.symm c) := by
    intro c
    apply (algebraMap Sf As).injective
    rw [hτ, RingEquiv.symm_apply_eq, ovK, RingEquiv.apply_symm_apply]
  have hsurj : ∀ x : Sf, ∃ y, τ y = x := by
    intro x
    obtain ⟨y, hy⟩ := (preservesFunctionField (algebraMap Sf As x)).1 ⟨x, rfl⟩
    refine ⟨y, (algebraMap Sf As).injective ?_⟩
    rw [hτ, hy, RingEquiv.symm_apply_apply]
  refine ⟨⟨V.1.comap τ, fun c => ?_, fun h => ?_⟩, fun x x' hx => ?_⟩
  · rw [ValuationSubring.mem_comap, hK]
    exact V.2.1 _
  · apply V.2.2
    ext x
    refine ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
    obtain ⟨y, rfl⟩ := hsurj x
    have : y ∈ V.1.comap τ := by rw [h]; exact ValuationSubring.mem_top y
    exact this
  · have : τ x' = x := by
      apply (algebraMap Sf As).injective
      rw [hτ, ← hx, RingEquiv.symm_apply_apply]
    change x ∈ V.1 ↔ x' ∈ V.1.comap τ
    rw [ValuationSubring.mem_comap, this]

end CarriedPlaceExistsUnique
end G
end PadicSections
