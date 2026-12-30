import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem filtration_AL_holds : HypothesisPassesToNextLevel := by
  intro p _ B E W _ _ _ _ _ _ _ χ π J hπ hA
  refine ⟨hA.1.comp π.continuous_toFun, fun w => ?_, fun U ψ hψ h => ?_⟩
  · obtain ⟨x, hx, h⟩ := hA.2.1 w
    obtain ⟨e, rfl⟩ := hπ x
    exact ⟨e, hx, h⟩
  have hfin : Finite (E ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  let V := U.toSubgroup.map π.toMonoidHom
  have : V.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (U.toSubgroup.index_map_dvd hπ)⟩
  have hV : IsOpen (V : Set B) := V.isOpen_of_isClosed_of_finiteIndex (U.isClosed.isCompact.image π.continuous_toFun).isClosed
  let f : U →* V := π.toMonoidHom.subgroupMap U.toSubgroup
  have fs : Function.Surjective f := π.toMonoidHom.subgroupMap_surjective _
  have fc : Continuous f := Continuous.subtype_mk (π.continuous_toFun.comp continuous_subtype_val) _
  have hk : f.ker ≤ ψ.ker := fun e he => h (Classical.arbitrary W) e (by
    have : π e.1 = 1 := congrArg Subtype.val he
    change π e.1 ∈ J _
    rw [this]; exact one_mem _)
  let ψ' := f.liftOfSurjective fs ⟨ψ, hk⟩
  have e : ∀ x, ψ' (f x) = ψ x := fun x => f.liftOfRightInverse_comp_apply _ _ _ x
  have hc : Continuous ψ' := (fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (by
    convert hψ using 1; funext x; exact e x)
  have := hA.2.2 ⟨V, hV⟩ ψ' hc fun w x hx => by
    obtain ⟨y, rfl⟩ := fs x
    exact (e y).trans (h w y hx)
  ext x
  rw [← e, this]; rfl
end ProPGrothendieck.CuspidalExtension
