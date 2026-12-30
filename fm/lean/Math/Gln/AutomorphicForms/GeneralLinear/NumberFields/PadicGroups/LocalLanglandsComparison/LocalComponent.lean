import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.IrreducibleRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LocalModel

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.LocalLanglandsComparisonSteps

namespace Component
open Finsupp

theorem iso {H : Type} [Group H] {ρ ρ' : AutomorphicComparison.Rp H} (h : ρ.π.IsIrreducible) (h' : ρ'.π.IsIrreducible) {y : ρ.Y} {y' : ρ'.Y} (top : Submodule.span ℂ (Set.range fun g => ρ.π g y) = ⊤) (ne : y' ≠ 0)
    (le : LinearMap.ker (linearCombination ℂ fun g => ρ.π g y) ≤ LinearMap.ker (linearCombination ℂ fun g => ρ'.π g y')) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective _ ((range_linearCombination ℂ).trans top)
  obtain ⟨T, hT⟩ : ∃ T : ρ.Y →ₗ[ℂ] ρ'.Y, ∀ g, T (ρ.π g y) = ρ'.π g y' := ⟨linearCombination ℂ (fun g => ρ'.π g y') ∘ₗ S, fun g => by
    have := @le (S (ρ.π g y) - single g 1) (by simpa [sub_eq_zero] using LinearMap.congr_fun hS (ρ.π g y))
    simpa [sub_eq_zero] using this⟩
  let J : ρ.π.IntertwiningMap ρ'.π := ⟨T, fun g => LinearMap.ext_on_range top fun a => by
    simp only [LinearMap.comp_apply, hT, ← Module.End.mul_apply, ← map_mul]⟩
  have bij := (Representation.IsIrreducible.bijective_or_eq_zero J).resolve_right fun z => ne (by
    have : T (ρ.π 1 y) = 0 := DFunLike.congr_fun z _
    simpa only [hT, map_one ρ'.π, Module.End.one_apply] using this)
  let e := LinearEquiv.ofBijective T bij
  exact ⟨e.symm, fun g a => e.symm_apply_eq.2 ((congrArg _ (e.apply_symm_apply a).symm).trans (LinearMap.congr_fun (J.2 g) _).symm)⟩

end Component

theorem s_component : St_component := fun down hk su ld K _ _ f v ρ j c => by
  have : RankinSelbergDefinitions.AdeleTopologyProperties K := Proofs₂.AdeleRingTopology.main K
  obtain ⟨y, hy⟩ := GodementJacquetLocalFactors.Model.exists_ne c.irr
  obtain ⟨cusp, same, -⟩ := c.cl y hy
  obtain ⟨π, unit, link⟩ := down K ⟨f.n, f.pos, j y, cusp⟩
  obtain ⟨y', hy', ann⟩ := link.1 v (by
    convert (show IsOpen {k | ρ.π k y = y} from (GodementJacquetLocalFactors.Model.adm c).1 y) using 1
    exact Set.ext fun k => ⟨fun (e : ∀ g, j y (g * finitePlaceEmbedding v k) = j y g) => GodementJacquetLocalFactors.Model.inj c (funext fun g => (c.comm k y g).trans (e g)), fun (e : ρ.π k y = y) g => (c.comm k y g).symm.trans (by rw [e])⟩)
  have good := (su K _ π v).1
  refine ⟨π, unit, good, Component.iso c.irr (Good.irred_iff.1 good.2) (GodementJacquetLocalFactors.Model.span_top c.irr hy) hy' fun μ hμ => ?_,
    same.mono fun u ⟨a, ha, ha'⟩ => ((ld hk su K _ _ π u link).1 a ha').2 ▸ ha⟩
  rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort] at hμ ⊢
  refine ann _ _ _ fun g => ?_
  simpa [c.comm] using congrFun (congrArg j hμ) g

end GeneralLinearForms.LocalLanglandsComparisonSteps
