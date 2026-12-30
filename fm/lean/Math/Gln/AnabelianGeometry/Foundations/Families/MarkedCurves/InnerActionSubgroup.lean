import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.FrattiniSeries

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open HR

theorem exists_subgroup_acting_inner_mod {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (l m : ℕ) (F : Subgroup E) (hF : F.Normal) :
    ∃ W : Subgroup E, ∀ e : E, e ∈ W ↔
      ∃ f ∈ F, ∀ x ∈ F, (e * x * e⁻¹)⁻¹ * (f * x * f⁻¹) ∈ frattiniSeries l F m := by
  have hN : ∀ e, ∀ x ∈ frattiniSeries l F m, e * x * e⁻¹ ∈ frattiniSeries l F m := conj_mem_frattiniSeries l F hF m
  refine ⟨{ carrier := {e | ∃ f ∈ F, ∀ x ∈ F, (e * x * e⁻¹)⁻¹ * (f * x * f⁻¹) ∈ frattiniSeries l F m}
            one_mem' := ⟨1, F.one_mem, fun x _ => by simp⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, fun e => Iff.rfl⟩
  · rintro a b ⟨f, hf, ha⟩ ⟨f', hf', hb⟩
    refine ⟨f * f', F.mul_mem hf hf', fun x hx => ?_⟩
    have hy' : f' * x * f'⁻¹ ∈ F := hF.conj_mem x hx f'
    have h1 := hN a _ (hb x hx)
    have h2 := ha _ hy'
    have := (frattiniSeries l F m).mul_mem h1 h2
    have eq : a * ((b * x * b⁻¹)⁻¹ * (f' * x * f'⁻¹)) * a⁻¹ *
        ((a * (f' * x * f'⁻¹) * a⁻¹)⁻¹ * (f * (f' * x * f'⁻¹) * f⁻¹)) =
        (a * b * x * (a * b)⁻¹)⁻¹ * (f * f' * x * (f * f')⁻¹) := by group
    rwa [eq] at this
  · rintro a ⟨f, hf, ha⟩
    refine ⟨f⁻¹, F.inv_mem hf, fun x hx => ?_⟩
    have hw : f⁻¹ * x * f⁻¹⁻¹ ∈ F := hF.conj_mem x hx f⁻¹
    have h1 := (frattiniSeries l F m).inv_mem (hN a⁻¹ _ (ha _ hw))
    have eq : (a⁻¹ * ((a * (f⁻¹ * x * f⁻¹⁻¹) * a⁻¹)⁻¹ * (f * (f⁻¹ * x * f⁻¹⁻¹) * f⁻¹)) * a⁻¹⁻¹)⁻¹ =
        (a⁻¹ * x * a⁻¹⁻¹)⁻¹ * (f⁻¹ * x * f⁻¹⁻¹) := by group
    rwa [eq] at h1

theorem exists_subgroup_fixing_rootsOfUnity (l b : ℕ) (K : Type) [Field K] :
    ∃ H : Subgroup (HE.GK K), ∀ g : HE.GK K,
      g ∈ H ↔ ∀ z : HE.Cl K, z ^ (l ^ b) = 1 → g z = z := by
  refine ⟨{ carrier := {g | ∀ z : HE.Cl K, z ^ (l ^ b) = 1 → g z = z}
            one_mem' := fun z _ => rfl
            mul_mem' := ?_
            inv_mem' := ?_ }, fun g => Iff.rfl⟩
  · intro g h hg hh z hz
    show g (h z) = z
    rw [hh z hz, hg z hz]
  · intro g hg z hz
    show g.symm z = z
    conv_lhs => rw [← hg z hz]
    exact g.symm_apply_apply z

theorem inner_mod_frattini_isSubgroup : InnerModFrattiniIsSubgroup := by
  intro l K _ E _ _ _ π m b
  obtain ⟨W, hW⟩ := exists_subgroup_acting_inner_mod l m π.ker π.normal_ker
  obtain ⟨H0, hH0⟩ := exists_subgroup_fixing_rootsOfUnity l b K
  refine ⟨H0 ⊓ W.map π, fun g => ?_⟩
  rw [Subgroup.mem_inf, hH0, Subgroup.mem_map]
  constructor
  · rintro ⟨h1, e, he, rfl⟩
    exact ⟨h1, e, rfl, (hW e).1 he⟩
  · rintro ⟨h1, e, rfl, h2⟩
    exact ⟨h1, e, (hW e).2 h2, rfl⟩

end FamCut
end G
end PadicSections
