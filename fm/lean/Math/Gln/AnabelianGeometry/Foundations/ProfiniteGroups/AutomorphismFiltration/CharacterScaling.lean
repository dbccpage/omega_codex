import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace CharacterScalingUnderAut

open NrLE

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_map_generator_eq_conj {ι : Type} {x : ι → G} (a : G ≃ₜ* G) {m : ι} {f : G}
    (h : (ZpowersClosure x m).map a.toMulEquiv.toMonoidHom = MulAut.conj f • ZpowersClosure x m) :
    ∃ z ∈ ZpowersClosure x m, a (x m) = f * z * f⁻¹ := by
  have hm : a (x m) ∈ (ZpowersClosure x m).map a.toMulEquiv.toMonoidHom :=
    Subgroup.mem_map.2 ⟨x m, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩
  rw [h, Subgroup.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨z, hz, e⟩ := hm
  exact ⟨z, hz, by rw [← e, MulAut.smul_def, MulAut.conj_apply]⟩

theorem character_map_eq_mul [T2Space G] {l : ℕ} [Fact l.Prime] {ι : Type} [DecidableEq ι] {x : ι → G}
    {ch : ι → G →* Multiplicative ℤ_[l]} (hG : Gen x) (hA : IsDualCharacterFamily₂ l x ch) (a : G ≃ₜ* G)
    (ha : ∀ m, ∃ f : G, ∃ z ∈ ZpowersClosure x m, a (x m) = f * z * f⁻¹) (i : ι) (y : G) :
    Multiplicative.toAdd (ch i (a y)) =
      Multiplicative.toAdd (ch i (a (x i))) * Multiplicative.toAdd (ch i y) := by
  let c : ℤ_[l] := Multiplicative.toAdd (ch i (a (x i)))
  let S : Subgroup G :=
    { carrier := {y | Multiplicative.toAdd (ch i (a y)) = c * Multiplicative.toAdd (ch i y)}
      mul_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq, map_mul, toAdd_mul] at *
        rw [hu, hv]; ring
      one_mem' := by simp
      inv_mem' := by
        intro u hu
        simp only [Set.mem_ofPred_eq, map_inv, toAdd_inv] at *
        rw [hu]; ring }
  have hci : Continuous fun y : G => Multiplicative.toAdd (ch i y) :=
    continuous_toAdd.comp (hA.1 i)
  have hS : IsClosed (S : Set G) :=
    isClosed_eq (hci.comp a.continuous) (continuous_const.mul hci)
  refine mem_of_isClosed_of_generators_mem₃ hG S hS (fun m => ?_) y
  show Multiplicative.toAdd (ch i (a (x m))) = c * Multiplicative.toAdd (ch i (x m))
  by_cases hm : m = i
  · subst hm; simp [c, hA.2.1]
  · obtain ⟨f, z, hz, e⟩ := ha m
    have h1 : ch i (f * z * f⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, dualCharacter_eq_one_of_mem_zpowersClosure_ne hA (Ne.symm hm) hz, mul_one, mul_inv_cancel]
    rw [e, h1, hA.2.1 i m, if_neg (Ne.symm hm)]
    simp

end CharacterScalingUnderAut
end G
end PadicSections
