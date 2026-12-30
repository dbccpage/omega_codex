import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.RayClassCharacter

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem exists_ideleChar_of_rayClassChar (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hF : B.IsFunField ka K) {G : Type} [CommGroup G] (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (m : B.HDiv ka K) (hm : 0 ≤ m) (h : B.HDiv ka K → G)
    (n : ℕ) (hh : ∀ D D', h (D + D') = h D * h D') (hn : ∀ D, h D ^ n = 1)
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1) :
    ∃ ch : Ide ka K →* G, (∀ x, ch x ^ n = 1) ∧
      (∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → ch x = 1) ∧
      (∀ x ∈ UnitIdelesOneModDivisor m, ch x = 1) ∧ ∀ D : B.HDiv ka K, (∀ v ∈ m.support, D v = 0) → ch (piE pi D) = h D := by
  have hB := base_holds ka K hF
  refine ⟨rayClassIdeleChar hB pi hpi m hm h hh hk, fun x => ?_, ?_, fun x hx => ?_, fun D hD => ?_⟩
  · obtain ⟨a, ha0, hga⟩ := exists_ne_zero_isOneModModulus hB pi hpi m hm x
    obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB x a ha0
    rw [rayClassIdeleChar_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk x a D ha0 hga hD]
    exact hn D
  · rintro x ⟨c, hc⟩
    have e : ∀ v, ((((c⁻¹ : Kˣ) : K)) * ((x : B.HPlace ka K → Kˣ) v : K)) = 1 := fun v => by
      rw [hc v]; simp
    rw [rayClassIdeleChar_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk x _ 0 (Units.ne_zero _)
      (fun v _ => by rw [e v]; simp [Og]) (fun V t ht => by rw [e V]; simp)]
    exact divisor_map_zero_eq_one_of_map_add h hh
  · have hle : UnitIdelesOneModDivisor m ≤ (rayClassIdeleChar hB pi hpi m hm h hh hk).ker := by
      refine (Subgroup.closure_le _).2 fun y hy => ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker,
        rayClassIdeleChar_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk y 1 0 one_ne_zero
          (fun v _ => by rw [one_mul]; exact hy.2 v) (fun V t ht => by rw [one_mul, hy.1 V]; simp)]
      exact divisor_map_zero_eq_one_of_map_add h hh
    exact MonoidHom.mem_ker.1 (hle hx)
  · refine rayClassIdeleChar_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk _ 1 D one_ne_zero (fun v hv => ?_) (fun V t ht => ?_)
    · rw [piE_apply₂, hD v hv]; simp [Og]
    · rw [piE_apply₂, one_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
        valuation_eq_of_isUnif₁₆ V (hpi V) ht]

theorem rayClassCharLiftsToIdeles_holds : RayClassCharLiftsToIdeles := by
  intro ka K _ _ _ _ hF l _ pi hpi m hm h n _ hh hn hk
  exact exists_ideleChar_of_rayClassChar ka K hF pi hpi m hm h n hh hn hk

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
