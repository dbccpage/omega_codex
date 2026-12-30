import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace DifferenceCharacterOnCosets

open HE

theorem inj_char (F : Type) [Field F] [Finite F] : ∃ om : Fˣ →* ℂˣ, Function.Injective om := by
  have : Fintype F := Fintype.ofFinite F
  have hN : NeZero (Nat.card Fˣ) := ⟨Nat.card_pos.ne'⟩
  have hc : Nat.card Fˣ = Nat.card (rootsOfUnity (Nat.card Fˣ) ℂ) := by
    rw [Complex.card_rootsOfUnity]
  let e : Fˣ ≃* rootsOfUnity (Nat.card Fˣ) ℂ := mulEquivOfCyclicCardEq hc
  refine ⟨(rootsOfUnity (Nat.card Fˣ) ℂ).subtype.comp e.toMonoidHom, ?_⟩
  intro z z' h
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at h
  exact e.injective (Subtype.ext h)

theorem norm_character_apply_eq_one {G : Type} [Group G] [Finite G] (om : G →* ℂˣ) (z : G) :
    ‖((om z : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((om z : ℂˣ) : ℂ) ^ (Nat.card G) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Nat.card_pos.ne'

theorem diff_coset {K : Type} [Field K] {H N : Subgroup (GK K)} {Th : GK K → ℂ} (hN : N ≤ H)
    (hD : DiffChar H N Th) {g : GK K} (hg : g ∈ H) {n : GK K} (hn : n ∈ N) :
    Th (g * n) = Th g := by
  obtain ⟨n₁, n₂, r₁, r₂, htr, hTh⟩ := hD
  have e1 := hTh (⟨g, hg⟩ * ⟨n, hN hn⟩)
  rw [map_mul, map_mul, (htr ⟨n, hN hn⟩ hn).1, (htr ⟨n, hN hn⟩ hn).2, mul_one, mul_one] at e1
  exact e1.trans (hTh ⟨g, hg⟩).symm

end DifferenceCharacterOnCosets
end G
end PadicSections
