import Gln.AnabelianGeometry.Foundations.MagnusExpansion.IndependentFamilyExtension
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SymplecticDualFamily

namespace PadicSections
namespace MagnusFiltration

open Module

theorem surfaceSymplecticForm_sub_left {R : Type} [CommRing R] {g : ℕ} (x y z : SL g → R) :
    SurfaceSymplecticForm (x - y) z = SurfaceSymplecticForm x z - SurfaceSymplecticForm y z := by
  simp only [← surfaceSymplecticBilin_apply, map_sub, LinearMap.sub_apply]

theorem surfaceSymplecticForm_add_left {R : Type} [CommRing R] {g : ℕ} (x y z : SL g → R) :
    SurfaceSymplecticForm (x + y) z = SurfaceSymplecticForm x z + SurfaceSymplecticForm y z := by
  simp only [← surfaceSymplecticBilin_apply, map_add, LinearMap.add_apply]

theorem surfaceSymplecticForm_smul_left {R : Type} [CommRing R] {g : ℕ} (r : R) (x z : SL g → R) :
    SurfaceSymplecticForm (r • x) z = r * SurfaceSymplecticForm x z := by
  simp only [← surfaceSymplecticBilin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem surfaceSymplecticForm_sub_right {R : Type} [CommRing R] {g : ℕ} (x y z : SL g → R) :
    SurfaceSymplecticForm z (x - y) = SurfaceSymplecticForm z x - SurfaceSymplecticForm z y := by
  simp only [← surfaceSymplecticBilin_apply, map_sub]

theorem surfaceSymplecticForm_add_right {R : Type} [CommRing R] {g : ℕ} (x y z : SL g → R) :
    SurfaceSymplecticForm z (x + y) = SurfaceSymplecticForm z x + SurfaceSymplecticForm z y := by
  simp only [← surfaceSymplecticBilin_apply, map_add]

theorem surfaceSymplecticForm_smul_right {R : Type} [CommRing R] {g : ℕ} (r : R) (x z : SL g → R) :
    SurfaceSymplecticForm z (r • x) = r * SurfaceSymplecticForm z x := by
  simp only [← surfaceSymplecticBilin_apply, map_smul, smul_eq_mul]

theorem surfaceSymplecticForm_zero_right {R : Type} [CommRing R] {g : ℕ} (z : SL g → R) :
    SurfaceSymplecticForm z 0 = 0 := by
  simp only [← surfaceSymplecticBilin_apply, map_zero]

variable {p : ℕ} [Fact p.Prime]

theorem padicInt_isUnit_of_toZMod_ne_zero {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hn
  have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  exact h hm

theorem exists_lift_family_mod_p_extending {g : ℕ} {ι : Type} (cb : SL g → SL g → ZMod p) (w : ι → SL g → ℤ_[p])
    (j : ι → SL g) (hj : Function.Injective j) (hw : ∀ i, CoordReductionModP (w i) = cb (j i)) :
    ∃ c : SL g → SL g → ℤ_[p], (∀ a, CoordReductionModP (c a) = cb a) ∧ ∀ i, c (j i) = w i := by
  classical
  refine ⟨fun a => if h : ∃ i, j i = a then w h.choose else fun k => ((cb a k).val : ℤ_[p]),
    fun a => ?_, fun i => ?_⟩
  · by_cases h : ∃ i, j i = a
    · simp only [dif_pos h, hw, h.choose_spec]
    · simp only [dif_neg h]
      funext k
      simp [CoordReductionModP]
  · have h : ∃ i', j i' = j i := ⟨i, rfl⟩
    simp only [dif_pos h]
    rw [hj h.choose_spec]

theorem card_letters_eq_finrank (g : ℕ) :
    Fintype.card (SL g) = finrank (ZMod p) (SL g → ZMod p) := by
  rw [Module.finrank_fintype_fun_eq_card]

end MagnusFiltration
end PadicSections
