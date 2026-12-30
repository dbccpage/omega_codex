import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoAdaptedLetters

namespace PadicSections
namespace MagnusFiltration

open Module

noncomputable def SurfaceSymplecticBilin (R : Type) [CommRing R] (g : ℕ) :
    (SL g → R) →ₗ[R] (SL g → R) →ₗ[R] R :=
  LinearMap.mk₂ R SurfaceSymplecticForm
    (fun s s' t => by
      simp only [SurfaceSymplecticForm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]; ring)
    (fun c s t => by
      simp only [SurfaceSymplecticForm, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun s t t' => by
      simp only [SurfaceSymplecticForm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]; ring)
    (fun c s t => by
      simp only [SurfaceSymplecticForm, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)

theorem surfaceSymplecticBilin_apply {R : Type} [CommRing R] {g : ℕ} (s t : SL g → R) :
    SurfaceSymplecticBilin R g s t = SurfaceSymplecticForm s t := rfl

theorem surfaceSymplecticForm_antisymm {R : Type} [CommRing R] {g : ℕ} (s t : SL g → R) :
    SurfaceSymplecticForm s t = - SurfaceSymplecticForm t s := by
  simp only [SurfaceSymplecticForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem surfaceSymplecticForm_self {R : Type} [CommRing R] {g : ℕ} (s : SL g → R) :
    SurfaceSymplecticForm s s = 0 := by
  simp only [SurfaceSymplecticForm]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

theorem surfaceSymplecticForm_single_true {R : Type} [CommRing R] {g : ℕ} (z : SL g → R) (i : Fin g) :
    SurfaceSymplecticForm z (Pi.single (i, true) 1) = - z (i, false) := by
  classical
  simp [SurfaceSymplecticForm, Pi.single_apply]

theorem surfaceSymplecticForm_single_false {R : Type} [CommRing R] {g : ℕ} (z : SL g → R) (i : Fin g) :
    SurfaceSymplecticForm z (Pi.single (i, false) 1) = z (i, true) := by
  classical
  simp [SurfaceSymplecticForm, Pi.single_apply]

theorem surfaceForm_nondegenerate {R : Type} [CommRing R] {g : ℕ} (z : SL g → R)
    (h : ∀ y, SurfaceSymplecticForm z y = 0) : z = 0 := by
  funext ⟨i, b⟩
  cases b
  · have := h (Pi.single (i, true) 1)
    rw [surfaceSymplecticForm_single_true] at this
    simpa using this
  · have := h (Pi.single (i, false) 1)
    rw [surfaceSymplecticForm_single_false] at this
    simpa using this

variable {p : ℕ} [Fact p.Prime]

noncomputable def CoordReductionModP {g : ℕ} (x : SL g → ℤ_[p]) : SL g → ZMod p :=
  fun i => PadicInt.toZMod (x i)

theorem toZMod_surfaceSymplecticForm {g : ℕ} (x y : SL g → ℤ_[p]) :
    PadicInt.toZMod (SurfaceSymplecticForm x y) = SurfaceSymplecticForm (CoordReductionModP x) (CoordReductionModP y) := by
  simp [SurfaceSymplecticForm, CoordReductionModP, map_sum, map_sub, map_mul]

theorem isUnit_matrix_of_isUnit_map_toZMod {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ_[p])
    (h : IsUnit (A.map PadicInt.toZMod)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [show A.map PadicInt.toZMod = (PadicInt.toZMod : ℤ_[p] →+* ZMod p).mapMatrix A from rfl,
    ← RingHom.map_det] at h
  by_contra hn
  have hm : A.det ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  rw [hm] at h
  exact not_isUnit_zero h

end MagnusFiltration
end PadicSections
