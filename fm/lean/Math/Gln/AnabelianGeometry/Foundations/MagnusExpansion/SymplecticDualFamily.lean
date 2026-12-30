import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SymplecticFormReduction

namespace PadicSections
namespace MagnusFiltration

theorem exists_sum_smul_eq_of_isUnit_matrix {R : Type} [CommRing R] {g : ℕ} (c : SL g → SL g → R)
    (h : IsUnit (Matrix.of fun i a => c a i)) (z : SL g → R) :
    ∃ s : SL g → R, ∑ a, s a • c a = z := by
  obtain ⟨s, hs⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h z
  refine ⟨s, ?_⟩
  rw [← hs]
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem exists_sum_smul_eq_of_linearIndependent {K : Type} [Field K] {g : ℕ} (c : SL g → SL g → K)
    (hc : LinearIndependent K c) (z : SL g → K) : ∃ s : SL g → K, ∑ a, s a • c a = z := by
  refine exists_sum_smul_eq_of_isUnit_matrix c ?_ z
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  exact hc

theorem exists_sum_smul_eq_of_linearIndependent_mod_p {p : ℕ} [Fact p.Prime] {g : ℕ} (c : SL g → SL g → ℤ_[p])
    (hc : LinearIndependent (ZMod p) fun a => CoordReductionModP (c a)) (z : SL g → ℤ_[p]) :
    ∃ s : SL g → ℤ_[p], ∑ a, s a • c a = z := by
  refine exists_sum_smul_eq_of_isUnit_matrix c (isUnit_matrix_of_isUnit_map_toZMod _ ?_) z
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  exact hc

theorem surfaceForm_eq_sum_single {R : Type} [CommRing R] {g : ℕ} (z x : SL g → R) :
    SurfaceSymplecticForm z x = ∑ i, SurfaceSymplecticForm z (Pi.single i 1) * x i := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, surfaceSymplecticForm_single_true, surfaceSymplecticForm_single_false]
  unfold SurfaceSymplecticForm
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem surfaceSymplecticForm_sum_smul_left {R : Type} [CommRing R] {g : ℕ} {ι : Type} [Fintype ι] (s : ι → R)
    (c : ι → SL g → R) (y : SL g → R) :
    SurfaceSymplecticForm (∑ a, s a • c a) y = ∑ a, s a * SurfaceSymplecticForm (c a) y := by
  rw [← surfaceSymplecticBilin_apply, map_sum, LinearMap.sum_apply]
  simp [surfaceSymplecticBilin_apply]

theorem surfaceSymplecticForm_sum_smul_right {R : Type} [CommRing R] {g : ℕ} {ι : Type} [Fintype ι] (s : ι → R)
    (c : ι → SL g → R) (y : SL g → R) :
    SurfaceSymplecticForm y (∑ a, s a • c a) = ∑ a, s a * SurfaceSymplecticForm y (c a) := by
  rw [← surfaceSymplecticBilin_apply, map_sum]
  simp [surfaceSymplecticBilin_apply]

theorem exists_surfaceForm_dual_family {p : ℕ} [Fact p.Prime] {g : ℕ} (c : SL g → SL g → ℤ_[p])
    (hc : LinearIndependent (ZMod p) fun a => CoordReductionModP (c a)) :
    ∃ d : SL g → SL g → ℤ_[p], ∀ a b, SurfaceSymplecticForm (c a) (d b) = if a = b then 1 else 0 := by
  classical
  let Ψ : Matrix (SL g) (SL g) ℤ_[p] := Matrix.of fun a i => SurfaceSymplecticForm (c a) (Pi.single i 1)
  have hΨ : ∀ x, Ψ.mulVec x = fun a => SurfaceSymplecticForm (c a) x := by
    intro x; funext a
    rw [surfaceForm_eq_sum_single]
    simp [Ψ, Matrix.mulVec, dotProduct]
  have hred : ∀ y, (Ψ.map PadicInt.toZMod).mulVec y =
      fun a => SurfaceSymplecticForm (CoordReductionModP (c a)) y := by
    intro y; funext a
    rw [surfaceForm_eq_sum_single]
    simp only [Ψ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, toZMod_surfaceSymplecticForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext k
    simp [CoordReductionModP, Pi.single_apply, apply_ite]
  have hinj : Function.Injective (Ψ.map PadicInt.toZMod).mulVec := by
    intro y1 y2 hy
    have h0 : ∀ a, SurfaceSymplecticForm (CoordReductionModP (c a)) (y1 - y2) = 0 := by
      intro a
      have := congrFun (by rw [Matrix.mulVec_sub, hy, sub_self] :
        (Ψ.map PadicInt.toZMod).mulVec (y1 - y2) = 0) a
      rw [hred] at this
      simpa using this
    have h1 : ∀ z, SurfaceSymplecticForm (y1 - y2) z = 0 := by
      intro z
      obtain ⟨s, hs⟩ := exists_sum_smul_eq_of_linearIndependent _ hc z
      rw [surfaceSymplecticForm_antisymm, ← hs, surfaceSymplecticForm_sum_smul_left]
      simp [h0]
    exact sub_eq_zero.mp (surfaceForm_nondegenerate _ h1)
  have hU : IsUnit Ψ :=
    isUnit_matrix_of_isUnit_map_toZMod _ (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hU
  choose d hd using fun b => hsurj (fun a => if a = b then 1 else 0)
  refine ⟨d, fun a b => ?_⟩
  have := congrFun (hd b) a
  rw [hΨ] at this
  exact this

end MagnusFiltration
end PadicSections
