import Mathlib

namespace Grand.Series
open Matrix

variable {κ F : Type} [Fintype κ] [DecidableEq κ] [Field F]

def stretch {R : Type} [CommRing R] (i : κ) : R →* Matrix κ κ R := (diagonalRingHom κ R).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => R) i)

theorem stretch_apply {R : Type} [CommRing R] (i : κ) (x : R) : stretch i x = diagonal (Pi.mulSingle i x) := rfl

theorem map_stretch {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : κ) (x : R) : (stretch i x).map f = stretch i (f x) := by
  simp [stretch_apply, Pi.mulSingle_apply, apply_ite f]

def coordinateScalingGL {R : Type} [CommRing R] (i : κ) : Rˣ →* GL κ R := Units.map (stretch i)

theorem coordinateScalingGL_eq (i j : κ) (u : Fˣ) :
    coordinateScalingGL i u = .map (Int.castRingHom F) (.swap ℤ i j) * coordinateScalingGL j u * GeneralLinearGroup.map (Int.castRingHom F) (.swap ℤ i j) := by
  rw [GeneralLinearGroup.map_swap]
  refine Units.ext (?_ : stretch i u.1 = swap F i j * stretch j u.1 * swap F i j)
  ext a b
  simp [Matrix.swap, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, stretch_apply, diagonal_apply, Pi.mulSingle_apply, Equiv.swap_apply_eq_iff]

theorem mem_of_generators (G : Subgroup (GL κ F)) (j : κ) (int : ∀ γ : GL κ ℤ, GeneralLinearGroup.map (Int.castRingHom F) γ ∈ G)
    (diag : ∀ u : Fˣ, coordinateScalingGL j u ∈ G) (γ) : γ ∈ G := by
  let M := G.toSubmonoid.map (Units.coeHom _)
  have one (i : κ) {x : F} (n : x ≠ 0) : stretch i x ∈ M :=
    ⟨coordinateScalingGL i (.mk0 x n), coordinateScalingGL_eq i j (Units.mk0 x n) ▸ G.mul_mem (G.mul_mem (int _) (diag _)) (int _), rfl⟩
  have int (γ : Matrix κ κ ℤ) (u : IsUnit γ) : γ.map (Int.castRingHom F) ∈ M := ⟨_, int u.unit, rfl⟩
  suffices γ.1 ∈ M from this.elim fun δ h => Units.ext h.2 ▸ h.1
  refine diagonal_transvection_induction_of_det_ne_zero (· ∈ M) γ.1 γ.det_ne_zero (fun D n => ?_) (fun t => ?_) fun _ _ _ _ => mul_mem
  · rw [det_diagonal, Finset.prod_ne_zero_iff] at n
    exact Finset.univ_prod_mulSingle D ▸ prod_mem (S := M.comap (diagonalRingHom κ F).toMonoidHom) fun i h => one i (n i h)
  · obtain ⟨i, j, ne, c⟩ := t
    rcases eq_or_ne c 0 with rfl | n
    · simp
    convert mul_mem (mul_mem (one i n) (int (transvection i j 1) ((isUnit_iff_isUnit_det _).2 (by simp [ne])))) (one i (inv_ne_zero n))
    ext a b
    simp only [stretch_apply, diagonal_mul, mul_diagonal, TransvectionStruct.toMatrix_mk, transvection, map_apply, Matrix.add_apply, single_apply,
      Matrix.one_apply, Pi.mulSingle_apply, eq_intCast]
    push_cast
    grind

end Grand.Series
