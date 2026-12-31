import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.NodeChart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Lattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.WildSubmoduleLattice

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Grand.Limit Model.Over Tiles Submodule
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over)

theorem commute_rat {R : Type} [Ring R] (f : ℚ →+* R) (c : ℚ) (x : R) : Commute (f c) x := by
  have n := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 c.den_nz)).map f
  have e := congr(f $c.den_mul_eq_num)
  simp only [map_mul, map_natCast, map_intCast] at e n
  rw [commute_iff_eq, ← n.mul_right_inj, (Nat.cast_commute _ x).left_comm, ← mul_assoc, e, Int.cast_comm]

abbrev values : Bound.Flat.Values := { R := Coeff Y }

theorem length_eq {N : Type} [AddCommGroup N] [Module (Coeff Y) N] (Z W : Submodule (Coeff Y) N) : Words.length (values Y) Z W = Rk Z W :=
  (Words.mlen_range (V := values Y) W.mkQ Z W.ker_mkQ).symm.trans ((Rk.top_bot_subtype (Z.map W.mkQ)).trans (by rw [Rk.map_bot, ker_mkQ]))

abbrev scaled (V : Bound.Flat.Values) (r : ℝ) : Bound.Flat.Values where
  R := V.R
  big :=
    { elen M := .ofReal r * V.big.elen M
      elength_zero z := by rw [V.big.elength_zero z, mul_zero]
      elength_add S e := by rw [V.big.elength_add S e, mul_add]
      elength_le_iSup_fg M := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_fg M) _
      elength_pi_le M := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_pi_le M) _
      elength_le_iSup_quot M N a z := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_quot M N a z) _
      elength_limOne_le M f := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_limOne_le M f) _ }

variable {Y} in
theorem length_scaled (r) (Z W : Submodule (Coeff Y) (SectionAmbientModule Y)) : Words.length (scaled (values Y) r) Z W = .ofReal r * Rk Z W := congrArg (_ * ·) (length_eq Y Z W)

end FormsAsCovers.Summit.Far.Wild.Base
