import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.ArrayImages
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.FormulaLattices

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

theorem copy_box_lattice (a : Fin 2) (p : κ → ProfileWithHeight) :
    cp hf a (Sub.box (hf.lattice ∘ p)) = Sub.box fun i => cp hf a (hf.lattice (p i)) :=
  (hf.action.hom _).app_box _

theorem val_image_copy_box (a : Fin 2) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) :
    val (img v (cp hf a (Sub.box (hf.lattice ∘ p)))) = f v p := by
  rw [cp, ← app_img, hf.action.val_app, val_img_box hf hv]

theorem side_zero (s : Bool) (Z : hf.place.Sub ι) : side hf s Z 0 = op s Z (hf.place.ball 0 ι) :=
  congrArg (op s Z) (by simpa using! copy_lattice_zero_pow_eq_ball hf (ι := ι) 1 0)

theorem val_side_add (Z : hf.place.Sub ι) (p : ProfileWithHeight) :
    val (side hf true Z p) + val (side hf false Z p) = val Z + card ι * p.2 :=
  (val_sup_add_val_inf Z _).trans (by rw [val_pow, val_copy₂, hf.val_lattice])

theorem colPi_side (s : Bool) (Z : hf.place.Sub ι) (p : κ → ProfileWithHeight) :
    (colPi fun i => side hf s Z (p i)) =
      op s (cols κ Z) (rows ι (cp hf 1 (Sub.box (hf.lattice ∘ p)))) :=
  (colPi_op s Z _).trans (by rw [copy_box_lattice])

theorem dist_side_le (s : Bool) (Z : hf.place.Sub ι) (p q : ProfileWithHeight) :
    dist (side hf s Z p) (side hf s Z q) ≤ card ι * dist (hf.lattice p) (hf.lattice q) :=
  (dist_op_le ..).trans ((dist_pow_le ..).trans_eq
    (congrArg _ ((hf.action.hom _).isometry_app.dist_eq ..)))

theorem abs_sideVol_le (s : Bool) (Z : hf.place.Sub ι) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) :
    |sideVol hf s Z v p| ≤ card ι * ∑ i, dist (hf.lattice (p i)) (hf.lattice 0) := by
  rw [sideVol, ← val_cols, ← img_cols hv, ← colPi_const, Finset.mul_sum]
  exact (abs_val_sub_val_le ..).trans ((dist_img_le ..).trans ((dist_colPi_le ..).trans
    (Finset.sum_le_sum fun i _ => dist_side_le ..)))

theorem sideVol_add_le (Z : hf.place.Sub ι) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → ProfileWithHeight) : sideVol hf true Z v p + sideVol hf false Z v p ≤ card ι * f v p := by
  simp only [sideVol, colPi_side]
  set X := cp hf 1 (Sub.box (hf.lattice ∘ p))
  have image : val (img v X) = f v p := val_image_copy_box hf 1 hv p
  have upper : _ ≤ val (cols ρ Z ⊔ rows ι (img v X)) := val_mono (img_op_le hv true Z X)
  have lower : _ ≤ val (cols ρ Z ⊓ rows ι (img v X)) := val_mono (img_op_le hv false Z X)
  have modular := val_sup_add_val_inf (cols ρ Z) (rows ι (img v X))
  have zero := val_side_add hf Z 0
  rw [Prod.snd_zero, mul_zero, add_zero] at zero
  rw [val_cols, val_rows, image, ← zero] at modular
  linarith

theorem rayLattice_eq_copy_twist (m : ℕ) : evenSiteLattice hf S m = cp hf 0 (twist (-(m : ℝ)) (S.1 (2 * m))) :=
  (hf.action.app_twist ..).symm

theorem ball_le_rayLattice (m : ℕ) : hf.place.ball m ι ≤ evenSiteLattice hf S m := by
  have le := (hf.place.twistHom (-(m : ℝ))).isLax.monotone (S.2.mem_Icc (2 * m)).1
  have ball : twist (-(m : ℝ)) (hf.place.ball (2 * m : ℕ) ι) = hf.place.ball m ι := by
    rw [twist_ball]
    congr 1
    push_cast
    ring
  rw [rayLattice_eq_copy_twist, ← copy_ball hf 0, ← ball]
  exact (hf.action.hom _).isLax.monotone le

theorem rayLattice_inf_ball (m : ℕ) : evenSiteLattice hf S m ⊓ hf.place.ball 0 ι = cp hf 0 (S.1 m) := by
  rw [rayLattice_eq_copy_twist, ← copy_ball hf 0 0, cp, cp, ← Hom.app_inf, inf_comm, two_mul, S.2.ball_inf_twist,
    cp]

theorem val_ray_eq (n : ℕ) : val (S.1 n) = n * (dim S - card ι) :=
  val_ray S n

theorem val_side_int (k : ℤ) {m : ℕ} (le : |k| ≤ m) :
    val (side hf true (evenSiteLattice hf S m) (0, (k : ℝ))) - val (side hf true (evenSiteLattice hf S m) 0) =
      mass S true * k := by
  have value (k : ℤ) (le : |k| ≤ m) : val (side hf true (evenSiteLattice hf S m) (0, (k : ℝ))) =
      (m - k) * (dim S - card ι) + m * card ι := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := m - k) (by linarith [le_abs_self k])
    have cast : (n : ℝ) = m - k := by exact_mod_cast hn.symm
    have small : n ≤ 2 * m := by have := neg_abs_le k; omega
    have ball : (cp hf 1 (hf.lattice (0, (k : ℝ)))).pow ι =
        cp hf 0 (twist (-(m : ℝ)) (hf.place.ball n ι)) := by
      rw [twist_ball, copy_ball, ← copy_lattice_zero_pow_eq_ball hf 1, cast]
      congr 4
      ring
    change val (_ ⊔ _) = _
    rw [ball, rayLattice_eq_copy_twist, cp, cp, ← Hom.app_sup, ← twist_sup, S.2.sup_ball small, hf.action.val_app,
      val_twist, val_ray_eq, cast]
    ring
  have zero := value 0 (by simp)
  rw [Int.cast_zero, Prod.mk_zero_zero] at zero
  rw [value k le, zero, mass, Bool.cond_true]
  ring

theorem mass_nonneg (s : Bool) : 0 ≤ mass S s := by
  cases s
  · exact dim_bot.ge.trans (val_mono (bot_le (a := S)))
  · exact sub_nonneg.2 ((val_mono (le_top (a := S))).trans_eq (hf.place.genericFibre.val_top ι))

theorem mass_add_mass : mass S true + mass S false = card ι :=
  sub_add_cancel ..

theorem tendsto_piece (s : Bool) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p) :
    Tendsto (fun m => sideVol hf s (evenSiteLattice hf S m) v p) (hyperfilter ℕ) (𝓝 (piece hf S s v p)) :=
  (hyperfilter ℕ).tendsto_limUnder_of_norm_le (.of_forall fun _ => abs_sideVol_le hf s _ hv p)

theorem piece_add_piece_le {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p) :
    piece hf S true v p + piece hf S false v p ≤ card ι * f v p :=
  le_of_tendsto' ((tendsto_piece hf S true hv p).add (tendsto_piece hf S false hv p))
    fun _ => sideVol_add_le hf _ hv p

end ExactProducts
