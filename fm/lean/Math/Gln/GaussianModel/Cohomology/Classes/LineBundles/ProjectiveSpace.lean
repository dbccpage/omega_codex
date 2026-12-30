import Gln.GaussianModel.Cohomology.Classes.LineBundles.Chern
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Point
import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ProjectiveSpace

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Finset TensorProduct

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {σ : Type} [Finite σ] {n : ℕ}

@[simp] theorem chi_one_point : chi (1 : ClassSpace (point k) R) = 1 := by
  rw [← ord_O, chi_ord .of_finite, (good_point _ _).euler]
  exact_mod_cast (finrank_top k k).trans (Module.finrank_self k)

theorem chi_smul_one (x : ClassSpace (point k) R) : chi x • 1 = x := by
  refine DFunLike.congr_fun (ext_sheaf (S := chi.smulRight 1) (T := .id ℝ _) fun E s => ?_) x
  have := s.finite 0 0
  have := s.projective 0 0
  have b : Bijective (((E.H 0).fromFree (g := 0) .id).part 0) := by
    refine ⟨fun x y e => Rep.Part.ext ((TensorProduct.lid k ((E.H 0).Part 0)).injective (Rep.Part.ext ?_)),
      fun v => ⟨⟨1 ⊗ₜ v, Mod.tmul_mem_times (M := (point k).O) (point k).one_mem v⟩, Rep.Part.ext (one_smul (point k).A v.val)⟩⟩
    have h (x : k ⊗[k] (E.H 0).Part 0) : (TensorProduct.lid k _ x).val = (E.H 0).fromFree (g := 0) .id x :=
      x.inductionOn (fun _ _ => rfl) fun x y a b => by
        rw [LinearEquiv.map_add, Rep.Part.val_add, a, b]; exact (((E.H 0).fromFree (g := 0) .id).hom.map_add x y).symm
    exact (h _).trans (congr(($e).val).trans (h _).symm)
  have e : E.cl = E.dimH 0 0 • 1 := (like_H E).cl.trans <|
    (like_of_ray (g := 0) _ (polarises_point k 0).ample fun _ => b).symm.cl.trans (cl_times (M := (point k).O) .of_finite _)
  simp [e]

variable (k R) in
theorem bijective_chi_point : Bijective (chi : ClassSpace (point k) R → ℝ) := bijective_iff_has_inverse.2 ⟨(· • 1), chi_smul_one, fun _ => by simp⟩

theorem push_toPoint (x : ClassSpace X R) : push X.toPoint x = chi x • 1 := by rw [← chi_smul_one (push _ x), chi_push]

theorem Line.dim_space_le (e : Nat.card σ = n + 1) : (space k σ).dim ≤ n := by
  have := Fintype.ofFinite σ
  have : Nonempty σ := (Nat.card_pos_iff.1 (by omega)).1
  exact ciSup_le' fun x => ((pureDim_space k σ).dim_le x).trans (by simp [← Nat.card_eq_fintype_card, e])

theorem chern_space_pow (e : Nat.card σ = n + 1) : (chern (X := space k σ) (R := R) (1 : ℤ)) ^ (n + 1) = 0 :=
  chern_pow _ (Nat.lt_succ_of_le (Line.dim_space_le e))

theorem chi_chern_space_pow (e : Nat.card σ = n + 1) : chi ((chern (X := space k σ) (R := R) (1 : ℤ) ^ n) 1) = 1 := by
  let T (g : ℤ) : ClassSpace (space k σ) R →L[ℝ] ClassSpace (space k σ) R := twist g
  have key (m : ℕ) : ∀ r, m + r = n → ∀ g : ℤ, chi (((1 - T (-1)) ^ m) (T g 1)) = (Ring.choose (g + r) r : ℤ) := by
    induction m with intro r h g
    | zero => exact (chi_twist_one (X := space k σ) g).trans (congrArg _ (space_euler k (by omega) g))
    | succ m ih =>
      have : (1 - T (-1)) (T g 1) = T g 1 - T (-1 + g) 1 := congrArg (T g 1 - ·) (twist_twist ..)
      rw [pow_succ]
      change chi (((1 - T (-1)) ^ m) ((1 - T (-1)) (T g 1))) = _
      rw [this, map_sub, map_sub, ih (r + 1) (by omega), ih (r + 1) (by omega), show -1 + g + (r + 1 : ℕ) = g + r by omega,
        Nat.cast_succ, ← add_assoc, Ring.choose_succ_succ]
      simp
  have := key n 0 rfl 0
  rw [show T 0 1 = 1 from twist_zero _, Ring.choose_zero_right, Int.cast_one] at this
  rwa [chern_pow_eq _ (Line.dim_space_le e)]

end GaussianCohomology.ClassSpace
