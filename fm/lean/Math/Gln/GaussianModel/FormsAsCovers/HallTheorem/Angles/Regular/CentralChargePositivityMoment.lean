import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.ProjectiveSpaceToLines
import Gln.GaussianModel.FormsAsCovers.ShearedStability.PointCentralCharge
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines FormsAsCovers.Hall.Angles.Free Finset Polynomial

variable {r : ℕ}

theorem card_mon (b : Fin r → ℤ) : Fintype.card (Mon (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) 0 b) = ∏ i, (b i + 1).toNat := by
  have h (d) : (Signs.poly (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) 0).Has b d ↔ ∀ i, (0 ≤ d (i, 0) ∧ 0 ≤ d (i, 1)) ∧ d (i, 0) + d (i, 1) = b i := by
    simp [Signs.Has, Signs.Mem, wt, Fintype.sum_prod_type_right, Pi.single_apply, funext_iff, forall_and]
  have e : Mon (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) 0 b ≃ ∀ i, Set.Icc 0 (b i) := ⟨fun d i => ⟨d.1 (i, 0), by have := (h _).1 d.2 i; grind⟩,
    fun x => ⟨fun s => if s.2 = 0 then x s.1 else b s.1 - x s.1, (h _).2 fun i => by simp [(x i).2.1, (x i).2.2]⟩,
    fun d => Subtype.ext (_root_.funext fun ⟨i, k⟩ => by have := (h _).1 d.2 i; fin_cases k <;> simp; omega), fun _ => by simp⟩
  rw [Fintype.card_congr e]; simp

theorem moment_pos [NeZero r] (s : Scale r) {R : Type} [Ring R] [BigLength R] (W : Free.Val R) (ne : elen W.obj ≠ 0) : 0 < ∑ n, (s.coef n).im * n.1 := by
  have w0 := ENNReal.toReal_pos ne W.2.ne
  obtain ⟨e, -, iso, -⟩ := OnLines.exists_up (r := r) R (a := r - 1) (b := r - 1) (a' := 0) (b' := 0) (by simp) (by simp)
  obtain ⟨p, deg, val⟩ := exists_chi_poly (E := (O (space r) R (r - 1 : ℤ)).obj W) (a := 0)
  replace val (n : ℤ) (l : 0 ≤ n) : (((O (space r) R (r - 1 : ℤ)).obj W).obj.hl n 0).toReal = p.eval (n : ℝ) := by
    rw [← val, chi, finsum_eq_single _ 0 fun j k => by rw [cohomologyLength_O_of_ne_zero W (by simp; omega) k]; simp]; simp
  have row (c : ℕ) (a) (m : a ∈ box r 0) : ∑ n : Fin (r + 1), (upDegs a).count (n : ℤ) * p.eval (c + n : ℝ) = (∏ i, (a i + c + 1 : ℝ)) * (elen W.obj).toReal := by
    have nn (i) : 0 ≤ a i := by have := mem_box.1 m i; omega
    have k := congrArg ENNReal.toReal ((cohomologyLength_congr₂ ((isFin _).ι.mapIso (asIso (e.app W))) _ 0).trans (cohomologyLength_up ((O (space r) R (r - 1 : ℤ)).obj W).obj m c 0))
    rw [sum_multiset_map_count, sum_subset (s₂ := .image (fun n : Fin (r + 1) => (n : ℤ)) univ) (fun n l => by
      have := upDegs_bound m (Multiset.mem_toFinset.1 l)
      exact mem_image.2 ⟨⟨n.toNat, by omega⟩, by simp, by simp [this.1]⟩) (by simp +contextual), sum_image fun _ _ _ _ h => by omega] at k
    simp only [nsmul_eq_mul] at k
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (by simp) (cohomologyLength_ne_top₂ (ObjectProperty.FullSubcategory.property _) _ _)] at k
    refine .trans (sum_congr rfl fun n _ => by simp [val (c + n) (by omega)]) (k.symm.trans ?_)
    refine (congrArg _ (cohomologyLength_O_eq_ite (𝔸 := lines r) (a := 0) (b := fun i => a i + c) W (fun i => by have := nn i; simp; omega) 0)).trans ?_
    rw [ite_eq_left rfl, ENNReal.toReal_mul, ENNReal.toReal_natCast, card_mon, Nat.cast_prod]
    exact congrArg (· * _) (prod_congr rfl fun i _ => mod_cast Int.toNat_of_nonneg (a := a i + c + 1) (by have := nn i; omega))
  have eq : ∑ n, C (s.coef n) * taylor (n : ℂ) (p.map Complex.ofRealHom) = (X + C (1 + s.point : ℂ)) ^ r * C ((elen W.obj).toReal : ℂ) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective Nat.cast_injective).mono (Set.range_subset_iff.2 fun c => ?_))
    have ev (n : Fin (r + 1)) : (p.map Complex.ofRealHom).eval (c + n : ℂ) = (p.eval (c + n : ℝ) : ℝ) := by
      rw [Polynomial.eval_map]; simpa using p.eval₂_hom Complex.ofRealHom (c + n)
    simp only [Set.mem_ofPred, eval_finsetSum, eval_mul, eval_C, taylor_eval, ev, eval_pow, eval_add, eval_X, Scale.coef, sum_mul, mul_assoc]
    rw [sum_comm, sum_congr rfl (g := fun a => weight (fun _ => s.point) a * (∏ i, (a i + c + 1 : ℂ)) * (elen W.obj).toReal) fun a m => by
      rw [← mul_sum, mul_assoc]; exact congrArg _ (by simpa using congrArg Complex.ofReal (row c a m)), ← sum_mul]
    simp only [weight, ← prod_mul_distrib]
    exact congrArg (· * _) ((prod_univ_sum (fun _ : Fin r => {0, 0 + 1})
      fun _ (a : ℤ) => (if a = 0 then 1 - (s.point : ℂ) else s.point) * (a + c + 1)).symm.trans (by simp; congr 1; ring))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne r)
  have top (x : ℂ) (j) (l : k ≤ j) : (taylor x (p.map Complex.ofRealHom)).coeff j = p.coeff j + (j + 1) * p.coeff (j + 1) * x := by
    rw [taylor_coeff, eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le ..).trans_lt (by rw [natDegree_map]; omega))]
    simp [sum_range_succ, hasseDeriv_coeff, add_comm 1 j]
  have h₁ := congrArg (fun p => (coeff p (k + 1)).re) eq
  have h₂ := congrArg (fun p => (coeff p k).im) eq
  have real : ∑ n, (s.coef n).im = 0 := by rw [← Complex.im_sum, Shear.sum_coef]; simp
  simp only [finsetSum_coeff, coeff_C_mul, coeff_mul_C, coeff_X_add_C_pow, top _ _ le_rfl, top _ _ k.le_succ,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le deg)] at h₁ h₂
  simp [← sum_mul] at h₁
  simp [mul_add (s.coef _).im, sum_add_distrib, ← sum_mul, real, mul_left_comm (s.coef _).im, ← mul_sum] at h₂
  have := pos_of_mul_pos_right (h₁ ▸ w0) (Shear.sum_re_coef_pos s).le
  exact pos_of_mul_pos_right (h₂ ▸ mul_pos (mul_pos s.point.im_pos k.cast_add_one_pos) w0) (by positivity)

end FormsAsCovers.Hall.Angles.Regular
