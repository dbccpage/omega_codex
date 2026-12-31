import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexGammaQuotient
open Complex Filter
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.GammaQuotientDivisor
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient DirichletSeriesPositivity
def yw (x : ℤ × ℂ) : ℂ := x.2 - (x.1.natAbs : ℂ) / 2
theorem O_succ (X : Multiset (ℤ × ℂ)) (t : ℂ) : O X t = O X (t + 1) + ((X.map yv + X.map yw).count (-t) : ℤ) := by
  have e1 := sum_ite_count (X.map yv) t
  have e2 := sum_ite_count (X.map yw) t
  rw [Multiset.count_add]
  push_cast
  rw [← e1, ← e2, Multiset.map_map, Multiset.map_map]
  unfold O
  rw [← Multiset.sum_map_add, ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp]
  have a := pole_succ (t + yv x)
  have b := pole_succ (1 - (t + 1) - x.2 + (x.1.natAbs : ℂ) / 2)
  rw [show 1 - (t + 1) - x.2 + (x.1.natAbs : ℂ) / 2 + 1 = 1 - t - x.2 + (x.1.natAbs : ℂ) / 2 by ring] at b
  rw [show t + yv x + 1 = t + 1 + yv x by ring] at a
  have c : (1 - (t + 1) - x.2 + (x.1.natAbs : ℂ) / 2 = 0) ↔ t + yw x = 0 := by
    unfold yw
    constructor <;> intro h <;> linear_combination -h
  simp only [c] at b
  rw [a, b]
  rw [show pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2) = pole (1 - (t + 1) - x.2 + (x.1.natAbs : ℂ) / 2) - (if t + yw x = 0 then 1 else 0) by rw [b]; ring]
  ring
theorem core2 {X Y : Multiset (ℤ × ℂ)} {C : ℂ} (hC : C ≠ 0) (e : MeromorphicEq (gR X) fun s => C * gR Y s) :
    X.map yv + X.map yw = Y.map yv + Y.map yw := by
  have h := O_eq hC e
  ext y
  have a := O_succ X (-y)
  have b := O_succ Y (-y)
  rw [neg_neg] at a b
  rw [h, h (-y + 1)] at a
  have : ((X.map yv + X.map yw).count y : ℤ) = (Y.map yv + Y.map yw).count y := by linarith
  exact_mod_cast this
theorem map_yv_add_map_yw (X : Multiset (ℤ × ℂ)) : X.map yv + X.map yw = pz X + antiholomorphicExponents X := by
  induction X using Multiset.induction_on with
  | empty => simp [pz, antiholomorphicExponents]
  | cons a X ih =>
    unfold pz antiholomorphicExponents at ih ⊢
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, ih]
    rcases le_total 0 a.1 with h | h
    · have e : ((a.1.natAbs : ℕ) : ℂ) = (a.1 : ℂ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
      simp only [yv, yw, e]
    · have e : ((a.1.natAbs : ℕ) : ℂ) = -(a.1 : ℂ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h]; simp
      simp only [yv, yw, e]
      rw [Multiset.cons_swap]
      congr 3 <;> ring
theorem pz_add_qz_eq_of_gammaQuotient_eq {X Y : Multiset (ℤ × ℂ)} {C : ℂ} (hC : C ≠ 0) (e : MeromorphicEq (gR X) fun s => C * gR Y s) :
    pz X + antiholomorphicExponents X = pz Y + antiholomorphicExponents Y := by
  rw [← map_yv_add_map_yw, ← map_yv_add_map_yw]; exact core2 hC e
variable {ι : Type} [Fintype ι]
theorem filter_sum_eq_single (Z : ι → Multiset ℂ) (p : ℂ → Prop) (i : ι) (h1 : ∀ y ∈ Z i, p y)
    (h2 : ∀ j, j ≠ i → ∀ y ∈ Z j, ¬ p y) : (∑ j, Z j).filter p = Z i := by
  ext y
  rw [Multiset.count_filter, Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single i (fun j _ hj => Multiset.count_eq_zero.2 fun hy => h2 j hj y hy h) (by simp)]
  · exact (Multiset.count_eq_zero.2 fun hy => h (h1 y hy)).symm
theorem ex_bd (T : Multiset ℂ) (f : ℂ → ℝ) : ∃ R : ℝ, ∀ y ∈ T, f y < R := by
  obtain ⟨M, hM⟩ := (T.toFinset.image f).exists_le
  exact ⟨M + 1, fun y hy => by
    have := hM (f y) (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 hy))
    linarith⟩
theorem ex_bd2 (T : ι → Multiset ℂ) (f : ℂ → ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ j, ∀ y ∈ T j, f y < R := by
  obtain ⟨R, hR⟩ := ex_bd (∑ j, T j) f
  refine ⟨max R 1, le_max_right _ _, fun j y hy => lt_of_lt_of_le (hR y ?_) (le_max_left _ _)⟩
  exact Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, hy⟩
theorem pz_sh_eq_sum_map_add (a : ι → ℤ) (X : ι → Multiset (ℤ × ℂ)) : pz (sh a X) = ∑ j, (pz (X j)).map (· + (a j : ℂ)) := by
  unfold sh
  rw [pPart_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pz, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun x _ => ?_
  push_cast; ring
theorem qz_sh_eq_sum_map_add_neg (a : ι → ℤ) (X : ι → Multiset (ℤ × ℂ)) : antiholomorphicExponents (sh a X) = ∑ j, (antiholomorphicExponents (X j)).map (· + (-(a j) : ℂ)) := by
  unfold sh
  rw [qPart_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun x _ => ?_
  push_cast; ring
theorem hi_part (X : ι → Multiset (ℤ × ℂ)) (i : ι) (n : ℕ) (R : ℝ) (hn : 2 * R ≤ n) (hR : 0 ≤ R)
    (h : ∀ j, ∀ y ∈ pz (X j) + antiholomorphicExponents (X j), |y.re| < R) :
    (pz (sh (fun j => if j = i then (n : ℤ) else 0) X) + antiholomorphicExponents (sh (fun j => if j = i then (n : ℤ) else 0) X)).filter
      (fun y => R < y.re) = (pz (X i)).map (· + (n : ℂ)) := by
  rw [Multiset.filter_add, pz_sh_eq_sum_map_add, qz_sh_eq_sum_map_add_neg, filter_sum_eq_single _ _ i]
  · simp only [if_true, Int.cast_natCast]
    rw [add_eq_left, Multiset.filter_eq_nil]
    intro y hy
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hj
    have b := abs_lt.1 (h j x (Multiset.mem_add.2 (.inr hx)))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases e : j = i
    · simp only [e, if_true, Int.cast_natCast, add_re, neg_re, natCast_re, not_lt]
      have b' := abs_lt.1 (h i x (Multiset.mem_add.2 (.inr (e ▸ hx))))
      linarith
    · simp only [if_neg e, Int.cast_zero, add_re, neg_re, zero_re, not_lt]
      linarith
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have b := abs_lt.1 (h i x (Multiset.mem_add.2 (.inl hx)))
    simp only [if_true, Int.cast_natCast, add_re, natCast_re]
    linarith
  · intro j e y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have b := abs_lt.1 (h j x (Multiset.mem_add.2 (.inl hx)))
    simp only [if_neg e, Int.cast_zero, add_re, zero_re, not_lt]
    linarith
theorem lo_part (X : ι → Multiset (ℤ × ℂ)) (i : ι) (n : ℕ) (R : ℝ) (hn : 2 * R ≤ n) (hR : 0 ≤ R)
    (h : ∀ j, ∀ y ∈ pz (X j) + antiholomorphicExponents (X j), |y.re| < R) :
    (pz (sh (fun j => if j = i then (n : ℤ) else 0) X) + antiholomorphicExponents (sh (fun j => if j = i then (n : ℤ) else 0) X)).filter
      (fun y => y.re < -R) = (antiholomorphicExponents (X i)).map (· + (-(n : ℂ))) := by
  rw [Multiset.filter_add, pz_sh_eq_sum_map_add, qz_sh_eq_sum_map_add_neg, filter_sum_eq_single (fun j => (antiholomorphicExponents (X j)).map _) _ i]
  · simp only [if_true, Int.cast_natCast]
    rw [add_eq_right, Multiset.filter_eq_nil]
    intro y hy
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hj
    have b := abs_lt.1 (h j x (Multiset.mem_add.2 (.inl hx)))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases e : j = i
    · simp only [e, if_true, Int.cast_natCast, add_re, natCast_re, not_lt]
      have b' := abs_lt.1 (h i x (Multiset.mem_add.2 (.inl (e ▸ hx))))
      linarith
    · simp only [if_neg e, Int.cast_zero, add_re, zero_re, not_lt]
      linarith
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have b := abs_lt.1 (h i x (Multiset.mem_add.2 (.inr hx)))
    simp only [if_true, Int.cast_natCast, add_re, neg_re, natCast_re]
    linarith
  · intro j e y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have b := abs_lt.1 (h j x (Multiset.mem_add.2 (.inr hx)))
    simp only [if_neg e, Int.cast_zero, add_re, neg_re, zero_re, not_lt]
    linarith
theorem pz_eq_and_qz_eq_of_weight_twists (X Y : ι → Multiset (ℤ × ℂ)) (H : ∀ a : ι → ℤ, pz (sh a X) + antiholomorphicExponents (sh a X) = pz (sh a Y) + antiholomorphicExponents (sh a Y)) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  obtain ⟨R, hR1, hR⟩ := ex_bd2 (fun j => pz (X j) + antiholomorphicExponents (X j) + (pz (Y j) + antiholomorphicExponents (Y j))) (fun y => |y.re|)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * R)
  have hX : ∀ j, ∀ y ∈ pz (X j) + antiholomorphicExponents (X j), |y.re| < R := fun j y hy => hR j y (Multiset.mem_add.2 (.inl hy))
  have hY : ∀ j, ∀ y ∈ pz (Y j) + antiholomorphicExponents (Y j), |y.re| < R := fun j y hy => hR j y (Multiset.mem_add.2 (.inr hy))
  have e := H fun j => if j = i then (n : ℤ) else 0
  have e1 := congrArg (Multiset.filter fun y => R < y.re) e
  have e2 := congrArg (Multiset.filter fun y => y.re < -R) e
  rw [hi_part X i n R hn (by linarith) hX, hi_part Y i n R hn (by linarith) hY] at e1
  rw [lo_part X i n R hn (by linarith) hX, lo_part Y i n R hn (by linarith) hY] at e2
  exact ⟨map_add_inj _ e1, map_add_inj _ e2⟩
theorem eq_of_sum_map_imaginary_shift_eq (M N : ι → Multiset ℂ) (D : Set (ι → ℝ)) (hD : Dense D)
    (H : ∀ t ∈ D, ∑ j, (M j).map (· + (t j : ℂ) * I) = ∑ j, (N j).map (· + (t j : ℂ) * I)) (i : ι) : M i = N i := by
  obtain ⟨R, hR1, hR⟩ := ex_bd2 (fun j => M j + N j) (fun y => |y.im|)
  let g : ι → ℝ := fun j => if j = i then 4 * R else 0
  obtain ⟨t, ht, hU⟩ := hD.exists_mem_open (Metric.isOpen_ball (x := g) (ε := 1)) ⟨g, Metric.mem_ball_self one_pos⟩
  have hb : ∀ j, |t j - g j| < 1 := fun j => by
    have := (dist_le_pi_dist t g j).trans_lt (Metric.mem_ball.1 hU)
    rwa [Real.dist_eq] at this
  have key : ∀ Z : ι → Multiset ℂ, (∀ j, ∀ y ∈ Z j, |y.im| < R) →
      (∑ j, (Z j).map (· + (t j : ℂ) * I)).filter (fun y => 2 * R < y.im) = (Z i).map (· + (t i : ℂ) * I) := fun Z hZ => by
    refine filter_sum_eq_single _ _ i (fun y hy => ?_) fun j e y hy => ?_
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have b := abs_lt.1 (hZ i x hx)
      have c := abs_lt.1 (hb i)
      simp only [g, if_true] at c
      simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero]
      linarith
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have b := abs_lt.1 (hZ j x hx)
      have c := abs_lt.1 (hb j)
      simp only [g, if_neg e, sub_zero] at c
      simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero, not_lt]
      linarith
  have e := congrArg (Multiset.filter fun y => 2 * R < y.im) (H t ht)
  rw [key M fun j y hy => hR j y (Multiset.mem_add.2 (.inl hy)), key N fun j y hy => hR j y (Multiset.mem_add.2 (.inr hy))] at e
  exact map_add_inj _ e
end UnitaryWhittaker.GammaQuotientDivisor
