import Gln.ForMathlib.Complex.Uniformization.HyperbolicArea
import Gln.ForMathlib.Modular.HeckeExpander
import Gln.ForMathlib.Modular.Functions.Basic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularGroup MeasureTheory Metric Real Finset LaurentSeries
open scoped MatrixGroups Manifold NNReal ENNReal Pointwise

namespace Modular

variable {p : ℕ} [Fact p.Prime]

noncomputable def heckePoint (x : ZMod p) : ℍ :=
  ⟨(x.val + .I) / p, by simp [NeZero.pos, -ZMod.natCast_val]⟩

theorem exists_smul_heckePoint_eq {x : ZMod p} (hx : x ≠ 0) : ∃ γ : SL(2, ℤ),
    γ • heckePoint (-x) = heckePoint x⁻¹ ∧
      (γ : SL(2, ZMod p)) 1 0 = 0 ∧ (γ : SL(2, ZMod p)) 1 1 = x := by
  set y := (-x).val with hy
  set y' := x⁻¹.val with hy'
  obtain ⟨b, hb⟩ : (p : ℤ) ∣ y * y' + 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp [y, y', hx])
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), γ.1 = !![(y' : ℤ), -b; p, -y] := ⟨⟨_, by simp; linarith⟩, rfl⟩
  refine ⟨γ, UpperHalfPlane.ext ?_, by simp [hγ, y]⟩
  calc _ = (y' * ((y + .I) / p) + -b : ℂ) / .I := by
        simp [coe_specialLinearGroup_apply, hγ, heckePoint, ← hy, mul_div_cancel₀, NeZero.ne,
          -sl_moeb, -ZMod.natCast_val]
    _ = (y' + .I) / p := by
        grind [Complex.I_sq, NeZero.ne (p : ℂ), (mod_cast hb : (y * y' + 1 : ℂ) = p * b)]

theorem pairwise_disjoint_ball_heckePoint : Pairwise fun x y : ZMod p ↦
    Disjoint (ball (heckePoint x) (log (3 / 2))) (ball (heckePoint y) (log (3 / 2))) := by
  refine fun x y ne ↦ ball_disjoint_ball ?_
  have one_le : 1 ≤ ‖(x.val - y.val : ℂ)‖ :=
    mod_cast Int.one_le_abs (z := x.val - y.val) (by grind [(ZMod.val_injective p).ne ne])
  have sinh_eq : sinh (dist (heckePoint x) (heckePoint y) / 2) = ‖(x.val - y.val : ℂ)‖ / 2 := by
    simp [sinh_half_dist, heckePoint, dist_eq_norm, ← sub_div, field, -ZMod.natCast_val]
  rw [← mul_two, ← le_div_iff₀ two_pos, ← sinh_le_sinh, sinh_eq, sinh_log (by norm_num)]
  linarith

section Disc

variable {u : ℍ} (re_le : |u.re| ≤ 1 / 2) (im_eq : u.im = 1 / 2) {V : Set ℍ}
include re_le im_eq

theorem ball_subset_ball_log_div_im {z : ℍ} (re_z : |z.re| ≤ 1) (im_z : z.im ≤ 1) :
    ball z (log (3 / 2)) ⊆ ball u (log (11 / z.im)) := by
  set r := dist z u
  have cosh_le : cosh r ≤ 7 / 2 / z.im :=
    calc _ = (|z.re - u.re| ^ 2 + z.im ^ 2 + 1 / 4) / z.im := by
          rw [cosh_dist', im_eq, sq_abs]
          ring
      _ ≤ ((1 + 1 / 2) ^ 2 + 1 ^ 2 + 1 / 4) / z.im := by
          gcongr
          grw [abs_sub, re_le, re_z]
      _ = _ := by norm_num
  refine ball_subset_ball' ((le_log_iff_exp_le (by positivity)).2 ?_)
  rw [exp_add, exp_log (by norm_num)]
  grind [cosh_eq r, exp_pos (-r), exp_pos r]

theorem sum_volume_ball_heckePoint_diff_le :
    ∑ x : ZMod p, volume (ball (heckePoint x) (log (3 / 2)) \ V) ≤
      volume (ball u (log (11 * p)) \ V) := by
  have subset (x : ZMod p) : ball (heckePoint x) (log (3 / 2)) ⊆ ball u (log (11 * p)) := by
    simpa [heckePoint, abs_div, div_le_one, inv_le_one₀, NeZero.pos, NeZero.one_le, x.val_le,
      -ZMod.natCast_val] using ball_subset_ball_log_div_im re_le im_eq (z := heckePoint x)
  simp only [Set.sdiff_eq, ← Measure.restrict_apply measurableSet_ball]
  grw [← measure_biUnion_finset (pairwise_disjoint_ball_heckePoint.set_pairwise _)
    fun _ _ ↦ measurableSet_ball, Set.iUnion₂_subset fun x _ ↦ subset x]

theorem smul_mem_pow_eq_univ
    (small : ∀ m ∈ Icc 1 p, 100 * volume (ball u (log (11 * m)) \ V) ≤ m) :
    ((↑) '' {γ : SL(2, ℤ) | ∃ w ∈ V, γ • w ∈ V} : Set SL(2, ZMod p)) ^ 60 = Set.univ := by
  classical
  set A : Set SL(2, ZMod p) := (↑) '' {γ : SL(2, ℤ) | ∃ w ∈ V, γ • w ∈ V}
  have inv_mem : ∀ b ∈ A, b⁻¹ ∈ A := by
    rintro _ ⟨γ, ⟨w, w_mem, smul_mem⟩, rfl⟩
    exact ⟨γ⁻¹, ⟨γ • w, smul_mem, by rwa [inv_smul_smul]⟩, map_inv _ γ⟩
  let missed (z : ℍ) := volume (ball z (log (3 / 2)) \ V)
  have large {γ : SL(2, ℤ)} (hγ : ↑γ ∉ A) (z) : 1 ≤ 5 * (missed z + missed (γ • z)) := by
    grw [one_le_five_mul_volume_ball z, volume_ball_le_add_of_forall_smul_notMem (g := γ)
      fun w hw mem ↦ hγ ⟨γ, ⟨w, hw, mem⟩, rfl⟩]
    rfl
  have missed_le {z : ℍ} (re_z : |z.re| ≤ 1) (im_z : z.im = 1) : 100 * missed z ≤ 1 := by
    unfold missed
    grw [ball_subset_ball_log_div_im re_le im_eq re_z im_z.le]
    simpa [im_z] using small 1 (left_mem_Icc.2 NeZero.one_le)
  have at_I : 100 * missed I ≤ 1 := missed_le (by simp) rfl
  have mem (γ : SL(2, ℤ)) (hγ : 100 * missed (γ • I) ≤ 1) : ↑γ ∈ A := by
    by_contra notMem
    have : (100 : ℝ≥0∞) * 1 ≤ 5 * (1 + 1) := by
      grw [large notMem I, mul_left_comm, mul_add, at_I, hγ]
    norm_num at this
  have one_mem : 1 ∈ A := by simpa using mem 1 (by simpa)
  have S_mem : ↑S ∈ A := mem S (by rwa [ModularGroup.stabilizer_I.2 (by simp)])
  have T_mem : shift 1 ∈ A := by
    convert mem T (missed_le (by simp [re_T_smul, -sl_moeb]) (im_T_smul _))
    simp [Matrix.SpecialLinearGroup.ext_iff, Matrix.SpecialLinearGroup.transvection_coe, coe_T]
  let B : Finset (ZMod p) := {x | x ≠ 0 ∧ ¬∃ b ∈ A, b 1 0 = 0 ∧ b 1 1 = x}
  have large_of_mem (x) (hx : x ∈ B) :
      1 ≤ 5 * (missed (heckePoint (-x)) + missed (heckePoint x⁻¹)) := by
    obtain ⟨-, ne, none⟩ := mem_filter.1 hx
    obtain ⟨γ, smul_eq, row⟩ := exists_smul_heckePoint_eq ne
    exact smul_eq ▸ large (fun mem ↦ none ⟨γ, mem, row⟩) _
  have few : (10 * #B : ℝ≥0∞) ≤ p :=
    calc _ ≤ 10 * ∑ x : ZMod p, 5 * (missed (heckePoint (-x)) + missed (heckePoint x⁻¹)) := by
          grw [← sum_le_sum_of_subset B.subset_univ, ← card_nsmul_le_sum _ _ _ large_of_mem,
            nsmul_one]
      _ = 100 * ∑ x : ZMod p, missed (heckePoint x) := by
          rw [← mul_sum, sum_add_distrib,
            neg_involutive.bijective.sum_comp (missed <| heckePoint ·),
            inv_involutive.bijective.sum_comp (missed <| heckePoint ·)]
          ring
      _ ≤ p := by
          grw [sum_volume_ball_heckePoint_diff_le re_le im_eq,
            small p (right_mem_Icc.2 NeZero.one_le)]
  have card_le : 10 * #B ≤ p := mod_cast few
  have card_lt : 2 * #B + 1 < p := by grind [(Fact.out : p.Prime).two_le]
  exact pow_sixty_eq_univ_of_triangular S_mem (by simp [coe_S]) one_mem inv_mem T_mem card_lt
    fun x ne notMem ↦ by_contra fun none ↦ notMem (mem_filter.2 ⟨mem_univ x, ne, none⟩)

end Disc

variable {k : ℕ} {φ : SL(2, ZMod p) → QSeriesFunction p} (hφ : φ ∈ forms p SL(2, ZMod p) k)
  (no_pole : ∀ g, PoleOrderLE 0 (φ g).series)
include hφ no_pole

theorem exists_isMax_norm_of_mem_forms : ∃ g, ∃ u : ℍ, |u.re| ≤ 1 / 2 ∧ u.im = 1 / 2 ∧
    ∀ h (w : ℍ), 1 / 2 ≤ w.im → ‖φ h w‖ ≤ ‖φ g u‖ := by
  have maximum (g) : ∃ u : ℍ, u.im = 1 / 2 ∧ ∀ w : ℍ, 1 / 2 ≤ w.im → ‖φ g w‖ ≤ ‖φ g u‖ :=
    (φ g).hasQExpansion.exists_norm_le (no_pole g) ⟨⟨0, 1 / 2⟩, one_half_pos⟩
  choose u im_eq le using maximum
  obtain ⟨g, largest⟩ := Finite.exists_max fun g ↦ ‖φ g (u g)‖
  let δ := T ^ (-round (u g).re)
  have denom_eq : denom δ (u g) = 1 := by simp [δ, denom_apply, coe_T_zpow, -zpow_neg, -map_zpow]
  refine ⟨δ * g, δ • u g, ?_, (im_T_zpow_smul ..).trans (im_eq g), fun h w hw ↦ ?_⟩
  · simpa only [δ, re_T_zpow_smul, Int.cast_neg] using! abs_sub_round _
  · rw [← smul_eq_mul _ g, hφ δ g (u g), denom_eq]
    simpa using (le h w hw).trans (largest h)

variable (hk : 0 < k)
include hk

theorem two_sheets_large_pow_eq_univ (h) {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    {γ | ∃ g, ∃ w : ℍ, 1 / 2 ≤ w.im ∧
      (22 * p : ℝ)⁻¹ ^ (8800 * k) * ‖φ h z‖ ≤ min ‖φ g w‖ ‖φ (g * γ) w‖} ^ 60 = Set.univ := by
  obtain ⟨g, u, re_le, im_eq, largest⟩ := exists_isMax_norm_of_mem_forms hφ no_pole
  have one_le : (1 : ℝ) ≤ p := mod_cast NeZero.one_le
  set y := (22 * p : ℝ)⁻¹
  let θ := y ^ (2 * k)
  let V := {w : ℍ | ∀ δ : SL(2, ℤ), y ^ (8800 * k) * ‖φ g u‖ ≤ ‖φ (δ * g) (δ • w)‖}
  have y_lt : y < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have θ_pos : 0 < θ := by positivity
  have θ_lt : θ < 1 := pow_lt_one₀ (by positivity) y_lt (by positivity)
  have law (δ : SL(2, ℤ)) {w : ℍ} (hw : y ≤ w.im) : θ * ‖φ g w‖ ≤ ‖φ (δ * g) (δ • w)‖ := by
    have le_denom : y ≤ ‖denom δ w‖ := le_norm_intCast_mul_add (denom_ne_zero δ w) y_lt.le hw
    grw [← smul_eq_mul _ g, hφ δ g w, norm_mul, zpow_natCast, ← pow_mul, norm_pow, ← le_denom]
  refine pow_eq_univ_of_conj_mem (smul_mem_pow_eq_univ (V := V) re_le im_eq fun m hm ↦ ?_) g ?_
  ·
    obtain ⟨m_pos, le_p⟩ := mem_Icc.1 hm
    set U := ball u (log (11 * m))
    have high {w} (hw : w ∈ U) : y ≤ w.im :=
      calc y ≤ (22 * m : ℝ)⁻¹ := by grw [le_p]
        _ = u.im / exp (log (11 * m)) := by rw [exp_log (by positivity), im_eq]; ring
        _ ≤ u.im / exp (dist u w) := by grw [mem_ball'.1 hw]
        _ ≤ w.im := im_div_exp_dist_le u w
    have upper (w) (hw : w ∈ U) : ‖φ g w‖ ≤ ‖φ g u‖ / θ := by
      obtain ⟨δ, hδ⟩ := exists_one_half_le_im_smul w
      exact (le_div_iff₀' θ_pos).2 ((law δ (high hw)).trans (largest _ _ hδ))
    have share : (4400 : ℕ) * volume (U \ V) ≤ volume U := by
      refine mul_volume_le_of_norm_lt (φ g).mdifferentiable θ_pos θ_lt upper
        (mul_div_cancel₀ _ θ_pos.ne').le Set.sdiff_subset fun w hw ↦ ?_
      rw [← mul_div_assoc, lt_div_iff₀' θ_pos, ← pow_mul, mul_right_comm 2]
      obtain ⟨δ, lt⟩ := not_forall.1 hw.2
      exact (law δ (high hw.1)).trans_lt (not_le.1 lt)
    have area : volume U ≤ 44 * m := by
      grw [volume_ball_le, exp_log (by positivity)]
      norm_num [← mul_assoc]
    rw [← ENNReal.mul_le_mul_iff_right (a := 44) (by simp) (by simp)]
    grw [← area, ← share]
    exact le_of_eq (by ring)
  rintro _ ⟨γ, ⟨w, w_mem, smul_mem⟩, rfl⟩
  obtain ⟨δ, hδ⟩ := exists_one_half_le_im_smul (γ • w)
  refine ⟨δ * g, δ • γ • w, hδ, ?_⟩
  grw [largest h z hz]
  exact le_min (smul_mem δ)
    (by simpa only [map_mul, mul_smul, mul_assoc, mul_inv_cancel_left] using w_mem (δ * γ))

theorem exists_pow_le_prod_norm {r : ℕ} (hr : 144000 * log p ≤ r) (g) {z : ℍ}
    (hz : 1 / 2 ≤ z.im) : ∃ w : ℍ, 1 / 2 ≤ w.im ∧
      (((22 * p : ℝ)⁻¹ ^ (8800 * k)) ^ (2 * r) * ‖φ g z‖) ^ Fintype.card SL(2, ZMod p) ≤
        ∏ h, ‖φ h w‖ := by
  let ν (x : SL(2, ZMod p) × {w : ℍ // 1 / 2 ≤ w.im}) (h) := ‖φ (x.1 * h) x.2‖₊
  let ε : ℝ≥0 := (22 * p : ℝ≥0)⁻¹ ^ (8800 * k)
  obtain ⟨g₀, u, -, im_eq, largest⟩ := exists_isMax_norm_of_mem_forms hφ no_pole
  have doubling (e : SL(2, ZMod p) → ℕ) (he : 0 < ∑ h, e h) (x) :
      {γ | ∃ x', ε ^ (∑ h, e h) * ∏ h, ν x h ^ e h ≤
        min (∏ h, ν x' h ^ e h) (∏ h, ν x' (γ * h) ^ e h)} ^ 60 = Set.univ := by
    obtain ⟨δ, z, hz⟩ := x
    let F := ∏ h, (fun g ↦ φ (g * h)) ^ e h
    have translate (h) : (fun g ↦ φ (g * h)) ∈ forms p SL(2, ZMod p) k := fun γ g ↦ by
      simpa only [smul_eq_mul, mul_assoc] using hφ γ (g * h)
    have form : F ∈ forms p SL(2, ZMod p) (k * ∑ h, e h : ℕ) := by
      simpa [mul_sum, mul_comm] using
        SetLike.prod_pow_mem_graded (forms p SL(2, ZMod p)) _ _ (F := univ) e fun h _ ↦ translate h
    have F_no_pole (g) : PoleOrderLE 0 (F g).series := by
      simpa [F] using PoleOrderLE.prod (s := univ) fun h _ ↦ (no_pole (g * h)).pow (e h)
    have loss_eq : (22 * p : ℝ)⁻¹ ^ (8800 * (k * ∑ h, e h)) = ε ^ ∑ h, e h := by
      rw [← mul_assoc, pow_mul]
      rfl
    have doubled := two_sheets_large_pow_eq_univ form F_no_pole (by positivity) δ hz
    rw [loss_eq] at doubled
    simpa [← NNReal.coe_le_coe, F, ν, mul_assoc, -le_inf_iff] using doubled
  have le_max (x h) : ν x h ≤ ν (1, ⟨u, im_eq.ge⟩) g₀ := by
    obtain ⟨δ, w, hw⟩ := x
    simpa only [ν, one_mul] using! largest (δ * h) w hw
  have enough : 2 * (2 * 60) ^ 2 * log (2 * Fintype.card SL(2, ZMod p)) ≤ r := by
    linarith [log_two_mul_card_le (p := p)]
  set n := Fintype.card SL(2, ZMod p)
  obtain ⟨⟨δ, w, hw⟩, mean⟩ : ∃ x, ∀ x' g, (ε ^ (2 * r) * ν x' g) ^ n ≤ ∏ h, ν x h :=
    exists_pow_le_prod_of_pow_eq_univ (by norm_num) le_max doubling enough
  refine ⟨w, hw, ?_⟩
  calc _ = (ε ^ (2 * r) * ν (1, ⟨z, hz⟩) g : ℝ) ^ n := by
        simp [ε, ν, -_root_.mul_inv_rev, -inv_pow]
    _ ≤ ∏ h, (ν (δ, ⟨w, hw⟩) h : ℝ) := mod_cast mean _ g
    _ = ∏ h, ‖φ h w‖ := (Group.mulLeft_bijective δ).prod_comp fun h ↦ ‖φ h w‖

theorem norm_le_exp_of_prod_norm_le {B : ℝ}
    (prod_le : ∀ z : ℍ, 1 / 2 ≤ z.im → ∏ g, ‖φ g z‖ ≤ exp B ^ Fintype.card SL(2, ZMod p))
    (g : SL(2, ZMod p)) {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖φ g z‖ ≤ exp (B + k * (10 ^ 12 * (1 + log p) ^ 2)) := by
  have p_pos := NeZero.pos p
  let ε := (22 * p : ℝ)⁻¹ ^ (8800 * k)
  let r := ⌈144000 * log p⌉₊
  obtain ⟨w, hw, mean⟩ := exists_pow_le_prod_norm hφ no_pole hk (r := r) (Nat.le_ceil _) g hz
  let loss := 2 * r * (8800 * log (22 * p))
  have loss_le : loss ≤ 10 ^ 12 * (1 + log p) ^ 2 := by
    unfold loss r
    grw [log_mul (by simp) (by positivity), log_le_self (x := 22) (by simp),
      Nat.ceil_lt_add_one (by positivity)]
    linarith [log_natCast_nonneg p, sq_nonneg (log p)]
  calc _ ≤ exp B / ε ^ (2 * r) := (le_div_iff₀' (by positivity)).2 <|
        le_of_pow_le_pow_left₀ Fintype.card_ne_zero (exp_nonneg _) (mean.trans (prod_le w hw))
    _ = exp (B + k * loss) := by
        rw [← exp_log (x := ε) (by positivity)]
        push_cast [ε, loss, log_pow, log_inv, ← exp_nat_mul, ← exp_sub]
        ring_nf
    _ ≤ _ := by grw [loss_le]

end Modular
