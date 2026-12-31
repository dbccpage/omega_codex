import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreClasses.DensityAtSeven
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.ThetaClass

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
theorem n_fac (i : ℕ) : ‖((i + 2).factorial : ℂ_[7])‖⁻¹ * 7⁻¹ ^ i ≤ (1 / 2) ^ i := by
  obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (i + 2).factorial_ne_zero 7 (by norm_num)
  have l : v ≤ padicValNat 7 (i + 2).factorial := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1 ⟨m, e⟩
  have := sub_one_mul_padicValNat_factorial (p := 7) (i + 2)
  obtain ⟨r, rfl⟩ : ∃ r, i = 2 * v + r := ⟨i - 2 * v, by omega⟩
  rw [e]; push_cast
  rw [norm_mul, norm_pow, n_nat hm, n_seven, mul_one, pow_add, pow_add, pow_mul, pow_mul, ← inv_pow, ← mul_assoc, ← mul_pow]
  gcongr <;> norm_num
theorem n_J (J : TransportMatrixLemma) {y x : ℂ_[7]} (g : Gd y) (h : ‖x - y‖ ≤ 7⁻¹) (a b) :
    ‖TransportMatrix₃ y x a b - (1 : M2 ℂ_[7]) a b - (cf y 1).2 a b * (x - y)‖ ≤ ‖x - y‖ * 7⁻¹ * 2 := by
  have B : ∀ i, ‖(cf y (i + 2)).2 a b * (x - y) ^ (i + 2)‖ ≤ ‖x - y‖ * 7⁻¹ * (1 / 2) ^ i := fun i => by
    have q := ((J 7 y (by norm_num) g).1 (i + 2) a b).2
    rw [norm_mul, ← le_div_iff₀' (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))), one_div] at q
    rw [norm_mul, norm_pow]
    calc _ = ‖x - y‖ * ‖x - y‖ * (‖(cf y (i + 2)).2 a b‖ * ‖x - y‖ ^ i) := by ring
      _ ≤ ‖x - y‖ * 7⁻¹ * (‖((i + 2).factorial : ℂ_[7])‖⁻¹ * 7⁻¹ ^ i) := by gcongr
      _ ≤ _ := by gcongr; exact n_fac i
  have G := hasSum_geometric_two.mul_left (‖x - y‖ * 7⁻¹)
  have S : Summable fun i => (cf y i).2 a b * (x - y) ^ i := (summable_nat_add_iff 2).1 (.of_norm_bounded G.summable B)
  convert tsum_of_norm_bounded G B using 2
  have := S.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one] at this
  exact sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add'.2 (this.symm.trans (add_assoc _ _ _)))
theorem n_two : ‖(2 : ℂ_[7])‖ = 1 := by simpa using n_nat (p := 7) (n := 2) (by norm_num)
theorem n_three : ‖(3 : ℂ_[7])‖ = 1 := by simpa using n_nat (p := 7) (n := 3) (by norm_num)
theorem n_skew (J : TransportMatrixLemma) {y μ κ ν : ℂ_[7]} (h : ‖-1 - y‖ ≤ 7⁻¹) (h0 : -1 - y ≠ 0) (hμ : ‖μ‖ = 1) (hκ : ‖κ‖ = 1) (hν : μ * ν = 3) (h4 : ‖μ ^ 4 - 9‖ = 1) :
    Skew (TransportMatrix₃ y (-1) * !![μ, 0; κ, ν]) := by
  have l : ‖-(-1 - y)‖ < 1 := by rw [norm_neg]; linarith
  have g : Gd y := ⟨by convert n_unit (x := -1) (by simp) l using 2; ring, by convert n_unit (x := -2) (by simp [n_two]) l using 2; ring⟩
  have p := norm_pos_iff.2 h0
  have n1 : ‖ν‖ = 1 := by simpa [hμ, n_three] using congrArg norm hν
  have A : ∀ a b, ‖TransportMatrix₃ y (-1) a b - (1 : M2 ℂ_[7]) a b‖ ≤ 7⁻¹ := fun a b => by
    have c : ‖(cf y 1).2 a b‖ ≤ 1 := by simpa using ((J 7 y (by norm_num) g).1 1 a b).2
    convert n_le ((n_J J g h a b).trans (by linarith)) ((n_mul_le c).trans h) using 2; ring
  have Z : TransportMatrix₃ y (-1) 0 1 ≠ 0 := fun z => by
    have := n_J J g h 0 1
    rw [z, show (cf y 1).2 0 1 = -(2 * y * (y - 1))⁻¹ by simp [cf], show (1 : M2 ℂ_[7]) 0 1 = 0 from rfl, sub_self, zero_sub, norm_neg, norm_mul, norm_neg, norm_inv,
      norm_mul, norm_mul, g.1, g.2, n_two] at this
    linarith
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, TransportMatrix₃ y (-1) = !![1 + a, b; c, 1 + d] := ⟨TransportMatrix₃ y (-1) 0 0 - 1, _, _, TransportMatrix₃ y (-1) 1 1 - 1, by
    rw [add_sub_cancel, add_sub_cancel]; exact eta_fin_two _⟩
  rw [e] at A Z ⊢
  have ha : ‖a‖ ≤ 7⁻¹ := by simpa using A 0 0
  have hb : ‖b‖ ≤ 7⁻¹ := by simpa using A 0 1
  have hc : ‖c‖ ≤ 7⁻¹ := by simpa using A 1 0
  have hd : ‖d‖ ≤ 7⁻¹ := by simpa using A 1 1
  have s : ∀ {u v : ℂ_[7]}, ‖u‖ ≤ 7⁻¹ → v ∈ nO 7 → ‖u * v‖ < 1 := fun a b => ((n_mul_le b).trans a).trans_lt (by norm_num)
  have o : ∀ {u : ℂ_[7]}, ‖u‖ ≤ 7⁻¹ → u ∈ nO 7 := fun a => a.trans (by norm_num)
  have m1 : μ ∈ nO 7 := hμ.le
  have m2 : κ ∈ nO 7 := hκ.le
  have m3 : ν ∈ nO 7 := n1.le
  have oa := o ha
  have ob := o hb
  have od := o hd
  have w : ‖μ ^ 2 - ν ^ 2‖ = 1 := by
    rw [show μ ^ 4 - 9 = (μ ^ 2 - ν ^ 2) * μ ^ 2 by linear_combination (μ * ν + 3) * hν] at h4; simpa [hμ] using h4
  rw [mul_fin_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert n_unit hμ (n_lt (s ha m1) (s hb m2)) using 2; simp; ring
  · convert n_unit n1 (s hd m3) using 2; simp; ring
  · convert n_unit hκ (n_lt (s hc m1) (s hd m2)) using 2; simp; ring
  · convert n_unit w (n_lt (n_lt (s ha (v := (2 + a) * μ ^ 2) ?_) (s hb (v := κ * (2 * (1 + a) * μ + b * κ)) ?_)) (s hd (v := -((2 + d) * ν ^ 2)) ?_)) using 2
    · simp; ring
    all_goals nmem
  · simpa using And.intro (show b ≠ 0 from Z) (norm_pos_iff.1 (n1 ▸ one_pos))
  · simpa [n1] using hb
theorem n_x {x : ℂ_[7]} (h : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0) : ‖x‖ = 1 ∧ ‖3 * x ^ 2 + 1‖ = 1 ∧ ∃ ε : ℂ_[7], (ε = 1 ∨ ε = -1) ∧
    ‖3 * x ^ 2 + 3 * ε * x - 5‖ ≤ 7⁻¹ ∧ 3 * x ^ 2 + 3 * ε * x - 5 ≠ 0 := by
  have m : x ∈ nO 7 := not_lt.1 fun l => by
    have a : ‖3 * x ^ 4‖ = ‖x‖ ^ 4 := by simp [n_three]
    have b : ‖x ^ 2 * 6 + 1‖ < ‖x‖ ^ 4 := n_lt ((n_mul_le (ofNat_mem _ 6)).trans_lt (norm_pow x 2 ▸ pow_lt_pow_right₀ l (by norm_num)))
      (norm_one (α := ℂ_[7]) ▸ one_lt_pow₀ l (by norm_num))
    rw [← a, show x ^ 2 * 6 + 1 = 3 * x ^ 4 by linear_combination -h] at b; exact b.false
  have I : ∀ a b c : ℤ, a * x ^ 2 + b * x + c ∈ nO 7 := fun a b c => by nmem
  have u : ‖x‖ = 1 := n_of m (mul_mem m (I 3 0 (-6))) (by rw [← norm_one (α := ℂ_[7])]; congr 1; push_cast; linear_combination h)
  have e : (3 * x ^ 2 + 3 * 1 * x - 5) * (3 * x ^ 2 + 3 * -1 * x - 5) = 7 * ((-3 : ℤ) * x ^ 2 + (0 : ℤ) * x + (4 : ℤ)) := by push_cast; linear_combination 3 * h
  have n := (n_mul_le (x := 7) (I (-3) 0 4)).trans n_seven.le
  rw [← e, norm_mul] at n
  have z : (3 * x ^ 2 + 3 * 1 * x - 5) * (3 * x ^ 2 + 3 * -1 * x - 5) ≠ 0 := fun z => by
    rw [e] at z; push_cast at z
    have : (77 : ℂ_[7]) = 0 := by linear_combination -21 * h - (3 * x ^ 2 - 2) * z
    norm_num at this
  refine ⟨u, by
    simpa using n_of (I 3 0 1) (I (-3) 0 7) (by rw [← n_nat (p := 7) (n := 4) (by norm_num)]; congr 1; push_cast; linear_combination -3 * h), ?_⟩
  by_cases c : ‖3 * x ^ 2 + 3 * 1 * x - 5‖ < 1
  · have : ‖3 * x ^ 2 + 3 * -1 * x - 5‖ = 1 := by convert n_unit (x := -(2 * 3 * x)) (by simp [u, n_two, n_three]) c using 2; ring
    exact ⟨1, .inl rfl, by rwa [this, mul_one] at n, left_ne_zero_of_mul z⟩
  · exact ⟨-1, .inr rfl, (le_mul_of_one_le_left (norm_nonneg _) (not_lt.1 c)).trans n, right_ne_zero_of_mul z⟩
theorem velu_image_roots_order_three {g π t' μ κ w} (V : Vel g π 1 z₀ (-1) t' μ κ w) {x : ℂ} (e1 : w 0 1 ^ 2 = x * w 0 0 ^ 2) (e2 : w 0 2 ^ 2 = (x - 1) * w 0 0 ^ 2)
    (e3 : w 0 3 ^ 2 = (x + 1) * w 0 0 ^ 2) : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 ∧ μ ^ 2 * rt t' (π 1) + κ * μ = -6 * x ^ 3 + 12 * x ∧
    μ ^ 2 * rt t' (π 2) + κ * μ = 3 * x ^ 3 + 3 * x ^ 2 - 3 * x ∧ μ ^ 2 * rt t' (π 3) + κ * μ = 3 * x ^ 3 - 3 * x ^ 2 - 3 * x := by
  have n := fun i => pow_ne_zero 2 (V.ne 0 one_pos i)
  have n0 := n 0
  have n1 := left_ne_zero_of_mul (e1 ▸ n 1)
  have n2 := left_ne_zero_of_mul (e2 ▸ n 2)
  have n3 := left_ne_zero_of_mul (e3 ▸ n 3)
  have s1 : -μ ^ 2 * rt t' (π 1) = κ * μ - 0 + 2 * ((0 * w 0 1 ^ 2 + - -1 * w 0 0 ^ 2) / w 0 1 ^ 2) := (V.sum 1 (by decide)).trans (by rw [Finset.sum_range_one]; rfl)
  have s2 : -μ ^ 2 * rt t' (π 2) = κ * μ - 1 + 2 * ((-1 * w 0 1 ^ 2 + -1 * w 0 0 ^ 2) / w 0 2 ^ 2) := (V.sum 2 (by decide)).trans (by rw [Finset.sum_range_one]; rfl)
  have s3 : -μ ^ 2 * rt t' (π 3) = κ * μ - -1 + 2 * ((- -1 * w 0 1 ^ 2 + -1 * w 0 0 ^ 2) / w 0 3 ^ 2) := (V.sum 3 (by decide)).trans (by rw [Finset.sum_range_one]; rfl)
  have q : μ ^ 2 * (rt t' (π 2) - rt t' (π 1)) * (w 0 1 * w 0 2) ^ 4 = (1 - 0) ^ (2 * 1 + 1) * (w 0 3 * w 0 0) ^ 4 := by
    have := V.prd 1 2 3 (by decide); rwa [Finset.prod_range_one, Finset.prod_range_one] at this
  rw [show (w 0 1 * w 0 2) ^ 4 = (w 0 1 ^ 2 * w 0 2 ^ 2) ^ 2 by ring, show (w 0 3 * w 0 0) ^ 4 = (w 0 3 ^ 2 * w 0 0 ^ 2) ^ 2 by ring] at q
  simp only [e1, e2, e3] at s1 s2 s3 q
  generalize w 0 0 ^ 2 = u, rt t' (π 1) = a, rt t' (π 2) = b, rt t' (π 3) = c at *
  have r1 : (μ ^ 2 * a + κ * μ) * x = -2 := by field_simp at s1; linear_combination -s1
  have r2 : (μ ^ 2 * b + κ * μ) * (x - 1) = 3 * x + 1 := by field_simp at s2; linear_combination -s2
  have r3 : (μ ^ 2 * c + κ * μ) * (x + 1) = 1 - 3 * x := by field_simp at s3; linear_combination -s3
  have h : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 := mul_left_cancel₀ (pow_ne_zero 4 n0) (by
    linear_combination q - u ^ 4 * x ^ 2 * (x - 1) * r2 + u ^ 4 * x * (x - 1) ^ 2 * r1)
  exact ⟨h, mul_right_cancel₀ n1 (by linear_combination r1 + 2 * h), mul_right_cancel₀ n2 (by linear_combination r2 - h), mul_right_cancel₀ n3 (by linear_combination r3 - h)⟩
theorem n_end (J : TransportMatrixLemma) {x ε y μ κ ν : ℂ_[7]} (h : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0) (he : ε = 1 ∨ ε = -1) (l : ‖3 * x ^ 2 + 3 * ε * x - 5‖ ≤ 7⁻¹) (l0 : 3 * x ^ 2 + 3 * ε * x - 5 ≠ 0)
    (a1 : μ ^ 2 + κ * μ = -6 * x ^ 3 + 12 * x) (a2 : κ * μ = 3 * x ^ 3 + 3 * ε * x ^ 2 - 3 * x) (a3 : μ ^ 2 * y + κ * μ = 3 * x ^ 3 - 3 * ε * x ^ 2 - 3 * x) (hν : μ * ν = 3) :
    ‖-1 - y‖ < 1 ∧ Skew (TransportMatrix₃ y (-1) * !![μ, 0; κ, ν]) := by
  obtain ⟨u, v, -⟩ := n_x h
  have e1 : ‖ε‖ = 1 := by rcases he with rfl | rfl <;> simp
  have e2 : ε ^ 2 = 1 := by rcases he with rfl | rfl <;> simp
  generalize hP : 3 * x ^ 2 + 3 * ε * x - 5 = P at l l0
  have s : ∀ {v : ℂ_[7]}, v ∈ nO 7 → ‖P * v‖ < 1 := fun b => ((n_mul_le b).trans l).trans_lt (by norm_num)
  have mx : x ∈ nO 7 := u.le
  have me : ε ∈ nO 7 := e1.le
  have mP : P ∈ nO 7 := l.trans (by norm_num)
  have q : μ ^ 2 = 2 * 3 * ε * x ^ 2 + P * -(3 * x) := by linear_combination a1 - a2 - 3 * x * hP
  have m : ‖μ‖ = 1 := by
    have := n_unit (x := 2 * 3 * ε * x ^ 2) (by simp [n_two, n_three, e1, u]) (s (neg_mem (mul_mem (ofNat_mem _ 3) mx)))
    rwa [← q, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
  have k : ‖κ‖ = 1 := by
    have := n_unit (x := 2 * x) (by simp [n_two, u]) (s mx)
    rwa [show 2 * x + P * x = κ * μ by linear_combination -a2 - x * hP, norm_mul, m, mul_one] at this
  have t : ‖-1 - y‖ = ‖P‖ := by
    have : (-1 - y) * μ ^ 2 = 3 * x * P := by linear_combination 2 * a2 - a1 - a3 + 3 * x * hP
    simpa [m, u, n_three] using congrArg norm this
  refine ⟨t ▸ l.trans_lt (by norm_num), n_skew J (t ▸ l) (norm_pos_iff.1 (t ▸ norm_pos_iff.2 l0)) m k hν ?_⟩
  convert n_unit (x := 3 * (3 * x ^ 2 + 1)) (by rw [norm_mul, v, n_three, mul_one]) (n_lt (s (v := 9 * P * x ^ 2 - 36 * ε * x ^ 3) ?_)
    ((n_mul_le (x := 7) (y := 9 * x ^ 2) ?_).trans_lt (by rw [n_seven]; norm_num))) using 2
  · linear_combination (μ ^ 2 + (2 * 3 * ε * x ^ 2 + P * -(3 * x))) * q + 36 * x ^ 4 * e2 + 12 * h
  all_goals nmem
theorem order_three_point_of_moebius_of_velu (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) (J : TransportMatrixLemma) : LegendreFamilyAuxiliaryStatement := fun j m hm => by
  have z : z₀ ∈ Φ₃.T := by simp [thFam, SigFam.raw, z₀]
  obtain ⟨c, -, hc⟩ := exists_raw_Y_eq_mul_sigma thFam 3 3 ((0 + 1 : ℕ) • m) z₀
  have S := thFam.sig z₀ z
  have tI : thT (z₀ 0) = -1 := th_I.1
  have key : ∀ π : Equiv.Perm (Fin 4), π 0 = 0 → ∃ g, Ker 3 g m ∧ _ := fun π h => by
    obtain ⟨g, a, b⟩ := M.2.2.2.2.2 3 (by simp) m π h
    have v := V 1 g m π z₀ z (.inr ⟨Nat.prime_three, hm⟩) a b
    rw [tI] at v
    have n : Φ₃.Y 3 ((0 + 1 : ℕ) • m) (0 : Fin 4) z₀ ≠ 0 := v.ne 0 one_pos 0
    have e : Φ₃.Y 3 ((0 + 1 : ℕ) • m) (1 : Fin 4) z₀ ^ 2 = _ := (div_mul_cancel₀ _ (pow_ne_zero 2 n)).symm
    refine ⟨g, a, velu_image_roots_order_three v e ?_ ?_⟩
    · show Φ₃.Y 3 ((0 + 1 : ℕ) • m) (2 : Fin 4) z₀ ^ 2 = _ * Φ₃.Y 3 ((0 + 1 : ℕ) • m) (0 : Fin 4) z₀ ^ 2
      rw [sub_mul, ← e, hc, hc, hc, mul_pow, S.q1]; ring
    · show Φ₃.Y 3 ((0 + 1 : ℕ) • m) (3 : Fin 4) z₀ ^ 2 = _ * Φ₃.Y 3 ((0 + 1 : ℕ) • m) (0 : Fin 4) z₀ ^ 2
      rw [add_mul, ← e, hc, hc, hc, mul_pow, S.q2, show thFam.y z₀ 0 = -1 from tI]; ring
  generalize Φ₃.Y 3 ((0 + 1 : ℕ) • m) (1 : Fin 4) z₀ ^ 2 / Φ₃.Y 3 ((0 + 1 : ℕ) • m) (0 : Fin 4) z₀ ^ 2 = x at key
  have A : ∀ g, Ker 3 g m → (PeriodChangeMatrix g z₀).map j = !![j (PeriodChangeMatrix g z₀ 0 0), 0; j (PeriodChangeMatrix g z₀ 1 0), j (PeriodChangeMatrix g z₀ 1 1)] ∧ j (PeriodChangeMatrix g z₀ 0 0) * j (PeriodChangeMatrix g z₀ 1 1) = 3 := fun g a => by
    obtain ⟨-, -, -, b, d, -⟩ := M.2.2.1 g (by rw [a.1]; norm_num) z₀ z
    exact ⟨(eta_fin_two _).trans (by simp [b]), by rw [← map_mul, d, a.1]; simp [map_ofNat]⟩
  obtain ⟨g, a, h, a1, a2, a3⟩ := key (Equiv.swap 1 2) (by decide)
  obtain ⟨g', a', -, b1, b2, b3⟩ := key (Equiv.swap 1 3 * Equiv.swap 1 2) (by decide)
  have h' : 3 * j x ^ 4 - 6 * j x ^ 2 - 1 = 0 := by simpa [map_ofNat] using congrArg j h
  change _ * 1 + _ = _ at a1 b1
  change _ * 0 + _ = _ at a2 b3
  change _ * thT (moebiusAction₄ _ z₀ 0) + _ = _ at a3 b2
  obtain ⟨-, -, ε, rfl | rfl, l, l0⟩ := n_x h'
  · exact ⟨g, a, (A g a).1 ▸ n_end J h' (.inl rfl) l l0 (by simpa [map_ofNat] using congrArg j a1) (by simpa [map_ofNat] using congrArg j a2)
      (by simpa [map_ofNat, tj] using congrArg j a3) (A g a).2⟩
  · exact ⟨g', a', (A g' a').1 ▸ n_end J h' (.inr rfl) l l0 (by simpa [map_ofNat] using congrArg j b1) (by simpa [map_ofNat, sub_eq_add_neg] using congrArg j b3)
      (by simpa [map_ofNat, tj] using congrArg j b2) (A g' a').2⟩

end MumfordTateTateForms.LG.Sd
