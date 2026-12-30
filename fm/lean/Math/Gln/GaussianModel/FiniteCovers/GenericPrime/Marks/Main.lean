import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.LevelChoice
import Gln.GaussianModel.FiniteCovers.CostFunction.UnitStrip
import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas.ReadingWords

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag Entropy Cost Real Set Filter Matrix Isolation Generic.Marks
variable {Z : Flow} {F : Coef Z}

namespace Marks

theorem eventually_sized (F : Coef Z) : ∀ᶠ n : ℕ in atTop, ∀ c : Fin F.D → ℝ, ‖c‖ ∈ Icc (2 ^ (-(n / 16 : ℝ))) (2 ^ (n / 16 : ℝ)) →
    ∀ z, |Z.pos z| ≤ 1 → Isolation.Sized n (c ᵥ* F.M z⁻¹) := by
  obtain ⟨K, p, bound⟩ := F.exists_bound
  filter_upwards [((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (tendsto_natCast_atTop_atTop.atTop_div_const (r := 16) (by simp))).eventually_ge_atTop
    (F.D * (K * exp (F.a * 1 / 2)))] with n big c ⟨lo, hi⟩ z pos
  have e : (2 : ℝ) ^ (n / 8 : ℝ) = 2 ^ (n / 16 : ℝ) * 2 ^ (n / 16 : ℝ) := by rw [← rpow_add two_pos]; ring_nf
  have pos' : (0 : ℝ) < 2 ^ (n / 16 : ℝ) := by positivity
  have key (c : Fin F.D → ℝ) {z} (h : Z.pos z ≤ 1) : ‖c ᵥ* F.M z‖ ≤ ‖c‖ * 2 ^ (n / 16 : ℝ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (Basics.abs_dot_le (norm_le_pi_norm c) (bound z · j)).trans (by rw [mul_left_comm]; gcongr _ * ?_; exact le_trans (by gcongr) big)
  refine ⟨fun i => (norm_le_pi_norm _ i).trans ((key c (by simpa using (neg_le_abs _).trans pos)).trans (by grw [e, hi])), ?_⟩
  by_contra! h
  have l := key (c ᵥ* F.M z⁻¹) (abs_le.1 pos).2
  rw [vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, vecMul_one] at l
  refine (lo.trans l).not_gt ((mul_lt_mul_of_pos_right ((pi_norm_lt_iff (by positivity)).2 h) pos').trans_eq ?_)
  rw [rpow_neg zero_le_two, rpow_neg zero_le_two, e]; field_simp

theorem le_ent_mark {D n t : ℕ} {c : Fin D → ℝ} {Q : ℝ} (s : Isolation.Sized n c) (one : 1 ≤ Q) (l : 2 ^ t * Q ≤ 2 ^ (n / 4 : ℝ)) (four : 4 ≤ n) :
    t ≤ ent (fun x : Box D n => word (2 ^ t) (Q * (c ⬝ᵥ x.vec))) + 2 := by
  have := (ReadingData.full_word (B := 2 ^ t) (η := 1) ⟨by simpa, l⟩ (by grw [← four] <;> norm_num)).le_ent s
  rw [ent_congr (k' := fun x : Box D n => word (2 ^ t) (Q * (c ⬝ᵥ x.vec))) fun x y => by
    simp only [word, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]; exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩,
    ReadingData.cap_word, Nat.cast_pow, log_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at this
  nlinarith [log_two_gt_d9]

theorem extra_bounds (a κ n : ℕ) {q} (h : q ∈ window (κ * log n)) :
    2 ^ extra a κ n ≤ 2 ^ (2 * a + 1) * (q : ℝ) ^ a ∧ (q : ℝ) ^ a ≤ 2 ^ (extra a κ n + (2 * a + 1)) := by
  have p := q.2.pos
  have a0 := a.cast_nonneg (α := ℝ)
  obtain ⟨lo, hi⟩ := abs_lt.1 (mem_around.1 h).2
  have l : a * κ * logb 2 n ≤ extra a κ n := Nat.le_ceil _
  have u : extra a κ n - 1 ≤ a * κ * logb 2 n := sub_le_iff_le_add.2 (Nat.ceil_lt_add_one (by rw [logb]; positivity)).le
  rw [logb, ← mul_div_assoc] at l u
  rw [div_le_iff₀ (by positivity)] at l; rw [le_div_iff₀ (by positivity)] at u
  constructor <;> rw [← log_le_log_iff (by positivity) (by positivity)]
  · rw [log_mul (by positivity) (by positivity)]; simp only [log_pow]; push_cast; nlinarith [log_two_gt_d9]
  · simp only [log_pow]; push_cast; nlinarith [log_two_gt_d9]

end Marks

variable {L : Lin} [World L] [Sheaves L] [Places L] [Linear Z] {P : Plane L Z} [P.HasInfinity] (T : Target P) (G : Gauss P.c.C)
  [Fact (G.sites ⊆ P.sitesᶜ)]

theorem marksTwist (poly : F.IsPolynomial P.ι) (a1 : 1 ≤ F.a) : MarksTwist T G F := by
  obtain ⟨κ₀, crown⟩ := exists_topRungConclusion T G F.a (2 * F.a + 1)
  obtain ⟨C, C1, finish⟩ := finish T G F.a
  obtain ⟨C₁, poly⟩ := T.isPolynomial poly zero_le_one
  filter_upwards [eventually_ge_atTop κ₀] with κ lκ A ε pε
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 + 2 * F.a * κ * A := ⟨_, rfl⟩
  have pB : 0 < B := by rw [hB]; positivity
  obtain ⟨δ, pδ, δε⟩ : ∃ δ > 0, √B * (25 * (30 * δ) + δ) = ε / 2 := ⟨ε / 1502 / √B, by positivity, by field_simp; norm_num⟩
  obtain ⟨c, c1, crown⟩ := crown (A + 1) δ pδ
  obtain ⟨R, last⟩ := exists_boundedHeightApproximants T (√B * (C * c)) pε
  use R
  filter_upwards [crown, (tendsto_pow_atTop two_ne_zero).eventually finish, eventually_sized F, eventually_ge_atTop (C₁ + 2 * F.D + 8 * (2 * F.a + 1)),
    beyond_log (eventually_ge_atTop B), tendsto_natCast_atTop_atTop.eventually (eventually_log_pow 8 (A + 1)),
    beyond_log (eventually_le_mul (49 * (2 + carryEntropy 0 2 + carryEntropy 0 2)) (pow_pos pδ 2))] with n crown finish sized big Bn small long t nt tn M v size
  have Bn := Bn _ le_rfl
  have lp := pB.trans_le Bn
  have t1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 (Nat.cast_pos.1 (pos_of_mul_pos_right (lp.trans_le nt) A.cast_nonneg))
  have l₁ : log n ≤ logb 2 n := le_div_self lp.le (by positivity) (by linarith only [log_two_lt_d9])
  have l₂ : logb 2 n ≤ 2 * log n := by grw [logb, ← (by linarith only [log_two_gt_d9] : 1 / 2 ≤ log 2)]; linarith
  have e₁ : (t + extra F.a κ n : ℕ) ≤ B * t := by
    grw [Nat.cast_add, extra, Nat.ceil_lt_add_one (mul_nonneg (by positivity) (by linarith)), l₂, nt, hB]; linarith
  have e₂ : (t + extra F.a κ n : ℕ) ≤ log n ^ (A + 1) := by grw [e₁, Bn, tn, pow_succ']
  have e₃ : 8 * (t + extra F.a κ n) ≤ n := by exact_mod_cast (by linarith only [e₂, small] : (8 : ℝ) * (t + extra F.a κ n : ℕ) ≤ n)
  have sq := Nat.le_self_pow two_ne_zero n
  obtain ⟨ne, t', le, lt, crown⟩ := crown (κ * log n) t (extra F.a κ n) (by gcongr)
    (le_trans (by grw [← l₁, ← a1]; simp) (Nat.ceil_le.1 (Nat.le_add_left (extra F.a κ n) t))) e₂ fun _ => extra_bounds _ _ _
  obtain ⟨Y, cheap, norm, f⟩ := finish crown ne c1 (by omega)
    (fun q h => (Cost.Marks.Below.of_le (by positivity) ((extra_bounds F.a κ n h).2.trans_eq (zpow_natCast ..).symm)).mono) pδ.le (long _ lt) M
    (fun x z => v ᵥ* F.M z⁻¹ ⬝ᵥ x.vec)
    (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
        exact Nat.pow_le_pow_right two_pos (le_trans (by nlinarith only [big]) (Nat.le_self_pow two_ne_zero _)))
    (fun x => by
      simpa only [one_mul, neg_dotProduct, ← dotProduct_mulVec] using poly (n := n) (m := n ^ 2) (by omega) (by nlinarith only [big]) 1 (by simp)
        (c := -v) (v := x.vec) fun i j => by
          have a : |v i| ≤ 2 ^ n := (norm_le_pi_norm v i).trans (size.2.trans (by
            rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two (div_le_self (by simp) (by simp))))
          have b : |x.vec j| ≤ 4 ^ n := by
            rw [Box.vec, abs_of_nonneg (by positivity)]; exact (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans (mod_cast (x j).val_le)
          grw [abs_mul, Pi.neg_apply, abs_neg, a, b, ← mul_pow]; norm_num)
    fun z o q h => le_ent_mark (sized v size z (Cost.Marks.mem_target o).2) (one_le_pow₀ (mod_cast q.2.pos)) (by
      grw [(extra_bounds F.a κ n h).2, ← pow_add, ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ four_pos).2 (by norm_cast; omega))) (by omega)
  obtain ⟨σ, σ0, σs, e⟩ : ∃ σ, 0 ≤ σ ∧ σ ≤ √B ∧ σ * (√t')⁻¹ = (√t)⁻¹ :=
    ⟨(√t)⁻¹ * √t', by positivity, inv_mul_le_of_le_mul₀ (sqrt_nonneg _) (sqrt_nonneg _) (by grw [← sqrt_mul t.cast_nonneg, le, e₁, mul_comm]),
      mul_inv_cancel_right₀ (sqrt_pos.2 (lp.trans_le lt)).ne' _⟩
  have up := mul_le_mul_of_nonneg_right σs (by positivity : 0 ≤ C * c)
  refine last ((cheap.smul σ0).mono up) (by grw [GaussianFoundations.Flag.norm_smul _ σ0, norm, up]) ?_
  convert (f.smul σ0).mono (le_of_le_of_eq (by gcongr) δε) using 3
  rw [GaussianFoundations.Flag.smul_smul _ σ0 (by positivity), e]
  simp only [word, Nat.cast_pow, Nat.cast_ofNat]; unfold markVar; simp only [Nat.cast_pow]

end FiniteCoverTheory.Generic
