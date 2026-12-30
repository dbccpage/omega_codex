import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.FormalGroup
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.QuasiLogarithmZeros
noncomputable section
namespace ArtinSoluble.L.Loc.Std
open Filter Topology Function C.Rec C.Rec.Tower₄
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed exists_lim_pow q_ne IntegralType lg)
variable {p : ℕ} [hp : Fact p.Prime] {x y : TiltCp p}

theorem four : (4 : ℝ) ≤ p ^ 2 := by exact_mod_cast (mixed p).four_le

variable (p) in
def r₁ : ℝ := ‖(p : ℂ_[p])‖ ^ ((p ^ 2 - 1 : ℕ) : ℝ)⁻¹

theorem r₁_pos : 0 < r₁ p := Real.rpow_pos_of_pos (mixed p).pos _
theorem r₁_lt : r₁ p < 1 := Real.rpow_lt_one (norm_nonneg _) (mixed p).lt (inv_pos.2 (by exact_mod_cast q1_pos))
theorem r₁_pow : r₁ p ^ (p ^ 2 - 1) = ‖(p : ℂ_[p])‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) q1_pos.ne'
theorem r₁_rpow : r₁ p ^ ((p : ℝ) ^ 2 - 1) = ‖(p : ℂ_[p])‖ := by
  rw [← r₁_pow, ← Real.rpow_natCast (r₁ p), Nat.cast_sub (pow_pos hp.1.pos 2)]; simp
theorem r₁_le_iff {a b : ℝ} : r₁ p ^ a ≤ r₁ p ^ b ↔ b ≤ a := Real.rpow_le_rpow_left_iff_of_base_lt_one r₁_pos r₁_lt
theorem r₁_lt_iff {a b : ℝ} : r₁ p ^ a < r₁ p ^ b ↔ b < a := Real.rpow_lt_rpow_left_iff_of_base_lt_one r₁_pos r₁_lt

theorem norm_frobenius_two_mul {v : ℝ} (h : ‖y‖ = r₁ p ^ v) (i : ℤ) : ‖frobeniusZPow p (2 * i) y‖ = r₁ p ^ (v * ((p : ℝ) ^ 2) ^ i) := by
  rw [norm_frobeniusIterate, h, ← Real.rpow_mul r₁_pos.le, zpow_mul]; rfl

theorem window {v : ℝ} (h : ‖y‖ = r₁ p ^ v) (h1 : 1 ≤ v) (h2 : v < p ^ 2) (i : ℤ) :
    ‖(p : ℂ_[p]) ^ (-i) * sharp (frobeniusZPow p (2 * i) y)‖ ≤ ‖y‖ ∧ (i ≠ 0 → i ≠ 1 → ‖(p : ℂ_[p]) ^ (-i) * sharp (frobeniusZPow p (2 * i) y)‖ < ‖y‖) := by
  rw [norm_mul, norm_sharp, norm_frobenius_two_mul h, norm_zpow, ← r₁_rpow, ← Real.rpow_mul_intCast r₁_pos.le, ← Real.rpow_add r₁_pos, h,
    r₁_le_iff, r₁_lt_iff]
  have q4 := four (p := p)
  generalize (p : ℝ) ^ 2 = q at *
  push_cast
  have (a : i ≠ 0) (b : i ≠ 1) : v < (q - 1) * -i + v * q ^ i := by
    rcases a.lt_or_gt with c | c
    · have e : q ^ i < 1 := zpow_lt_one_of_neg₀ (by linarith) c
      have : 1 ≤ (q - 1) * -(i + 1 : ℤ) + q ^ (i + 1) := by
        by_cases d : i + 1 = 0
        · simp [d]
        · exact (TateModuleBases.bernoulli (by linarith) d (by omega)).le
      rw [zpow_add_one₀ (by positivity)] at this
      push_cast at this
      nlinarith
    · have e : 1 < q ^ i := one_lt_zpow₀ (by linarith) c
      nlinarith [TateModuleBases.bernoulli (x := q) (by linarith) a b]
  refine ⟨?_, this⟩
  by_cases a : i = 0
  · simp [a]
  by_cases b : i = 1
  · simp [b]; nlinarith
  exact (this a b).le

theorem approx_zero (hy : ‖y‖ < 1) (h : ‖HondaQuasiLog y‖ < ‖y‖) :
    ∃ m : ℤ, ‖frobeniusZPow p (2 * m) y‖ = r₁ p ∧ ‖sharp (frobeniusZPow p (2 * m) y) ^ (p ^ 2 - 1) + p‖ < ‖(p : ℂ_[p])‖ := by
  have y0 := (norm_nonneg _).trans_lt h
  have M := mixed p
  have q0 : (0 : ℝ) < p ^ 2 := pow_pos pR0 2
  obtain ⟨m, a, b⟩ := exists_mem_Ico_zpow (Real.logb_pos_of_base_lt_one r₁_pos (r₁_lt (p := p)) y0 hy)
    (show (1 : ℝ) < p ^ 2 by linarith [four (p := p)])
  have W := window (norm_frobenius_two_mul (Real.rpow_logb r₁_pos r₁_lt.ne y0).symm (-m))
    (by rwa [zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos q0 _)])
    (by rwa [zpow_neg, ← div_eq_mul_inv, div_lt_iff₀' (zpow_pos q0 _), ← zpow_add_one₀ q0.ne'])
  refine ⟨-m, ?_⟩
  have h' : ‖HondaQuasiLog (frobeniusZPow p (2 * -m) y)‖ < ‖frobeniusZPow p (2 * -m) y‖ := by
    refine lt_of_lt_of_le ?_ (W m).1
    rw [Lg_frobenius_even, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left (by simpa) (norm_pos_iff.2 (zpow_ne_zero _ M.ne))
  have S := hasSum_hondaQuasiLog (norm_frobenius_lt_one hy (2 * -m))
  generalize frobeniusZPow p (2 * -m) y = x at *
  have x0 := (norm_nonneg _).trans_lt h'
  have := Ser.sub_lt' h' (Ser.hasSum_norm_lt ((S.sub (hasSum_ite_eq 0 (sharp x))).sub (hasSum_ite_eq 1 ((p : ℂ_[p])⁻¹ * sharp (frobeniusZPow p 2 x))))
    fun i => by
      by_cases a : i = 0
      · simpa [a] using x0
      by_cases b : i = 1
      · simpa [b] using x0
      simpa only [a, b, if_false, sub_zero] using (W i).2 a b)
  have e : sharp (frobeniusZPow p 2 x) = sharp x ^ (p ^ 2 - 1) * sharp x := by rw [← pow_succ, q1_succ, ← map_pow, ← frobeniusIterate_natCast]; rfl
  rw [show HondaQuasiLog x - _ = sharp x * ((sharp x ^ (p ^ 2 - 1) + p) / p) by rw [e]; have := M.ne; field_simp; ring, norm_mul, norm_sharp,
    mul_lt_iff_lt_one_right x0, norm_div, div_lt_one M.pos] at this
  refine ⟨(pow_left_inj₀ x0.le r₁_pos.le (q1_pos (p := p)).ne').1 ?_, this⟩
  rw [r₁_pow, ← norm_sharp, ← norm_pow, ← norm_neg (p : ℂ_[p])]
  exact neq (a := sharp x ^ (p ^ 2 - 1)) (b := -p) (by simpa only [sub_neg_eq_add, norm_neg])

theorem eq_of_quasiLog_eq {x y : Pt p} (h : ∀ s, ql s x = ql s y) : x = y := by
  by_contra ne
  have h0 : 0 < ‖(x - y).c‖ := norm_pos_iff.2 fun e => ne (sub_eq_zero.1 (IntegralType.Pt.ext e))
  have key s := approx_zero (norm_frobenius_lt_one (x - y).lt (rot s)) (by rw [← quasiLog_eq_Lg, map_sub, h, sub_self]; simpa using h0)
  obtain ⟨m, a, -⟩ := key true
  obtain ⟨n, b, -⟩ := key false
  rw [← b, frobenius_frobenius, frobenius_frobenius, norm_frobeniusIterate, norm_frobeniusIterate, Real.rpow_right_inj h0 (x - y).lt.ne, zpow_right_inj₀ pR0 p1.ne'] at a
  simp at a; omega

variable (p) in
theorem exists_prim : ∃ t : Z2 p, IsPrimitiveRoot t (p ^ 2 - 1) := by
  have : NeZero (p ^ 2 - 1) := ⟨q1_pos.ne'⟩
  obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 2 - 1)
  exact ⟨⟨t, IntermediateField.subset_adjoin _ _ (ht.mem_nthRootsFinset q1_pos), (ht.isOfFinOrder q1_pos.ne').norm_eq_one.le⟩,
    .of_map_of_injective (f := (Z2 p).subtype) ht Subtype.val_injective⟩

theorem exists_near_teich (s) {u : ℂ_[p]} (h : ‖u ^ (p ^ 2 - 1) - 1‖ < 1) : ∃ t : Z2 p, t ^ p ^ 2 = t ∧ ‖u - e2 s (zq t)‖ < 1 := by
  obtain ⟨t, ht⟩ := exists_prim p
  have k := (ht.map_of_injective zq_injective).map_of_injective (f := e2 (p := p) s) (e2 (p := p) s).injective
  have e := congrArg (Polynomial.eval u) (X_pow_sub_C_eq_prod k q1_pos (one_pow _))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_one, ← map_pow] at e
  contrapose! h
  rw [e, norm_prod]
  refine Finset.one_le_prod₀ fun i _ => h _ ?_
  rw [pow_right_comm, ← q1_succ, pow_succ t, ht.pow_eq_one, one_mul]

theorem exists_closer (s) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : ‖HondaQuasiLog (frobeniusZPow p (rot s) x)‖ < ‖frobeniusZPow p (rot s) x‖)
    (k : ‖HondaQuasiLog (frobeniusZPow p (rot s) y)‖ < ‖frobeniusZPow p (rot s) y‖) : ∃ (m : ℤ) (t : Z2 p), t ^ p ^ 2 = t ∧ ‖x - red t * frobeniusZPow p (2 * m) y‖ < ‖x‖ := by
  obtain ⟨m, a, a'⟩ := approx_zero (norm_frobenius_lt_one hx _) h
  obtain ⟨n, b, b'⟩ := approx_zero (norm_frobenius_lt_one hy _) k
  rw [frobenius_frobenius, add_comm _ (rot s : ℤ)] at a a' b b'
  have y0 : frobeniusZPow p (rot s + 2 * n) y ≠ 0 := norm_pos_iff.1 (b ▸ r₁_pos)
  obtain ⟨t, ht, e⟩ := exists_near_teich s (u := sharp (frobeniusZPow p (rot s + 2 * m) x / frobeniusZPow p (rot s + 2 * n) y)) (by
    rw [map_div₀, div_pow, div_sub_one (pow_ne_zero _ ((map_ne_zero _).2 y0)), norm_div, norm_pow, norm_sharp, b, r₁_pow,
      div_lt_one (mixed p).pos]
    simpa only [add_sub_add_right_eq_sub] using Ser.sub_lt' a' b')
  have := (mixed p).near_lt e ((CongruentModP.self (by rw [norm_div, a, b]; exact div_self_le_one _)).sub (red_spec t s m).1).2
  rw [norm_sharp, div_sub' y0, norm_div, b, div_lt_one r₁_pos, ← a] at this
  refine ⟨n - m, t, ht, (Real.rpow_lt_rpow_iff (norm_nonneg _) (norm_nonneg _) (zpow_pos (pR0 (p := p)) (rot s + 2 * m))).1 ?_⟩
  rw [← norm_frobeniusIterate, ← norm_frobeniusIterate, map_sub, map_mul, frobenius_frobenius]
  rwa [show (rot s + 2 * m + 2 * (n - m) : ℤ) = rot s + 2 * n by ring, mul_comm (frobeniusZPow p _ _)]

variable (p) in
theorem exists_zero : ∃ y : TiltCp p, ‖y‖ = r₁ p ∧ HondaQuasiLog y = 0 := by
  obtain ⟨t⟩ := (mixed p).nonempty_tower (PadicComplexEvaluation p true)
  obtain ⟨y, -, c, e⟩ := exists_lift (t.ξ 1).lt
  refine ⟨y, ?_, ?_⟩
  · rw [← norm_sharp, neq (c.2.trans_lt t.big)]
    exact (pow_left_inj₀ (norm_nonneg _) r₁_pos.le q1_pos.ne').1 (t.norm.trans r₁_pow.symm)
  · have := (mixed p).hondaLog_p_smul (t.ξ 1)
    rw [t.succ 0, t.zero] at this
    simpa [e, hp.1.ne_zero] using this

end ArtinSoluble.L.Loc.Std
