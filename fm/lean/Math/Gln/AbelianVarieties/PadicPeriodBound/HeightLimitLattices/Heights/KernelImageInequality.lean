import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype PP.Sub
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem comap_bot_of_left [DecidableEq ι] {u : Matrix κ ι ℚ} {p : Matrix ι κ ℚ} (h : p * u = 1) :
    (PP.Sub.comap u ⊥ : A.M.Sub ι) = ⊥ := by
  refine bot_unique fun x hx => ?_
  have h1 : act A.M.W u x = 0 := hx
  have h2 := act_act p u x
  rw [h, act_one, h1, map_zero] at h2
  exact h2.symm
theorem comap_bot_of_inj (F : FormLaws) {u : Matrix κ ι ℚ} (h : Function.Injective u.mulVec) :
    (PP.Sub.comap u ⊥ : A.M.Sub ι) = ⊥ := by
  classical
  obtain ⟨p, hp, -⟩ := F.left u _ euclideanForm_posDef h
  exact comap_bot_of_left hp
theorem length_le_card₃ (S : A.M.Sub ι) : lg S ≤ card ι := by
  have := length_strictMono.monotone (le_top : S ≤ ⊤)
  rwa [length_top_eq, A.mass, mul_one] at this
theorem length_nonneg₂ (S : A.M.Sub ι) : 0 ≤ lg S := ENNReal.toReal_nonneg
theorem length_le_mu (S : A.M.Sub ι) : lg S ≤ mu (card ι) := (length_le_card₃ S).trans (le_mu _)
theorem word_kerQ4 (θ : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.Word S) : A.Word (kerQ θ S) :=
  Arith.word_inf h (Arith.word_comap _ Arith.word_bot)
omit [Fintype ι] in
theorem posDef_exp {Q : Form ι} (h : Q.PosDef) (a : ℝ) : (Real.exp a • Q).PosDef := h.smul (Real.exp_pos a)
theorem four_le_exp : (4 : ℝ) ≤ Real.exp (2 * 1) := by
  rw [mul_one, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem height_image_add_kernel_le_of_contraction (F : FormLaws) (T : TauLaws dg) (H : HtLaws₀ dg C) (θ : Matrix κ ι ℚ) (S : A.M.Sub ι)
    (Q : Form ι) (Q' : Form κ) (hS : A.Word S) (hQ : Q.PosDef) (hQ' : Q'.PosDef)
    (h : ∀ x, Q' (re θ *ᵥ x) ≤ Q x) :
    HeightForForm dg (S.map θ : A.M.Sub κ) Q' + HeightForForm dg (kerQ θ S) Q + tauQ θ S ≤ HeightForForm dg S Q + 8 * C * mu (card ι + card κ) := by
  classical
  obtain ⟨g, gi, hg⟩ := F.approx Q hQ
  obtain ⟨g', gi', hg'⟩ := F.approx Q' hQ'
  have hK := word_kerQ4 θ hS
  set t : Matrix (κ ⊕ ι) ι ℚ := fromRows (g' * θ) g with ht
  have ti : Function.Injective t.mulVec := fun x y e => gi (funext fun i => congrFun e (.inr i))
  have h1 := H.le_Ht t S (Real.exp (2 * 1) • Q) hS (posDef_exp hQ _) ti (fun x => by
    rw [euclideanForm_sum_type]
    have a := (hg' (re θ *ᵥ x)).1
    rw [mulVec_mulVec, ← re_mul] at a
    have b := (hg x).1
    change euc κ (re (g' * θ) *ᵥ x) + euc ι (re g *ᵥ x) ≤ Real.exp (2 * 1) * Q x
    nlinarith [four_le_exp, hQ.nonneg x, h x])
  rw [H.scale S Q 1 hS hQ] at h1
  have h2 := dg.cut (S.map t : A.M.Sub (κ ⊕ ι)) (Arith.word_map t hS)
  have e1 : intCastMatrix₂ ℚ (fstProjMatrix κ ι) * t = g' * θ := by
    ext k i
    simp [mul_apply (M := intCastMatrix₂ ℚ (fstProjMatrix κ ι)), intCastMatrix₂, fstProjMatrix, ht]
  have e2 : intCastMatrix₂ ℚ (inrMatrix κ ι) * g = fromRows 0 g := by
    ext (k | k) i <;> simp [mul_apply, intCastMatrix₂, inrMatrix]
  have e3 : kerQ (g' * θ) S = kerQ θ S := by
    rw [kerQ, ← comap_comap, comap_bot_of_inj F gi']
  have e4 : (inrMatrix κ ι)ᵀ * inrMatrix κ ι = 1 := by
    ext a b
    by_cases e : a = b <;> simp [mul_apply, inrMatrix, one_apply, e, Ne.symm, @eq_comm _ b a]
  have e4' : intCastMatrix₂ ℚ (inrMatrix κ ι)ᵀ * intCastMatrix₂ ℚ (inrMatrix κ ι) = 1 := by
    ext a b
    by_cases e : a = b <;> simp [mul_apply, inrMatrix, one_apply, intCastMatrix₂, e, @eq_comm _ b a]
  have onK : ∀ x ∈ (kerQ θ S).1, act A.M.W t x = act A.M.W (intCastMatrix₂ ℚ (inrMatrix κ ι) * g) x := by
    intro x hx
    have : act A.M.W θ x = 0 := hx.2
    rw [e2, ht, act_fromRows, act_fromRows, act_mul, this, map_zero, act_zero]
  have e5 : Arith.flat (S.map t : A.M.Sub (κ ⊕ ι)) = (kerQ θ S).map g := by
    refine PP.Sub.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨x, hx, e⟩
      have z : intCastMatrix₂ ℚ (fstProjMatrix κ ι) * intCastMatrix₂ ℚ (inrMatrix κ ι) = 0 := by
        ext a b
        simp [mul_apply, inrMatrix, fstProjMatrix, intCastMatrix₂]
      have hk : x ∈ (kerQ θ S).1 := by
        rw [← e3]
        refine ⟨hx, ?_⟩
        change act A.M.W (g' * θ) x = 0
        rw [← e1, act_mul, e, act_act, z, act_zero]
      refine ⟨x, hk, ?_⟩
      have := congrArg (act A.M.W (intCastMatrix₂ ℚ (inrMatrix κ ι)ᵀ)) e
      rwa [onK x hk, act_act, act_act, ← Matrix.mul_assoc, e4', Matrix.one_mul, act_one] at this
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.1, by rw [onK x hx, act_mul]⟩
  have e6 : Arith.sharp (S.map t : A.M.Sub (κ ⊕ ι)) = (S.map θ).map g' := by
    rw [Arith.sharp, PP.Sub.map_map, PP.Sub.map_map, e1]
  have h3 := T.mul (intCastMatrix₂ ℚ (fstProjMatrix κ ι)) t S hS
  rw [e1, e3, (T.int _ _ (Arith.word_map t hS)).1,
    T.mul_inj g' θ S hS (by rw [kerQ, comap_bot_of_inj F gi', inf_bot_eq]),
    T.congr t (intCastMatrix₂ ℚ (inrMatrix κ ι) * g) _ hK (bot_unique (by
      rintro _ ⟨x, hx, rfl⟩
      change _ = 0
      rw [act_sub, onK x hx, sub_self])),
    T.mul_inj _ g _ hK (by rw [kerQ, comap_bot_of_left e4', inf_bot_eq]),
    T.split _ _ _ (Arith.word_map g hK) e4] at h3
  rw [e5, e6] at h2
  have h4 := H.Ht_le g' _ Q' (Arith.word_map θ hS) hQ' fun x => (hg' x).2
  have h5 := H.Ht_le g _ Q hK hQ fun x => (hg x).2
  set m := mu (card ι + card κ)
  have m0 : 0 ≤ m := mu_nonneg _
  have C1 := H.one_le
  have m1 : mu (card ι) ≤ m := mu_mono (by omega)
  have m2 : mu (card κ) ≤ m := mu_mono (by omega)
  have m3 : mu (card ι + card (κ ⊕ ι)) ≤ 4 * m :=
    (mu_mono (by rw [card_sum]; omega)).trans (mu_two_mul (card ι + card κ))
  have m4 : (card (κ ⊕ ι) : ℝ) * Real.log 2 ≤ m := by
    have := le_mu (card ι + card κ)
    rw [card_sum, add_comm]
    nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (card ι + card κ) : (0 : ℝ) ≤ _)]
  have m5 := length_le_mu S
  nlinarith [mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ C), mul_le_mul_of_nonneg_left m2 (by linarith : 0 ≤ C),
    mul_le_mul_of_nonneg_left m3 (by linarith : 0 ≤ C), mul_le_mul_of_nonneg_right C1 m0]

theorem height_image_add_kernel_le_add_length (F : FormLaws) (T : TauLaws dg) (H : HtLaws₀ dg C) (θ : Matrix κ ι ℚ) (S : A.M.Sub ι)
    (Q : Form ι) (Q' : Form κ) (h : ℝ) (hS : A.Word S) (hQ : Q.PosDef) (hQ' : Q'.PosDef)
    (hh : ∀ x, Q' (re θ *ᵥ x) ≤ Real.exp (2 * h) * Q x) :
    HeightForForm dg (S.map θ : A.M.Sub κ) Q' + HeightForForm dg (kerQ θ S) Q + tauQ θ S ≤
      HeightForForm dg S Q + h * lg (S.map θ : A.M.Sub κ) + 8 * C * mu (card ι + card κ) := by
  have := height_image_add_kernel_le_of_contraction F T H θ S Q (Real.exp (2 * (-h)) • Q') hS hQ (posDef_exp hQ' _) (fun x => by
    change Real.exp (2 * (-h)) * Q' _ ≤ _
    have := mul_le_mul_of_nonneg_left (hh x) (Real.exp_pos (2 * (-h))).le
    rwa [← mul_assoc, ← Real.exp_add, show 2 * -h + 2 * h = 0 by ring, Real.exp_zero, one_mul] at this)
  rw [H.scale _ _ _ (Arith.word_map θ hS) hQ'] at this
  linarith

end HeightLimitLattices
