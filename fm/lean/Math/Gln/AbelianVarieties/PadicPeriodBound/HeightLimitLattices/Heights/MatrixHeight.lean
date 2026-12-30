import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem length_le_card₂ (S : A.M.Sub ι) : lg S ≤ card ι := by
  have := length_strictMono.monotone (le_top : S ≤ ⊤)
  rwa [length_top_eq, A.mass, mul_one] at this
theorem length_subobject_nonneg (S : A.M.Sub ι) : 0 ≤ lg S := ENNReal.toReal_nonneg
theorem rationalKer_eq_bot_of_injective (F : FormLaws) {u : Matrix κ ι ℚ} (hu : Function.Injective u.mulVec) (S : A.M.Sub ι) :
    kerQ u S = ⊥ := by
  classical
  obtain ⟨p, hp, -⟩ := F.left u (euc κ) euclideanForm_posDef hu
  rw [kerQ, PP.Sub.ker_eq_bot hp, inf_bot_eq]
theorem eq_of_map_eq_of_injective_coeff (F : FormLaws) {u : Matrix κ ι ℚ} (hu : Function.Injective u.mulVec) (S : A.M.Sub ι) :
    lg (S.map u : A.M.Sub κ) = lg S := by
  have := length_eq_map_add_ker u S
  rw [show S ⊓ PP.Sub.comap u ⊥ = ⊥ from rationalKer_eq_bot_of_injective F hu S, length_bot₂, add_zero] at this
  exact this.symm
theorem castMatrix_num_eq_den_smul (h : Matrix κ ι ℚ) : intCastMatrix₂ ℚ h.num = (h.den : ℚ) • h := by
  ext k i
  have := h.num_div_den k i
  have h0 : (h.den : ℚ) ≠ 0 := by exact_mod_cast h.den_ne_zero
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← this]
  field_simp

def hv (dg : Degree A) (u : Matrix κ ι ℚ) (S : A.M.Sub ι) : ℝ := tauQ u S - dg.deg (S.map u : A.M.Sub κ)

theorem imgQ (dg : Degree A) (F : FormLaws) {h : Matrix κ ι ℚ} (hu : Function.Injective h.mulVec)
    (hb : ∀ k i, |h k i| ≤ 2) {S : A.M.Sub ι} (hS : A.Word S) :
    hv dg h S ≤ -dg.deg S + 2 * mu (card ι + card κ) := by
  classical
  have h0 : (h.den : ℚ) ≠ 0 := by exact_mod_cast h.den_ne_zero
  have hd : (1 : ℝ) ≤ h.den := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h.den_ne_zero
  have hi : Function.Injective h.num.mulVec := by
    intro x y e
    have key : ∀ x : ι → ℤ, (h.den : ℚ) • h *ᵥ (fun i => (x i : ℚ)) = fun k => ((h.num *ᵥ x) k : ℚ) := by
      intro x
      rw [← Matrix.smul_mulVec, ← castMatrix_num_eq_den_smul]
      funext k
      simp [Matrix.mulVec, dotProduct]
    have := hu (smul_right_injective _ h0 (by
      show (h.den : ℚ) • h *ᵥ (fun i => (x i : ℚ)) = (h.den : ℚ) • h *ᵥ (fun i => (y i : ℚ))
      rw [key, key, e]))
    funext i
    exact_mod_cast congrFun this i
  have im := dg.img h.num S hS hi
  rw [Arith.img, castMatrix_num_eq_den_smul, PP.Sub.map_smul_of_isUnit h0.isUnit] at im
  have hs : supNorm h.num ≤ 2 * h.den := by
    refine Finset.sup_le fun p _ => ?_
    have e : (h.num p.1 p.2 : ℚ) = h.den * h p.1 p.2 := congrFun (congrFun (castMatrix_num_eq_den_smul h) p.1) p.2
    have : |(h.num p.1 p.2 : ℚ)| ≤ 2 * h.den := by
      rw [e, abs_mul, Nat.abs_cast, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _ _) (Nat.cast_nonneg _)
    zify
    exact_mod_cast this
  have hl : Real.log (supNorm h.num) ≤ 1 + Real.log h.den := by
    have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rcases Nat.eq_zero_or_pos (supNorm h.num) with e | e
    · rw [e]; simp only [Nat.cast_zero, Real.log_zero]; linarith [Real.log_nonneg hd]
    · have : Real.log (supNorm h.num) ≤ Real.log (2 * h.den) :=
        Real.log_le_log (by exact_mod_cast e) (by exact_mod_cast hs)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith
  have hm : sumLogRowSupport h.num ≤ mu (card ι + card κ) := by
    have c1 : (0 : ℝ) ≤ card ι := Nat.cast_nonneg _
    have c2 : (0 : ℝ) ≤ card κ := Nat.cast_nonneg _
    have hl0 := log_nonneg' (card ι + card κ)
    calc sumLogRowSupport h.num ≤ ∑ _k : κ, Real.log (2 * (card ι + card κ : ℕ) + 2) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ∀ s : Finset ι, (s.card : ℝ) ≤ card ι := fun s => by exact_mod_cast Finset.card_le_univ s
          push_cast
          exact (add_le_add_right (this _) 1).trans (by linarith)
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mu]
          exact mul_le_mul_of_nonneg_right (by simp) hl0
  have h1 := mul_le_mul_of_nonneg_left hl (length_subobject_nonneg S)
  have h2 := length_le_card₂ S
  have h3 := (le_mu (card ι)).trans (mu_mono (Nat.le_add_right (card ι) (card κ)))
  rw [hv, tauQ, eq_of_map_eq_of_injective_coeff F hu]
  linarith

theorem matrixHeight_mul (dg : Degree A) (F : FormLaws) (T : TauLaws dg) {μ : Type} [Fintype μ] {h : Matrix μ κ ℚ}
    (hu : Function.Injective h.mulVec) (g : Matrix κ ι ℚ) {S : A.M.Sub ι} (hS : A.Word S) :
    hv dg (h * g) S = hv dg h (S.map g : A.M.Sub κ) + tauQ g S := by
  rw [hv, hv, T.mul_inj h g S hS (rationalKer_eq_bot_of_injective F hu _), PP.Sub.map_map]
  ring

theorem exists_inv {g : Matrix ι ι ℚ} [DecidableEq ι] (hg : Function.Injective g.mulVec) :
    ∃ g' : Matrix ι ι ℚ, g' * g = 1 ∧ g * g' = 1 ∧ Function.Injective g'.mulVec := by
  have hu := (Matrix.isUnit_iff_isUnit_det g).1 (Matrix.mulVec_injective_iff_isUnit.1 hg)
  refine ⟨g⁻¹, Matrix.nonsing_inv_mul g hu, Matrix.mul_nonsing_inv g hu, fun x y e => ?_⟩
  simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g hu] using congrArg g.mulVec e
theorem inj_mul {μ : Type} {u : Matrix μ κ ℚ} {g : Matrix κ ι ℚ} (hu : Function.Injective u.mulVec)
    (hg : Function.Injective g.mulVec) : Function.Injective (u * g).mulVec := fun x y e =>
  hg (hu (by simpa only [Matrix.mulVec_mulVec] using e))

theorem matrixHeight_le_matrixHeight_add (dg : Degree A) (F : FormLaws) (T : TauLaws dg) {u : Matrix κ ι ℚ} {g : Matrix ι ι ℚ}
    (hu : Function.Injective u.mulVec) (hg : Function.Injective g.mulVec)
    (h : ∀ x, euc κ (re u *ᵥ x) ≤ 4 * euc ι (re g *ᵥ x)) {S : A.M.Sub ι} (hS : A.Word S) :
    hv dg u S ≤ hv dg g S + 2 * mu (card ι + card κ) := by
  classical
  obtain ⟨g', h1, h2, h3⟩ := exists_inv hg
  have hb : ∀ k i, |(u * g') k i| ≤ 2 := by
    intro k i
    have e := h (re g' *ᵥ Pi.single i 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← re_mul, ← re_mul, h2, re_one, Matrix.one_mulVec,
      euclideanForm_apply, euclideanForm_apply] at e
    have e1 : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j ^ 2 = 1 := by simp [Pi.single_apply]
    have e2 := Finset.single_le_sum (f := fun k => (re (u * g') *ᵥ Pi.single i 1) k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have e3 : (re (u * g') *ᵥ Pi.single i 1) k = ((u * g') k i : ℝ) := by simp [re]
    rw [e3] at e2
    have : |((u * g') k i : ℝ)| ≤ 2 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |> abs_le.2
    exact_mod_cast this
  have e := matrixHeight_mul dg F T (inj_mul hu h3) g hS
  rw [Matrix.mul_assoc, h1, Matrix.mul_one] at e
  have := imgQ dg F (inj_mul hu h3) hb (Arith.word_map g hS)
  rw [e, hv.eq_1 dg g]
  linarith

end HeightLimitLattices
