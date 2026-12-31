import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.SymplecticDenominatorFormula
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
abbrev Dom (n : ℕ) := {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ lastZ μ}
theorem Dom.nonneg {n : ℕ} (μ : Dom n) (i) : 0 ≤ μ.1 i := μ.2.2.trans (lastEntry_le_of_antitone μ.2.1 i)
def lamN {n : ℕ} (μ : Dom n) (i : Fin n) : ℕ := (μ.1 i + (n - 1 - i)).toNat
theorem shiftedWeight_cast {n : ℕ} (μ : Dom n) (i : Fin n) : (lamN μ i : ℤ) = μ.1 i + (n - 1 - i) :=
  Int.toNat_of_nonneg (by have := μ.nonneg i; have := i.2; omega)
theorem strictAnti_shiftedWeight {n : ℕ} (μ : Dom n) : StrictAnti (lamN μ) := fun i j h => by
  have := shiftedWeight_cast μ i; have := shiftedWeight_cast μ j; have := μ.2.1 h.le; have : (i : ℕ) < j := h
  omega
def eD {n : ℕ} (p : Dom n × Equiv.Perm (Fin n)) : Fin n → ℕ := fun k => lamN p.1 (p.2 k)
theorem eD_injective {n : ℕ} : Function.Injective (eD (n := n)) := by
  rintro ⟨μ, σ⟩ ⟨ν, τ⟩ h
  have e : lamN μ = lamN ν := ((strictAnti_shiftedWeight μ).range_inj (strictAnti_shiftedWeight ν)).1 (by
    rw [← σ.surjective.range_comp (lamN μ), ← τ.surjective.range_comp (lamN ν)]; exact congrArg Set.range h)
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Equiv.ext fun k => (strictAnti_shiftedWeight μ).injective ?_)
  · have := shiftedWeight_cast μ i; have := shiftedWeight_cast ν i; have := congrFun e i; simp only; omega
  · exact (congrFun h k).trans (congrFun e _).symm
theorem mem_range_eD_of_injective {n : ℕ} {l : Fin n → ℕ} (h : Function.Injective l) : l ∈ Set.range (eD (n := n)) := by
  let σ := Tuple.sort fun k => -(l k : ℤ)
  have sm : StrictMono ((fun k => -(l k : ℤ)) ∘ σ) := (Tuple.monotone_sort _).strictMono_of_injective
    fun a b e => σ.injective (h (by simpa using e))
  let μ : Fin n → ℤ := fun i => l (σ i) - (n - 1 - i)
  have hμ : Antitone μ ∧ 0 ≤ lastZ μ := by
    cases n with
    | zero => exact ⟨fun i => i.elim0, by simp [lastZ, dotProduct]⟩
    | succ m =>
      refine ⟨Fin.antitone_iff_succ_le.2 fun i => ?_, ?_⟩
      · have := sm (Fin.castSucc_lt_succ (i := i))
        simp only [Function.comp, μ, Fin.val_succ, Fin.val_castSucc] at this ⊢
        push_cast; omega
      · rw [lastZ, dotProduct]
        refine sum_nonneg fun i _ => ?_
        rw [eA]; split_ifs with e
        · simp only [μ]; omega
        · simp
  refine ⟨(⟨μ, hμ⟩, σ⁻¹), funext fun k => ?_⟩
  simp [eD, lamN, μ]
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def cc (n : ℕ) (t : ι → ℂ) (l : ℕ) (j : Fin n) : ℂ := hc t (l - (n - 1 - j : ℕ)) - hc t (l - (n + 1 + j : ℕ))
theorem hs_congr {α : Type} {f g : α → ℂ} {a b : ℂ} (h : HasSum f a) (e : ∀ x, g x = f x) (e' : b = a) :
    HasSum g b := by rw [e', funext e]; exact h
theorem howe_gen (t : ι → ℂ) {y : Fin n → ℂ} (h : ∀ a i, ‖t a * y i‖ < 1) (hi : Function.Injective y)
    (h0 : ∀ i, y i ≠ 0) : HasSum (fun μ : Dom n => oddOrthogonalCharacter μ.1 t * schur μ.1 y)
      ((∏ i, ∏ j ∈ Ici i, (1 - y i * y j)) / ∏ a, ∏ i, (1 - t a * y i)) := by
  have s1 : ∀ k j, Summable fun l : ℕ => ‖y k ^ l * cc n t l j‖ := fun k j =>
    ((hc_sum (h · k) _).1.add (hc_sum (h · k) _).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
      rw [cc, mul_sub]; exact norm_sub_le _ _
  have nz : ∀ k, ∏ a, (1 - t a * y k) ≠ 0 := fun k => prod_ne_zero_iff.2 fun a _ e => by
    have := h a k
    rw [← sub_eq_zero.1 e] at this; simp at this
  have s2 : ∀ k j, ∑' l : ℕ, y k ^ l * cc n t l j =
      (∏ a, (1 - t a * y k))⁻¹ * (y k ^ (n - 1 - j) - y k ^ (n + 1 + j)) := fun k j => by
    simp only [cc, mul_sub]
    rw [(hc_sum (h · k) _).1.of_norm.tsum_sub (hc_sum (h · k) _).1.of_norm, ← (hc_sum (h · k) (n - 1 - j)).2,
      ← (hc_sum (h · k) (n + 1 + j)).2]
    rw [← mul_sub, ← sub_mul, mul_comm _ (∏ a, (1 - t a * y k)), inv_mul_cancel_left₀ (nz k)]
  let G : (Fin n → ℕ) → ℂ := fun l => (∏ k, y k ^ l k) * (Matrix.of fun k j => cc n t (l k) j).det
  have s3 : HasSum G ((Matrix.of fun k j : Fin n => ∑' l : ℕ, y k ^ l * cc n t l j).det) := by
    rw [← det_transpose, det_apply']
    have := hasSum_sum (s := univ) fun (σ : Equiv.Perm (Fin n)) _ =>
      ((sum_pi n (fun k l => y k ^ l * cc n t l (σ k)) fun k => s1 k _).1.of_norm.hasSum.mul_left
        ((Equiv.Perm.sign σ : ℤ) : ℂ))
    refine hs_congr this (fun l => ?_) ?_
    · simp only [G]
      rw [← det_transpose, det_apply', mul_sum]
      exact sum_congr rfl fun σ _ => by simp only [prod_mul_distrib, transpose_apply, of_apply]; ring
    · exact sum_congr rfl fun σ _ => by
        rw [(sum_pi n (fun k l => y k ^ l * cc n t l (σ k)) fun k => s1 k _).2]; rfl
  have s4 := (eD_injective.hasSum_iff fun l hl => by
    obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 (mt mem_range_eD_of_injective hl)
    exact mul_eq_zero_of_right _ (det_zero_of_row_eq ab (by funext j; simp [e]))).2 s3
  have s5 := s4.prod_fiberwise (g := fun μ => alt (fun i => μ.1 i + (n - 1 - i)) y * oddOrthogonalCharacter μ.1 t) fun μ => by
    refine hs_congr (hasSum_fintype _) (fun _ => rfl) ?_
    have e : oddOrthogonalCharacter μ.1 t = (Matrix.of fun i j => cc n t (lamN μ i) j).det := by
      rw [oddOrthogonalCharacter]; congr 1; ext i j
      have := j.2
      simp only [of_apply, cc, shiftedWeight_cast]
      congr 2 <;> omega
    rw [alt, det_apply', sum_mul, e]
    refine sum_congr rfl fun σ _ => ?_
    have := det_permute σ (Matrix.of fun i j => cc n t (lamN μ i) j)
    simp only [Function.comp, G, eD, of_apply, ← shiftedWeight_cast, zpow_natCast]
    rw [mul_right_comm, ← this, mul_comm]; rfl
  obtain ⟨a, b⟩ := schur_alt hi h0
  refine hs_congr (s5.mul_right (alt (fun i => (n : ℤ) - 1 - i) y)⁻¹) (fun μ => ?_) ?_
  · rw [← b _ μ.2.1]; field_simp
  · simp only [s2]
    rw [show (Matrix.of fun k j : Fin n => (∏ a, (1 - t a * y k))⁻¹ * (y k ^ (n - 1 - j) - y k ^ (n + 1 + j))) =
      Matrix.of fun k j => (∏ a, (1 - t a * y k))⁻¹ *
        (Matrix.of fun k j : Fin n => y k ^ (n - 1 - j) - y k ^ (n + 1 + j)) k j from rfl, det_mul_column, denomC h0,
      Finset.prod_comm (f := fun a i => 1 - t a * y i), prod_inv_distrib]
    field_simp
theorem det_rows {A : Matrix (Fin n) (Fin n) ℂ} {B : Fin n → ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i) :
    ‖A.det‖ ≤ n.factorial * ∏ i, B i := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (∏ i, B i) fun σ _ => ?_).trans
    (by simp [Fintype.card_perm]))
  have : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [norm_mul, this, one_mul, norm_prod, ← Equiv.prod_comp σ B]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
theorem term_bd (t : ι → ℂ) {ρ r r' : ℝ} (h1 : ‖t‖ < ρ) (hρ : 1 ≤ ρ) (r0 : 0 ≤ r) (h2 : r < r') (h3 : r' ≤ 1) :
    ∃ C : ℝ, ∀ (μ : Dom n) (y : Fin n → ℂ), ‖y‖ ≤ r → ‖oddOrthogonalCharacter μ.1 t * schur μ.1 y‖ ≤ C * ∏ i, (ρ * r') ^ (μ.1 i).toNat := by
  obtain ⟨C, C0, hC⟩ := hc_geo (Fintype.card ι) (norm_nonneg t) h1
  obtain ⟨D, D0, hD⟩ := hc_geo n r0 h2
  have p : 0 < r' := r0.trans_lt h2
  have pρ : 0 < ρ := one_pos.trans_le hρ
  refine ⟨n.factorial * (2 * C * ρ ^ (n : ℤ)) ^ n * (n.factorial * (D * r' ^ (-n : ℤ)) ^ n), fun μ y hy => ?_⟩
  have a : ‖oddOrthogonalCharacter μ.1 t‖ ≤ n.factorial * ∏ i, (2 * C * ρ ^ (n : ℤ) * ρ ^ μ.1 i) := det_rows fun i j => by
    have k : ∀ e : ℤ, e ≤ n + μ.1 i → ‖hc t e‖ ≤ C * (ρ ^ (n : ℤ) * ρ ^ μ.1 i) := fun e he =>
      (hC t rfl (norm_le_pi_norm t) e).trans (mul_le_mul_of_nonneg_left
        (by rw [← zpow_add₀ pρ.ne']; exact zpow_le_zpow_right₀ hρ he) C0)
    have := j.2
    refine (norm_sub_le _ _).trans ((add_le_add (k _ (by omega)) (k _ (by omega))).trans (le_of_eq (by ring)))
  have yb : ∀ i, ‖y i‖ ≤ r := fun i => (norm_le_pi_norm y i).trans hy
  have b : ‖(Matrix.of fun i j : Fin n => hc y (μ.1 i - lastZ μ.1 - i + j)).det‖ ≤
      n.factorial * ∏ i, (D * r' ^ (-n : ℤ) * r' ^ (μ.1 i - lastZ μ.1)) := det_rows fun i j => by
    have := i.2
    refine (hD y (by simp) yb _).trans ?_
    rw [mul_assoc, ← zpow_add₀ p.ne']
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ p h3 (by omega)) D0
  have c : ‖(∏ i, y i) ^ lastZ μ.1‖ ≤ ∏ _i : Fin n, r' ^ lastZ μ.1 := by
    rw [norm_zpow, norm_prod, prod_zpow]
    exact zpow_le_zpow_left₀ μ.2.2 (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (yb i).trans h2.le)
  rw [norm_mul, schur, norm_mul]
  refine (mul_le_mul a (mul_le_mul c b (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans
    (le_of_eq ?_)
  have e : ∏ i, (ρ * r') ^ (μ.1 i).toNat = (∏ i, ρ ^ μ.1 i) * ((∏ _i : Fin n, r' ^ lastZ μ.1) *
      ∏ i, r' ^ (μ.1 i - lastZ μ.1)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (μ.nonneg i), ← zpow_add₀ p.ne', mul_zpow]; simp
  rw [e, prod_mul_distrib, prod_mul_distrib (f := fun _ => D * r' ^ (-n : ℤ))]
  simp only [prod_const, card_univ, Fintype.card_fin]; ring
theorem inHowe (n : ℕ) : InHowe n := by
  intro t y h
  set s := soEig t
  have s1 : 1 ≤ ‖s‖ := le_trans (by simp [s, soEig]) (norm_le_pi_norm s none)
  have sp : 0 < ‖s‖ := one_pos.trans_le s1
  have h1 : ‖y‖ < ‖s‖⁻¹ := (pi_norm_lt_iff (inv_pos.2 sp)).2 fun i => by
    have := (pi_norm_lt_iff one_pos).2 (show ∀ a, ‖(y i • s) a‖ < 1 from fun a => by simpa [mul_comm] using h a i)
    rwa [norm_smul, ← lt_div_iff₀ sp, one_div] at this
  obtain ⟨r, a1, a2⟩ := exists_between h1
  obtain ⟨r', a3, a4⟩ := exists_between a2
  have r0 : 0 ≤ r := (norm_nonneg y).trans a1.le
  have p : 0 < r' := r0.trans_lt a3
  obtain ⟨ρ, b1, b2⟩ := exists_between (show ‖s‖ < r'⁻¹ from (lt_inv_comm₀ sp p).2 a4)
  have q : ρ * r' < 1 := by rwa [← lt_div_iff₀ p, one_div]
  have q0 : 0 ≤ ρ * r' := mul_nonneg (sp.le.trans b1.le) p.le
  obtain ⟨C, hC⟩ := term_bd (n := n) s b1 (s1.trans b1.le) r0 a3 (a4.le.trans (inv_le_one_of_one_le₀ s1))
  have su : Summable fun μ : Dom n => C * ∏ i, (ρ * r') ^ (μ.1 i).toNat := by
    have := (sum_pi n (fun _ l => ((ρ * r' : ℝ) : ℂ) ^ l) fun _ => by
      simpa [abs_of_nonneg q0, -Complex.ofReal_mul] using summable_geometric_of_lt_one q0 q).1.comp_injective
      (i := fun (μ : Dom n) i => (μ.1 i).toNat) fun μ ν e => Subtype.ext (funext fun i => by
        have := congrFun e i; have := μ.nonneg i; have := ν.nonneg i; simp only at *; omega)
    refine (this.congr fun μ => ?_).mul_left C
    simp only [Function.comp, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg q0]
  have ct : ∀ μ : Dom n, Continuous fun y => oddOrthogonalCharacter μ.1 s * schur μ.1 y := fun μ => by
    refine continuous_const.mul (Continuous.mul (Continuous.zpow₀ (by fun_prop) _ fun _ => Or.inr μ.2.2)
      (Continuous.matrix_det (continuous_matrix fun i j => ?_)))
    simp only [of_apply, hc]
    split_ifs
    · exact MvPolynomial.continuous_eval _
    · exact continuous_const
  have nb : {z : Fin n → ℂ | ‖z‖ ≤ r} ∈ 𝓝 y := continuous_norm.continuousAt.eventually (ge_mem_nhds a1)
  have c1 := (continuousOn_tsum (s := {z | ‖z‖ ≤ r}) (fun μ => (ct μ).continuousOn) su hC).continuousAt nb
  have sm : Summable fun μ : Dom n => oddOrthogonalCharacter μ.1 s * schur μ.1 y := .of_norm_bounded su (hC · y a1.le)
  have nz : ∏ a, ∏ i, (1 - s a * y i) ≠ 0 := prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ e => by
    have := h a i
    rw [← sub_eq_zero.1 e] at this; simp at this
  have c2 : ContinuousAt (fun y : Fin n → ℂ => (∏ i, ∏ j ∈ Ici i, (1 - y i * y j)) / ∏ a, ∏ i, (1 - s a * y i)) y :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) nz
  have tt : Tendsto (fun (u : ℂ) (i : Fin n) => y i + u * (i + 1)) (𝓝[≠] 0) (𝓝 y) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have ne : ∀ a b : ℂ, b ≠ 0 → ∀ᶠ u in 𝓝[≠] (0 : ℂ), a + u * b ≠ 0 := fun a b hb => by
    by_cases e : a = 0
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa [e, hb] using hu
    · exact ((Continuous.tendsto' (f := fun u : ℂ => a + u * b) (by fun_prop) 0 a (by simp)).eventually_ne e).filter_mono
        nhdsWithin_le_nhds
  rw [← tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp tt) (c2.tendsto.comp tt) ?_]
  · exact sm.hasSum
  filter_upwards [tt.eventually nb, eventually_all.2 fun i : Fin n => ne (y i) (i + 1) (Nat.cast_add_one_ne_zero _),
    eventually_all.2 fun i : Fin n => eventually_all.2 fun j : Fin n => eventually_all.2 fun e : i ≠ j =>
      ne (y i - y j) (i - j) (sub_ne_zero.2 fun z => e (Fin.ext (by exact_mod_cast z)))] with u u1 u2 u3
  refine (howe_gen s (fun a i => ?_) (fun i j z => ?_) u2).tsum_eq
  · rw [norm_mul]
    calc _ ≤ ‖s‖ * r := mul_le_mul (norm_le_pi_norm s a) ((norm_le_pi_norm _ i).trans u1) (norm_nonneg _) sp.le
      _ < 1 := by rwa [mul_comm, ← lt_div_iff₀ sp, one_div]
  · by_contra e
    exact u3 i j e (by linear_combination z)
end WhittakerFunctionals
