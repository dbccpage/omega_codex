import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part03
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part09

open Matrix Fintype
noncomputable section
namespace JetModuleSystems.G
open AbcFoundations HeightLimitLattices FiniteLengthSystem

theorem laws {A : Arith} (dg : Degree A) : ∃ C, 1 ≤ C ∧ (∃ C₁ ≤ C, HtLaws dg C₁) ∧ ∃ C₂ ≤ C, LenLaws dg C₂ := by
  have T := tauLaws dg
  obtain ⟨_, H₀⟩ := htLaws₀ dg formLaws T
  obtain ⟨C₁, H⟩ := htLaws formLaws T H₀
  obtain ⟨C₂, Ln⟩ := lenLaws formLaws T H (morLaws formLaws A) (mapLaws formLaws A)
  exact ⟨max C₁ C₂, H.one_le.trans (le_max_left _ _), ⟨C₁, le_max_left _ _, H⟩, C₂, le_max_right _ _, Ln⟩

theorem low : LowStmt := fun {A} dg => by
  obtain ⟨-, -, ⟨C, -, H⟩, -⟩ := laws dg
  refine ⟨4 * C + 3, fun ι _ S Q k hS hQ hL => ?_⟩
  obtain ⟨u, hu, hb⟩ := MumfordTateTateForms.G.trf Q hQ k hL
  set l := Real.log (2 * card ι + 2) with hl
  have l0 : 0 ≤ l := log_nonneg' _
  have n0 : (0 : ℝ) ≤ card ι := Nat.cast_nonneg _
  have e1 : Real.exp (2 * k) * Real.exp (2 * (3 * l - k)) = (2 * card ι + 2) ^ 6 := by
    rw [← Real.exp_add, show 2 * k + 2 * (3 * l - k) = (6 : ℕ) * l by push_cast; ring, Real.exp_nat_mul, hl, Real.exp_log (by positivity)]
  have h1 := H.le_Ht (intCastMatrix₂ ℚ u) S (Real.exp (2 * (3 * l - k)) • Q) hS (hQ.smul (Real.exp_pos _)) hu fun x => by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (2 * k))
    have e : euc ι (HeightLimitLattices.re (intCastMatrix₂ ℚ u) *ᵥ x) = ∑ i, (∑ j, u i j * x j) ^ 2 := by simp [euclideanForm_apply, HeightLimitLattices.re, intCastMatrix₂, mulVec, dotProduct]
    rw [e, QuadraticMap.smul_apply, smul_eq_mul, ← mul_assoc, e1]
    refine (hb x).trans (mul_le_mul_of_nonneg_right ?_ (hQ.nonneg x))
    calc (card ι : ℝ) ^ 5 ≤ (2 * card ι + 2) ^ 5 := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [H.scale S Q _ hS hQ, ← two_mul] at h1
  have h2 := (tauLaws dg).int u S hS
  have h3 := dg.nonpos _ (Arith.word_map (intCastMatrix₂ ℚ u) hS)
  have h4 := mul_le_mul_of_nonneg_left (mu_two_mul (card ι)) (zero_le_one.trans H.one_le)
  have h5 : l * lg S ≤ mu (card ι) := by rw [mu, mul_comm]; exact mul_le_mul_of_nonneg_right (length_le_fintype_card S) l0
  nlinarith [h2.1, h2.2]

variable {A : Arith} {dg : Degree A} {C : ℝ} {ι : Type} [Fintype ι] {S : A.M.Sub ι} {Q q : Form ι}
omit [Fintype ι] in
theorem pos_add (hQ : Q.PosDef) (hq : ∀ y, 0 ≤ q y) (r : ℝ) : (Q + Real.exp r • q).PosDef :=
  posDef_add hQ fun y => mul_nonneg (Real.exp_pos _).le (hq y)
theorem len_nonneg (H : HtLaws dg C) (hS : A.Word S) (hQ : Q.PosDef) (hq : ∀ y, 0 ≤ q y) (r : ℝ) : 0 ≤ Len dg S Q q r := by
  have := H.mono S Q _ 0 hS hQ (pos_add hQ hq (2 * r)) fun y => by simpa using mul_nonneg (Real.exp_pos _).le (hq y)
  simpa [Len] using this
theorem len_le (H : HtLaws dg C) (hS : A.Word S) (hQ : Q.PosDef) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ Q y) {r : ℝ} (hr : 0 ≤ r) :
    Len dg S Q q r ≤ (r + 1) * card ι := by
  have := height_le_height_add_of_form_le H (h := r + 1) hS (pos_add hQ (fun y => (hq y).1) (2 * r)) hQ (by linarith) fun y => by
    have := seven_mul_exp_le_exp_add_one r
    have := one_le_exp_two_mul hr
    have := hQ.nonneg y
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul]
    nlinarith [(hq y).2]
  rw [Len]; linarith

theorem sup₁ (H : HtLaws dg C) (hS : A.Word S) (hQ : Q.PosDef) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ Q y) {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) :
    Len dg S Q q v + Len dg S Q q u ≤ Len dg S Q q (u + v) + (C + 1) * mu (card ι) := by
  have q0 := fun y => (hq y).1
  have ee : Real.exp (2 * u) ≤ Real.exp (2 * (u + v)) := Real.exp_le_exp.2 (by linarith)
  have h1 := H.submod S _ ((Real.exp (2 * (u + v)) - Real.exp (2 * u)) • q) (Real.exp (2 * u) • Q) hS (pos_add hQ q0 (2 * u))
    (fun y => mul_nonneg (sub_nonneg.2 ee) (q0 y)) fun y => mul_nonneg (Real.exp_pos _).le (hQ.nonneg y)
  rw [add_assoc Q, ← add_smul, add_sub_cancel] at h1
  have h2 := H.mono S _ _ (-u) hS (pos_add hQ q0 (2 * v)) (pos_add (pos_add hQ q0 (2 * (u + v))) hQ.nonneg (2 * u)) fun y => by
    have e1 : Real.exp (2 * -u) * Real.exp (2 * u) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (2 * -u) * Real.exp (2 * (u + v)) = Real.exp (2 * v) := by rw [← Real.exp_add]; congr 1; ring
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
    linarith [mul_nonneg (Real.exp_pos (2 * -u)).le (hQ.nonneg y)]
  have h3 := H.mono S _ _ (u + 1) hS (pos_add (pos_add hQ q0 (2 * u)) hQ.nonneg (2 * u)) hQ fun y => by
    have := seven_mul_exp_le_exp_add_one u
    have := one_le_exp_two_mul hu
    have := hQ.nonneg y
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul]
    nlinarith [(hq y).2]
  simp only [Len]
  linarith [length_le_mu S]

theorem sup : PartsDef36 := fun {A} dg => by
  obtain ⟨-, -, ⟨C, -, H⟩, -⟩ := laws dg
  refine ⟨C + 1, fun ι _ S Q q v R hS hQ hq hv hR => ⟨by simpa using sup₁ H hS hQ hq hv (sub_nonneg.2 hR), ?_⟩⟩
  have nn := len_nonneg H hS hQ fun y => (hq y).1
  have E0 : mu (card ι) ≤ (C + 1) * mu (card ι) := by nlinarith [mu_nonneg (card ι), H.one_le]
  have E1 := mu_nonneg (card ι)
  have s1 := fun u => sup₁ H hS hQ hq hv (u := u)
  set E := (C + 1) * mu (card ι)
  rcases hv.eq_or_lt with rfl | hv'
  · have := len_le H hS hQ hq le_rfl
    have := le_mu (card ι)
    nlinarith
  have key : ∀ (N : ℕ) (r : ℝ), N * v ≤ r → N * (Len dg S Q q v - E) ≤ Len dg S Q q r := by
    intro N
    induction N with
    | zero => intro r _; simpa using nn r
    | succ N ih =>
      intro r hr
      push_cast at hr ⊢
      have h0 : 0 ≤ N * v := by positivity
      have := s1 (r - v) (by linarith)
      rw [sub_add_cancel] at this
      linarith [ih (r - v) (by linarith)]
  have k1 := key ⌊R / v⌋₊ R ((le_div_iff₀ hv').1 (Nat.floor_le (div_nonneg (hv.trans hR) hv)))
  have k2 := (div_lt_iff₀ hv').1 (Nat.lt_floor_add_one (R / v))
  rcases le_total (Len dg S Q q v) E with h | h
  · nlinarith [nn R, nn v, mul_nonneg hv (nn R), mul_nonneg hv (nn v)]
  · have := mul_le_mul_of_nonneg_left k1 hv
    nlinarith [mul_nonneg hv (E1.trans E0)]

end JetModuleSystems.G
