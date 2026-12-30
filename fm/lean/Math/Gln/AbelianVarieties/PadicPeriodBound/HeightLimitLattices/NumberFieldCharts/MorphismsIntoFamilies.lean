import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.StableHull

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype NumberField Classical
variable {A : Arith} {L : Type} [Field L] [NumberField L]

theorem plain_a {κ : Type} [Fintype κ] (S : A.M.Sub κ) (x : (Obj.plain S).ι → ℝ) : (Obj.plain S).a *ᵥ x = x :=
  Matrix.one_mulVec (m := κ) x

theorem field_ext_fam (F : FormLaws) (K : ChartLaws L) :
    ∀ G [Fintype G] {P} [Fintype P] (σ : P → L →+* ℂ) (S : A.M.Sub G) (r : ℝ), Places σ →
    Obj.Mor r 1 (redL σ (ext L S)) (Obj.plain (fam fun _ => S)) := by
  intro G _ P _ σ S r hσ
  obtain ⟨δ, hδ, h⟩ := F.small (EmbeddingNormSqForm L G) (euc (G × (P × Bool))) (min 1 (Real.exp (-(2 * r)))) (K.pos G)
    (lt_min one_pos (Real.exp_pos _))
  choose c hc using fun (p : P × Bool) (b : B L) => exists_rat_near (realOrImaginaryPart p.2 (σ p.1 (integralBasis L b))) hδ
  let φ : Matrix (G × (P × Bool)) (G × B L) ℚ := Matrix.of fun p q => if p.1 = q.1 then c p.2 q.2 else 0
  refine ⟨φ, pi_map_le φ _ _ fun p b => map_diag_le (c p b) S, fun (x : G × B L → ℝ) => ?_⟩
  have h1 := h (embM σ G - re φ) (fun p q => by
    by_cases e : p.1 = q.1
    · simpa [embM, re, φ, e] using (hc p.2 q.2).le
    · simpa [embM, re, φ, e] using hδ.le) x
  rw [Matrix.sub_mulVec] at h1
  have q0 := (K.pos G).nonneg x
  have h2 := K.le G σ hσ x
  have h3 := sub_le_two euclideanForm_nonneg (embM σ G *ᵥ x) (embM σ G *ᵥ x - re φ *ᵥ x)
  rw [sub_sub_cancel] at h3
  have h4 := h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) q0)
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) q0))
    (Real.exp_pos (2 * r)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
  have h6 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * 1)) q0
  constructor
  · change euc _ (re φ *ᵥ x) ≤ _ * EmbeddingNormSqForm L G x
    linarith
  · rw [plain_a]
    change _ * euc _ (embM σ G *ᵥ x - re φ *ᵥ x) ≤ _ * EmbeddingNormSqForm L G x
    linarith

theorem near_of {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Obj A κ) (Y : Obj A κ') (t : Matrix κ' κ ℝ)
    (φ : Matrix Y.ι X.ι ℚ) (x : X.ι → ℝ) (z : κ' → ℝ) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (q0 : 0 ≤ X.Q x)
    (h1 : euc κ' (t *ᵥ (X.a *ᵥ x) - z) ≤ Real.exp (2 * (h - r)) * X.Q x)
    (h2 : euc κ' (z - Y.a *ᵥ (re φ *ᵥ x)) ≤ Real.exp (-(2 * r)) * X.Q x)
    (h3 : Y.Q (re φ *ᵥ x) ≤ X.Q x + 2 * euc κ' (Y.a *ᵥ (re φ *ᵥ x))) : Obj.Near r (h + 2) (X.map t) Y φ x := by
  change Y.Q (re φ *ᵥ x) ≤ _ * (X.Q x + euc κ' ((t * X.a) *ᵥ x)) ∧
    _ * euc κ' ((t * X.a) *ᵥ x - Y.a *ᵥ (re φ *ᵥ x)) ≤ _ * (X.Q x + euc κ' ((t * X.a) *ᵥ x))
  rw [← Matrix.mulVec_mulVec]
  generalize t *ᵥ (X.a *ᵥ x) = u at *
  generalize Y.a *ᵥ (re φ *ᵥ x) = v at *
  generalize X.Q x = q at *
  have a1 := add_le_two euclideanForm_nonneg (u - z) (z - v)
  rw [sub_add_sub_cancel] at a1
  have a2 := sub_le_two euclideanForm_nonneg u (u - v)
  rw [sub_sub_cancel] at a2
  have b1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * r)).le
  have b2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * r)).le
  have b3 := mul_le_mul_of_nonneg_left a1 (Real.exp_pos (2 * r)).le
  rw [← mul_assoc, ← Real.exp_add] at b1 b2
  rw [add_neg_cancel, Real.exp_zero] at b2
  rw [show 2 * r + 2 * (h - r) = 2 * h by ring] at b1
  have e1 : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
  have e2 : 1 ≤ Real.exp (2 * r) := Real.one_le_exp (by linarith)
  have e3 : 17 * Real.exp (2 * h) ≤ Real.exp (2 * (h + 2)) := by
    rw [show 2 * (h + 2) = 1 + 1 + (1 + 1) + 2 * h by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have c : 6 ≤ Real.exp (1 + 1) := by rw [Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
    rw [Real.exp_add]; nlinarith
  have u0 := euclideanForm_nonneg u
  have c1 := mul_le_mul_of_nonneg_right e3 (add_nonneg q0 u0)
  have c2 := mul_le_mul_of_nonneg_right e1 q0
  have c3 := mul_le_mul_of_nonneg_right e1 u0
  have c4 := mul_le_mul_of_nonneg_right e2 (euclideanForm_nonneg (u - v))
  constructor <;> linarith

theorem realImagPart_sum_real_mul {N : Type} [Fintype N] (e : Bool) (z : N → ℂ) (q : N → ℝ) :
    realOrImaginaryPart e (∑ n, q n * z n) = ∑ n, q n * realOrImaginaryPart e (z n) := by
  cases e <;> simp [realOrImaginaryPart]

theorem field_off_fam (F : FormLaws) (_K : ChartLaws L) :
    ∀ {G G' P ρ N : Type} [Fintype G] [Fintype G'] [Fintype P] [Fintype ρ] [Fintype N]
    (u : P → N → Matrix G' G ℚ) (c : P → N → ℂ) (S : P → A.M.Sub G) (S' : P → A.M.Sub G')
    (t : Matrix (G' × (P × Bool)) (G × (P × Bool)) ℝ) (b : Matrix ρ (G × (P × Bool)) ℝ) (r h : ℝ), 0 ≤ r → 0 ≤ h →
    (∀ p n, (S p).map (u p n) ≤ S' p) →
    (∀ v, b *ᵥ v = 0 → euc _ ((t - realMatrixOfComplexFamily fun p => ∑ n, c p n • (u p n).map fun q => (q : ℂ)) *ᵥ v) ≤
      Real.exp (2 * (h - r)) * euc _ v) →
    Obj.MorOn r (h + 2) ((Obj.plain (fam S)).map t) (Obj.plain (fam S')) b := by
  intro G G' P ρ N _ _ _ _ _ u c S S' t b r h hr hh hu ht
  obtain ⟨δ, hδ, hs⟩ := F.small (euc (G × (P × Bool))) (euc (G' × (P × Bool))) (Real.exp (-(2 * r))) euclideanForm_posDef
    (Real.exp_pos _)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range fun w : P × G' × G => ∑ n, |(u w.1 n w.2.1 w.2.2 : ℝ)|
  have hδ' : 0 < δ / (|M| + 1) := by positivity
  choose c' hc using fun (p : P × Bool) (e : Bool) (n : N) =>
    exists_rat_near (realOrImaginaryPart p.2 (c p.1 n * (if e then Complex.I else 1))) hδ'
  let φ : Matrix (G' × (P × Bool)) (G × (P × Bool)) ℚ :=
    Matrix.of fun p q => if p.2.1 = q.2.1 then ∑ n, c' p.2 q.2.2 n * u p.2.1 n p.1 q.1 else 0
  refine ⟨φ, pi_map_le φ _ _ fun p q => ?_, fun (x : G × (P × Bool) → ℝ) (hx : b *ᵥ x = 0) => ?_⟩
  · by_cases e : p.1 = q.1
    · refine le_trans (le_of_eq ?_) (map_sum_le (c' p q.2) (u p.1) (S p.1) _ (hu p.1))
      rw [← e]
      congr 1
      ext; simp [φ, e, Matrix.sum_apply]
    · refine le_trans (le_of_eq ?_) bot_le
      rw [← PP.Sub.map_zero_matrix (S q.1)]
      congr 1
      ext; simp [φ, e]
  have h1 := hs ((realMatrixOfComplexFamily fun p => ∑ n, c p n • (u p n).map fun q => (q : ℂ)) - re φ) (fun p q => by
    by_cases e : p.2.1 = q.2.1
    · have e1 : (realMatrixOfComplexFamily fun p => ∑ n, c p n • (u p n).map fun q => (q : ℂ)) p q =
          ∑ n, (u p.2.1 n p.1 q.1 : ℝ) * realOrImaginaryPart p.2.2 (c p.2.1 n * (if q.2.2 then Complex.I else 1)) := by
        rw [← realImagPart_sum_real_mul, realMatrixOfComplexFamily, if_pos e, Matrix.sum_apply, Finset.sum_mul]
        congr 2
        funext n
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_ratCast]
        ring
      have e2 : re φ p q = ∑ n, (u p.2.1 n p.1 q.1 : ℝ) * c' p.2 q.2.2 n := by
        simp only [re, φ, Matrix.map_apply, Matrix.of_apply, if_pos e]
        simp [mul_comm]
      rw [Matrix.sub_apply, e1, e2, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ n, |(u p.2.1 n p.1 q.1 : ℝ)| * (δ / (|M| + 1)) := Finset.sum_le_sum fun n _ => by
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left (hc _ _ n).le (abs_nonneg _)
        _ ≤ (|M| + 1) * (δ / (|M| + 1)) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ hδ'.le
            have := hM ⟨(p.2.1, p.1, q.1), rfl⟩
            exact this.trans (by linarith [le_abs_self M])
        _ = δ := by field_simp
    · simpa [realMatrixOfComplexFamily, re, φ, e] using hδ.le) x
  have h2 := ht x hx
  rw [Matrix.sub_mulVec] at h1 h2
  refine near_of (Obj.plain (fam S)) (Obj.plain (fam S')) t φ x
    ((realMatrixOfComplexFamily fun p => ∑ n, c p n • (u p n).map fun q => (q : ℂ)) *ᵥ x) hr hh (euclideanForm_nonneg x) ?_ ?_ ?_
  · erw [plain_a]; exact h2
  · erw [plain_a]; exact h1
  · erw [plain_a]
    change euc _ (re φ *ᵥ x) ≤ euc _ x + 2 * euc _ (re φ *ᵥ x)
    linarith [euclideanForm_nonneg x, euclideanForm_nonneg (re φ *ᵥ x)]

end HeightLimitLattices
