import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.RankNullity

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype Obj
variable {A : Arith} {dg : Degree A} {C : ℝ} {κ ρ : Type} [Fintype κ] [Fintype ρ]

theorem len_le_card (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (M : MorLaws A) {X : Obj A κ} {r : ℝ}
    (hX : X.IsAdmissibleObject) (r0 : 0 ≤ r) : X.len dg r ≤ r * card κ + 23 * C * mu (X.n + card κ) := by
  classical
  have hT : (top A κ).IsAdmissibleObject := M.admissible_plain Arith.word_top
  have a := len_mono F T H hX hT zero_le_one (M.top r hX)
  have b := height_le_height_add_of_form_le H (h := r + 1) hT.word (posDef_add_smul_normSqForm hT.pos (Real.exp_pos (2 * r)).le (top A κ).a) hT.pos (by linarith)
    fun x => le_exp_add_one_mul_of_le_seven (hT.pos.nonneg x) (c := 2) (by norm_num) <| by
      rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, normSqForm_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hT.le x) (Real.exp_pos (2 * r)).le,
        le_mul_of_one_le_left (hT.pos.nonneg x) (one_le_exp_two_mul r0)]
  have b' : (top A κ).len dg r ≤ (r + 1) * card κ := sub_le_iff_le_add'.2 b
  rw [show (top A κ).n = card κ from rfl, er] at a
  have C1 := H.one_le
  have m₁ := le_mu (X.n + card κ)
  have m₂ : (card κ : ℝ) ≤ (X.n + card κ : ℕ) := by exact_mod_cast Nat.le_add_left _ _
  have m₃ := mul_le_mul_of_nonneg_left m₁ (show 0 ≤ C by linarith)
  have m₄ := le_mul_of_one_le_left (mu_nonneg (X.n + card κ)) C1
  linarith

def heavy (X : Obj A κ) (b : Matrix ρ X.ι ℝ) : Obj A κ := { ι := X.ι, S := X.S, Q := X.Q + normSqForm b, a := X.a }

theorem objectLength_le_weighted_add (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (M : MorLaws A) {X : Obj A κ} {r : ℝ}
    (b : Matrix ρ X.ι ℝ) (hX : X.IsAdmissibleObject) (r0 : 0 ≤ r) :
    X.len dg r ≤ (heavy X b).len dg r + r * card ρ + 25 * C * mu (X.n + card ρ) := by
  have E0 := (Real.exp_pos (2 * r)).le
  have E1 := one_le_exp_two_mul r0
  have p1 := posDef_add_smul_normSqForm hX.pos E0 X.a
  have b0 : ∀ x, 0 ≤ normSqForm b x := fun x => euclideanForm_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : Form X.ι, ∀ x, q x = Real.exp (2 * r) * X.Q x - Real.exp (2 * r) * euc κ (X.a *ᵥ x) :=
    ⟨Real.exp (2 * r) • X.Q - Real.exp (2 * r) • normSqForm X.a, fun _ => rfl⟩
  have q0 : ∀ x, 0 ≤ q x := fun x => by
    rw [hq]; linarith [mul_le_mul_of_nonneg_left (hX.le x) E0]
  have pN := posDef_add (posDef_add p1 b0) q0
  have s := H.submod X.S _ _ _ hX.word p1 b0 q0
  have a := H.mono X.S _ _ (r + 1) hX.word (posDef_add p1 q0) hX.pos fun x =>
    le_exp_add_one_mul_of_le_seven (hX.pos.nonneg x) (c := 2) (by norm_num) <| by
      simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, normSqForm_apply, smul_eq_mul, hq]
      linarith [le_mul_of_one_le_left (hX.pos.nonneg x) E1]
  have hZ : Obj.IsAdmissibleObject (⟨X.ι, X.S, X.Q + Real.exp (2 * r) • normSqForm X.a + normSqForm b + q, b⟩ : Obj A ρ) :=
    ⟨hX.word, pN, fun x => by
      change euc ρ (b *ᵥ x) ≤ (X.Q + Real.exp (2 * r) • normSqForm X.a) x + euc ρ (b *ᵥ x) + q x
      linarith [p1.nonneg x, q0 x]⟩
  have z : HeightForForm dg X.S (X.Q + Real.exp (2 * r) • normSqForm X.a + normSqForm b + q + Real.exp (2 * r) • normSqForm b) -
      HeightForForm dg X.S (X.Q + Real.exp (2 * r) • normSqForm X.a + normSqForm b + q) ≤ r * card ρ + 23 * C * mu (X.n + card ρ) :=
    len_le_card F T H M hZ r0
  have c := H.mono X.S _ _ (-r) hX.word (posDef_add hX.pos b0) (posDef_add_smul_normSqForm pN E0 b) fun x => by
    rw [mul_neg, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, normSqForm_apply, smul_eq_mul, hq]
    linarith [hX.pos.nonneg x, euclideanForm_nonneg (b *ᵥ x)]
  have e : (heavy X b).len dg r = HeightForForm dg X.S (X.Q + Real.exp (2 * r) • normSqForm X.a + normSqForm b) - HeightForForm dg X.S (X.Q + normSqForm b) := by
    rw [add_right_comm]; rfl
  have C1 := H.one_le
  have m₀ := mu_mono (Nat.le_add_right X.n (card ρ))
  have m₁ : lg X.S ≤ mu X.n := (length_le_fintype_card X.S).trans (le_mu X.n)
  have m₃ : C * mu (card X.ι) ≤ _ := mul_le_mul_of_nonneg_left m₀ (show 0 ≤ C by linarith)
  have m₄ := le_mul_of_one_le_left (mu_nonneg (X.n + card ρ)) C1
  rw [e, len]
  linarith

theorem len_off (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (M : MorLaws A) {X Y : Obj A κ}
    {b : Matrix ρ X.ι ℝ} {r h : ℝ} (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) (r0 : 0 ≤ r) (m : MorOn r h X Y b) :
    ∃ X' : Obj A κ, X'.IsAdmissibleObject ∧ X'.n = X.n ∧ Mor r 0 X' X ∧ Mor r (h + 1) X' Y ∧
      X.len dg r ≤ X'.len dg r + r * card ρ + 25 * C * mu (X.n + card ρ) := by
  classical
  obtain ⟨φ, hφ, near⟩ := m
  have G0 : 0 < 2 * Real.exp (2 * h) := by positivity
  obtain ⟨P, hP⟩ : ∃ P : Form X.ι, ∀ x, P x = (2 * Real.exp (2 * h))⁻¹ * (Y.Q (re φ *ᵥ x) +
      Real.exp (2 * r) * euc κ (X.a *ᵥ x - Y.a *ᵥ (re φ *ᵥ x))) :=
    ⟨(2 * Real.exp (2 * h))⁻¹ • (pull (re φ) Y.Q + Real.exp (2 * r) • normSqForm (X.a - Y.a * re φ)), fun x => by
      simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, normSqForm_apply, pull_apply, smul_eq_mul, sub_mulVec,
        mulVec_mulVec]⟩
  obtain ⟨R, R0, hR⟩ := F.heavy X.Q P b hX.pos fun x hx => by
    rw [hP, inv_mul_le_iff₀ G0]
    linarith [(near x hx).1, (near x hx).2]
  have eQ : ∀ x : X.ι → ℝ, (heavy X (√R • b)).Q x = X.Q x + R * euc ρ (b *ᵥ x) := fun x => by
    change X.Q x + euc ρ ((√R • b) *ᵥ x) = _
    rw [smul_mulVec, QuadraticMap.map_smul, Real.mul_self_sqrt R0.le, smul_eq_mul]
  have z : ∀ x, 0 ≤ R * euc ρ (b *ᵥ x) := fun x => mul_nonneg R0.le (euclideanForm_nonneg _)
  have ok : (heavy X (√R • b)).IsAdmissibleObject :=
    ⟨hX.word, posDef_add hX.pos fun x => euclideanForm_nonneg _, fun x =>
      ((hX.le x).trans (le_add_of_nonneg_right (z x))).trans (eQ x).ge⟩
  have up : ∀ {c : ℝ} (x : X.ι → ℝ), c ≤ Real.exp (2 * 0) * X.Q x → c ≤ Real.exp (2 * 0) * (heavy X (√R • b)).Q x :=
    fun x l => l.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (z x)).trans (eQ x).ge)
      (Real.exp_pos _).le)
  obtain ⟨ψ, hψ, nψ⟩ := M.refl r hX
  refine ⟨heavy X (√R • b), ok, rfl, ⟨ψ, hψ, fun x => ⟨up x (nψ x).1, up x (nψ x).2⟩⟩, ⟨φ, hφ, fun (x : X.ι → ℝ) => ?_⟩,
    objectLength_le_weighted_add F T H M _ hX r0⟩
  have l := hR x
  rw [hP, inv_mul_le_iff₀ G0] at l
  have y₁ := hY.pos.nonneg (re φ *ᵥ x)
  have y₂ := mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (X.a *ᵥ x - Y.a *ᵥ (re φ *ᵥ x)))
  have y₃ := mul_nonneg (Real.exp_pos (2 * h)).le (z x)
  constructor
  · refine le_exp_add_one_mul_of_le_seven (ok.pos.nonneg x) (c := 4) (by norm_num) ?_
    erw [eQ]
    change Y.Q (re φ *ᵥ x) ≤ _
    linarith
  · refine le_exp_add_one_mul_of_le_seven (ok.pos.nonneg x) (c := 4) (by norm_num) ?_
    erw [eQ]
    change Real.exp (2 * r) * euc κ (X.a *ᵥ x - Y.a *ᵥ (re φ *ᵥ x)) ≤ _
    linarith

end HeightLimitLattices
