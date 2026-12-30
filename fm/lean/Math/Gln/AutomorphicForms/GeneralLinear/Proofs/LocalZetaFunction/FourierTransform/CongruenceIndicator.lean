import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.CharactersOnBalls

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierFinitePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def tp (y : Mx n (v.adicCompletion k)) : Mx n (v.adicCompletion k) := fun a b => y b a
theorem norm_transpose_eq (y : Mx n (v.adicCompletion k)) : ‖tp y‖ = ‖y‖ :=
  le_antisymm ((nle _ (norm_nonneg _)).2 fun a b => (nle y (norm_nonneg _)).1 le_rfl b a) ((nle _ (norm_nonneg _)).2 fun a b => (nle (tp y) (norm_nonneg _)).1 le_rfl b a)
def IdentityMatrix : Mx n (v.adicCompletion k) := of.symm 1
theorem tp_sub_Id_eq_tp_sub (y : Mx n (v.adicCompletion k)) : tp y - IdentityMatrix = tp (y - IdentityMatrix) := by
  funext a b; simp [tp, IdentityMatrix, Matrix.one_apply, eq_comm]
theorem matrixPairing_identity_transpose (y : Mx n (v.adicCompletion k)) : pr IdentityMatrix (tp y) = (of y).trace := by
  simp [pr, IdentityMatrix, tp, Matrix.one_apply, Matrix.trace]
theorem pr_Id_eq_trace (x : Mx n (v.adicCompletion k)) : pr x IdentityMatrix = (of x).trace := by
  simp [pr, IdentityMatrix, Matrix.one_apply, Matrix.trace]

theorem fb_eq (μ : Measure (v.adicCompletion k)) (Ψ : Mx n (v.adicCompletion k) → ℂ) (y : Mx n (v.adicCompletion k)) :
    ConjTransposeFourierTransform v μ Ψ y = ∫ x, conj (Ψ x) * psi (ev v (pr x (tp y))) ∂muM μ n n := by
  unfold ConjTransposeFourierTransform LocalMatrixFourierTransform₂
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj]; rfl

variable {χ : v.adicCompletion k → ℂ} {ρ : ℝ}

theorem chi_neg (h : Chr χ ρ) (hn : ∀ s, ‖χ s‖ = 1) (s : v.adicCompletion k) : conj (χ s) = χ (-s) := by
  rw [← Complex.inv_eq_conj (hn s)]
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  rw [← h.add, add_neg_cancel]
  exact h.one 0 (by rw [norm_zero]; exact h.pos.le)

theorem character_trivial_on_ball_iff (Bs : AdeleComponentProperties k) (h : Chr χ ρ) {t : v.adicCompletion k} (ht : t ≠ 0) (y : Mx n (v.adicCompletion k)) :
    (∀ x : Mx n (v.adicCompletion k), ‖x‖ ≤ ‖t‖ → χ (pr x y) = 1) ↔ ‖y‖ ≤ ρ / ‖t‖ := by
  have tp := norm_pos_iff.2 ht
  constructor
  · intro hx
    by_contra hc
    rw [nle _ (div_nonneg h.pos.le tp.le)] at hc
    push Not at hc
    obtain ⟨a, b, hab⟩ := hc
    obtain ⟨x, h1, h2⟩ := nontriv h (c := t) le_rfl (y := y) (a := a) (b := b) (by rw [norm_mul]; rwa [div_lt_iff₀' tp] at hab)
    exact h2 (hx x h1)
  · intro hy x hx
    exact triv Bs h hx (by rwa [le_div_iff₀' tp] at hy)

theorem character_trivial_on_dual_ball_iff (Bs : AdeleComponentProperties k) (h : Chr χ ρ) {t : v.adicCompletion k} (ht : t ≠ 0) (ht1 : ‖t‖ < 1) (z : Mx n (v.adicCompletion k)) :
    (∀ x : Mx n (v.adicCompletion k), ‖x‖ ≤ ρ / ‖t‖ → χ (pr x z) = 1) ↔ ‖z‖ ≤ ‖t‖ := by
  have tp := norm_pos_iff.2 ht
  constructor
  · intro hx
    by_contra hc
    rw [nle _ tp.le] at hc
    push Not at hc
    obtain ⟨a, b, hab⟩ := hc
    set w := z a b / t with hw
    have w1 : 1 < ‖w‖ := by rw [hw, norm_div, one_lt_div tp]; exact hab
    obtain ⟨c, c1, c2⟩ : ∃ c : v.adicCompletion k, ‖c‖ ≤ ρ ∧ ρ < ‖c * w‖ := by
      by_contra hcc
      push Not at hcc
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h.pos ht1
      have ind : ∀ j : ℕ, ‖t ^ m * w ^ j‖ ≤ ρ := by
        intro j
        induction j with
        | zero => rw [pow_zero, mul_one, norm_pow]; exact hm.le
        | succ j ih => rw [pow_succ, ← mul_assoc]; exact hcc _ ih
      have p0 : 0 < ‖t ^ m‖ := norm_pos_iff.2 (pow_ne_zero _ ht)
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (ρ / ‖t ^ m‖) w1
      have := ind j
      rw [norm_mul, norm_pow w] at this
      rw [div_lt_iff₀' p0] at hj
      exact absurd this (not_le.2 hj)
    obtain ⟨x, h1, h2⟩ := nontriv h (r := ρ / ‖t‖) (c := c / t) (y := z) (a := a) (b := b) (by rw [norm_div]; exact div_le_div_of_nonneg_right c1 tp.le)
      (by rw [div_mul_eq_mul_div, mul_div_assoc]; exact c2)
    exact h2 (hx x h1)
  · intro hz x hx
    refine triv Bs h hx ?_
    calc ρ / ‖t‖ * ‖z‖ ≤ ρ / ‖t‖ * ‖t‖ := mul_le_mul_of_nonneg_left hz (div_nonneg h.pos.le tp.le)
      _ = ρ := div_mul_cancel₀ _ tp.ne'

theorem two (Bs : AdeleComponentProperties k) (hn : ∀ s : Ad k, ‖psi s‖ = 1) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    (h : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {t : v.adicCompletion k} (ht : t ≠ 0) (ht1 : ‖t‖ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ (ConjTransposeFourierTransform v μ (fun x : Mx n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖t‖ then 1 else 0) = fun y => c₁ * TruncatedTraceCharacter₂ v n (ρ / ‖t‖) y) ∧
      ConjTransposeFourierTransform v μ (TruncatedTraceCharacter₂ v n (ρ / ‖t‖)) = fun y => if ‖y - of.symm 1‖ ≤ ‖t‖ then (c₂ : ℂ) else 0 := by
  have tp0 := norm_pos_iff.2 ht
  have i0 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := inferInstance
  have i2 : (muM μ n n).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  refine ⟨_, _, vol_pos (n := n) μ tp0, vol_pos (n := n) μ (div_pos h.pos tp0), ?_, ?_⟩
  · funext y
    rw [fb_eq, ← integral_add_right_eq_self _ (IdentityMatrix : Mx n (v.adicCompletion k))]
    have e : ∀ x : Mx n (v.adicCompletion k), conj (if ‖x + IdentityMatrix - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0) * psi (ev v (pr (x + IdentityMatrix) (tp y))) =
        ((if ‖x‖ ≤ ‖t‖ then (1 : ℂ) else 0) * psi (ev v (pr x (tp y)))) * psi (ev v (of y).trace) := by
      intro x
      have : x + IdentityMatrix - of.symm 1 = x := add_sub_cancel_right x _
      rw [this, matrixPairing_add, h.add, matrixPairing_identity_transpose]
      split_ifs <;> simp
    simp only [e]
    rw [integral_mul_const, integral_character_closedBall Bs μ h tp0.le]
    simp only [character_trivial_on_ball_iff Bs h ht, norm_transpose_eq, TruncatedTraceCharacter₂]
    split_ifs <;> simp
  · funext y
    rw [fb_eq]
    have e : ∀ x : Mx n (v.adicCompletion k), conj (TruncatedTraceCharacter₂ v n (ρ / ‖t‖) x) * psi (ev v (pr x (tp y))) = (if ‖x‖ ≤ ρ / ‖t‖ then (1 : ℂ) else 0) * psi (ev v (pr x (tp y - IdentityMatrix))) := by
      intro x
      unfold TruncatedTraceCharacter₂
      split_ifs
      · rw [one_mul, chi_neg h (fun s => hn _), ← h.add, matrixPairing_sub_right, pr_Id_eq_trace]
        congr 2; ring
      · simp
    simp only [e]
    rw [integral_character_closedBall Bs μ h (div_pos h.pos tp0).le]
    simp only [character_trivial_on_dual_ball_iff Bs h ht ht1, tp_sub_Id_eq_tp_sub, norm_transpose_eq]
    rfl

end GeneralLinearForms.Proofs₂.FourierFinitePlace
