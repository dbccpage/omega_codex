import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.OneParameterSubgroups

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def kp (e : CharacterEntry) (n : ℕ) (c : 𝕜) : ℂ := (e.1 * (RCLike.im c * I) + e.2 * (dd 𝕜 * RCLike.re c : ℝ)) + (-(n : ℂ) / 2) * (dd 𝕜 * RCLike.re c : ℝ)

theorem archimedeanChar_apply_one (e : CharacterEntry) : ch e (1 : 𝕜ˣ) = 1 := by simp [ArchimedeanWhittaker.ch, cc, md]
theorem mp_one (s : ℂ) : mp (1 : 𝕜) s = 1 := by simp [mp, md]

theorem det_d {m : ℕ} {E : ℝ → Matrix (Fin m) (Fin m) 𝕜} {A : Matrix (Fin m) (Fin m) 𝕜} (h0 : E 0 = 1)
    (hE : ∀ a b, HasDerivAt (fun u => E u a b) (A a b) 0) : HasDerivAt (fun u => (E u).det) A.trace 0 := by
  simp only [Matrix.det_apply]
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (σ : Equiv.Perm (Fin m)) _ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hE (σ i) i)).const_smul (Equiv.Perm.sign σ))
  refine h1.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp [h0, Matrix.trace]
  · intro σ _ hσ
    rw [Finset.sum_eq_zero, smul_zero]
    intro i _
    have : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra hc
      push Not at hc
      apply hσ
      ext j
      by_cases hj : j = i
      · subst hj
        by_contra hk
        have h2 := hc (σ j) (fun e => hk (by rw [Equiv.Perm.one_apply]; exact congrArg Fin.val e))
        exact hk (by rw [Equiv.Perm.one_apply]; exact congrArg Fin.val (σ.injective h2))
      · rw [hc j hj]; rfl
    obtain ⟨j, hj, hj2⟩ := this
    rw [Finset.prod_eq_zero (i := j) (by simp [hj]) (by simp [h0, hj2]), zero_smul]
  · simp

section
variable (k1b : LieDerivativeRules) (k1c : ChainRuleAlongCurve) {M : List CharacterEntry} {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries M) {φ : GL (Fin n) 𝕜 → ℂ} (hφ : Sm φ)
  {β : (Fin n → 𝕜) → ℂ} (hβ : Differentiable ℝ β)
  (hres : ∀ h x, F (up n.le_succ h * sg (n + 1) * ur x) = β x * φ h * mp h.val.det (1 / 2))
include k1c hF hres

theorem D1 (hφ : Sm φ) (h : GL (Fin n) 𝕜) (x : Fin n → 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    li ((sg (n + 1) * ur x)⁻¹.val * Q1 A * (sg (n + 1) * ur x).val) F (up n.le_succ h * (sg (n + 1) * ur x)) =
      β x * (li A φ h + φ h * (1 / 2 * (dd 𝕜 * RCLike.re A.trace : ℝ))) * mp h.val.det (1 / 2) := by
  have c1 := curve k1c hF.1 (up n.le_succ h) (sg (n + 1) * ur x) (E1 A) (Q1 A) (E1_0 A) (E1_d A)
  have c2 := curve k1c hφ h 1 (fun u => ex ((u : 𝕜) • A)) A (by apply Units.ext; simp [ex]) (MatrixDerivatives.exp_entry A)
  simp only [inv_one, Units.val_one, Matrix.one_mul, mul_one] at c2
  have c3 := mp_d (det_d (E := fun u : ℝ => (ex ((u : 𝕜) • A)).val) (by simp [ex]) (MatrixDerivatives.exp_entry A)) (by simp [ex]) (c := h.val.det) (by
    have := h.isUnit; rw [Matrix.isUnit_iff_isUnit_det] at this; exact this.ne_zero) (1 / 2)
  have e : (fun u => F (up n.le_succ h * E1 A u * (sg (n + 1) * ur x))) = fun u : ℝ => β x * φ (h * ex ((u : 𝕜) • A)) * mp (h.val.det * (ex ((u : 𝕜) • A)).val.det) (1 / 2) := by
    ext u
    rw [V1, ← mul_assoc, hres, Units.val_mul, Matrix.det_mul]
  rw [e] at c1
  have c4 := (c2.const_mul (β x)).mul c3
  refine c1.unique (c4.congr_deriv ?_)
  simp [ex]; ring

theorem D2 (h : GL (Fin n) 𝕜) (x : Fin n → 𝕜) (b : Fin n → 𝕜) :
    li ((sg (n + 1) * ur x)⁻¹.val * Q2 b * (sg (n + 1) * ur x).val) F (up n.le_succ h * (sg (n + 1) * ur x)) = 0 := by
  have c1 := curve k1c hF.1 (up n.le_succ h) (sg (n + 1) * ur x) (E2 b) (Q2 b) (E2_0 b) (E2_d b)
  have e : (fun u => F (up n.le_succ h * E2 b u * (sg (n + 1) * ur x))) = fun _ => F (up n.le_succ h * (sg (n + 1) * ur x)) := by
    ext u
    have := hF.2 (E2 (h.val *ᵥ b) u) (fun _ => 1) (up n.le_succ h * (sg (n + 1) * ur x)) (E2_uni _ _)
    have d1 : dg (fun _ : Fin (n + 1) => (1 : 𝕜ˣ)) = 1 := by apply Units.ext; simp [dg]
    rw [d1, mul_one] at this
    rw [V2, mul_assoc, this]
    simp [archimedeanChar_apply_one, mp_one]
  rw [e] at c1
  exact c1.unique (hasDerivAt_const _ _)

theorem D3 (h : GL (Fin n) 𝕜) (x : Fin n → 𝕜) (c : 𝕜) :
    li ((sg (n + 1) * ur x)⁻¹.val * Q3 c * (sg (n + 1) * ur x).val) F (up n.le_succ h * (sg (n + 1) * ur x)) =
      kp (M.getD n 0) n c * F (up n.le_succ h * (sg (n + 1) * ur x)) := by
  have c1 := curve k1c hF.1 (up n.le_succ h) (sg (n + 1) * ur x) (E3 c) (Q3 c) (scalarOneParameter_zero c) (hasDerivAt_scalarOneParameter_entry c)
  have e : (fun u => F (up n.le_succ h * E3 c u * (sg (n + 1) * ur x))) =
      fun u => ch (M.getD n 0) (eu c u) * mp (1 * (eu c u).val) (-(n : ℂ) / 2) * F (up n.le_succ h * (sg (n + 1) * ur x)) := by
    ext u
    have := hF.2 1 (lc (eu c u) fun _ => 1) (up n.le_succ h * (sg (n + 1) * ur x)) (by intro a b _; simp [Matrix.one_apply])
    rw [one_mul] at this
    rw [V3, mul_assoc, E3, this, Fin.prod_univ_castSucc]
    simp only [lc_c, lc_l, archimedeanChar_apply_one, Units.val_one, mp_one, mul_one, Finset.prod_const_one, one_mul, Fin.val_last]
    congr 3
    push_cast; ring
  rw [e] at c1
  have c2 := ((hasDerivAt_archimedeanChar_comp (hasDerivAt_eu_val_zero c) (expUnit_zero₅ c) (M.getD n 0)).mul (mp_d (hasDerivAt_eu_val_zero c) (by simp [expUnit_zero₅]) one_ne_zero (-(n : ℂ) / 2))).mul_const
    (F (up n.le_succ h * (sg (n + 1) * ur x)))
  refine c1.unique (c2.congr_deriv ?_)
  simp [expUnit_zero₅, archimedeanChar_apply_one, mp_one, kp]

include hβ
theorem D4 (h : GL (Fin n) 𝕜) (x : Fin n → 𝕜) (y : Fin n → 𝕜) :
    li ((sg (n + 1) * ur x)⁻¹.val * Q4 y * (sg (n + 1) * ur x).val) F (up n.le_succ h * (sg (n + 1) * ur x)) =
      fderiv ℝ β x y * φ h * mp h.val.det (1 / 2) := by
  have c1 := curve k1c hF.1 (up n.le_succ h) (sg (n + 1) * ur x) (E4 y) (Q4 y) (vectorOneParameter_zero y) (hasDerivAt_vectorOneParameter_entry y)
  have e : (fun u => F (up n.le_succ h * E4 y u * (sg (n + 1) * ur x))) = fun u => β (u • y + x) * φ h * mp h.val.det (1 / 2) := by
    ext u
    rw [mul_assoc, V4, ← mul_assoc, hres]
  rw [e] at c1
  have l1 : HasDerivAt (fun u : ℝ => u • y + x) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).add_const x
  have l2 : HasDerivAt (fun u : ℝ => β (u • y + x)) (fderiv ℝ β x y) 0 := by
    have := (hβ x).hasFDerivAt
    have h3 : HasFDerivAt β (fderiv ℝ β x) ((0 : ℝ) • y + x) := by simpa using this
    exact h3.comp_hasDerivAt 0 l1
  exact c1.unique ((l2.mul_const _).mul_const _)
end

end GeneralLinearForms.Proofs₂.CellWordDerivatives
