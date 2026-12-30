import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.RankTwo.CharacterIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.LieDerivativeExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TranslationBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound

variable {n : ℕ}

def uu (E : Matrix (Fin n) (Fin n) ℝ) (hE : E * E = 0) (x : ℝ) : GL (Fin n) ℝ :=
  ⟨1 + x • E, 1 - x • E, by simp [add_mul, mul_sub, hE], by simp [sub_mul, mul_add, hE]⟩

theorem squareZeroUnipotent_val (E : Matrix (Fin n) (Fin n) ℝ) (hE : E * E = 0) (x : ℝ) : (uu E hE x).val = 1 + x • E := rfl
theorem uu_inv_val (E : Matrix (Fin n) (Fin n) ℝ) (hE : E * E = 0) (x : ℝ) : (uu E hE x)⁻¹.val = 1 - x • E := rfl

theorem conjugation₂ (E : Matrix (Fin n) (Fin n) ℝ) (hE : E * E = 0) (y : ℝ) (o : GL (Fin n) ℝ) :
    (uu E hE y * o)⁻¹.val * E * (uu E hE y * o).val = o⁻¹.val * E * o.val := by
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, squareZeroUnipotent_val, uu_inv_val]
  have : (1 - y • E) * E * (1 + y • E) = E := by simp [sub_mul, mul_add, hE]
  calc o⁻¹.val * (1 - y • E) * E * ((1 + y • E) * o.val) = o⁻¹.val * ((1 - y • E) * E * (1 + y • E)) * o.val := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [this]

theorem der (k1c : ChainRuleAlongCurve) {G : GL (Fin n) ℝ → ℂ} (hG : Sm G) (E : Matrix (Fin n) (Fin n) ℝ) (hE : E * E = 0) (g₀ g₁ : GL (Fin n) ℝ) (s : ℝ) :
    HasDerivAt (fun y => G (g₀ * uu E hE y * g₁)) (li (g₁⁻¹.val * E * g₁.val) G (g₀ * uu E hE s * g₁)) s := by
  have h := k1c ℝ n G hG (fun u => g₀ * uu E hE u * g₁) (g₀.val * E * g₁.val) s (CellWordDerivatives.hasDerivAt_matrix_of_entries₂ fun a b => by
    simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ => ?_
    have : HasDerivAt (fun u : ℝ => (uu E hE u).val d c) (E d c) s := by
      simpa [squareZeroUnipotent_val] using ((hasDerivAt_id s).mul_const (E d c)).const_add ((1 : Matrix (Fin n) (Fin n) ℝ) d c)
    exact (this.const_mul _).mul_const _)
  have e : (g₀ * uu E hE s * g₁)⁻¹.val * (g₀.val * E * g₁.val) = g₁⁻¹.val * E * g₁.val := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, uu_inv_val]
    have h1 : (1 - s • E) * E = E := by simp [sub_mul, hE]
    calc g₁⁻¹.val * ((1 - s • E) * g₀⁻¹.val) * (g₀.val * E * g₁.val) = g₁⁻¹.val * ((1 - s • E) * ((g₀⁻¹ * g₀ : GL (Fin n) ℝ).val * E)) * g₁.val := by
          rw [Units.val_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul, h1]
  rw [e] at h; exact h

theorem smooth_iterate_lieDeriv (k1 : St_k1) {f : GL (Fin n) ℝ → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Sm ((li X)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact (k1 ℝ n _ _ ih ih).2.2.2.2 X

theorem iter (k1 : St_k1) (k1b : LieDerivativeRules) {f : GL (Fin n) ℝ → ℂ} (hf : Sm f) (E X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ)
    (hX : g⁻¹.val * E * g.val = X) (k : ℕ) : (li E)^[k] (fun x => f (x * g)) = fun x => ((li X)^[k] f) (x * g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    have hF := smooth_iterate_lieDeriv k1 hf X k
    rw [(k1b ℝ n _ _ hF hF E).2.1 g x, hX]

theorem wdk_replicate_eq_iterate (a b : Fin n) (F : GL (Fin n) ℝ → ℂ) (k : ℕ) : wordDerivative (List.replicate k (a, b, false)) F = (li (single a b 1))^[k] F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, List.replicate_succ]
    simp [wordDerivative, fld]

theorem sq0 {a b : Fin n} (hab : a ≠ b) : (single a b (1 : ℝ)) * single a b 1 = 0 := by
  rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hab)]

theorem entryBound_squareZeroUnipotent {a b : Fin n} (hab : a ≠ b) (y : ℝ) (hy : |y| ≤ 1) : HasEntriesBoundedBy 1 (uu (single a b 1) (sq0 hab) y) := by
  have key : ∀ (s : ℝ), |s| ≤ 1 → ∀ c d : Fin n, ‖((1 : Matrix (Fin n) (Fin n) ℝ) c d + s * (single a b (1 : ℝ)) c d)‖ ≤ 1 := by
    intro s hs c d
    rw [Matrix.one_apply, Matrix.single_apply]
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h
      simp [hab, hs]
    · rw [if_neg h]
      split_ifs <;> simp
  intro c d
  refine ⟨by
    show ‖(1 + y • single a b (1 : ℝ)) c d‖ ≤ 1
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact key y hy c d, ?_⟩
  have := key (-y) (by rwa [abs_neg]) c d
  show ‖(1 - y • single a b (1 : ℝ)) c d‖ ≤ 1
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg, ← neg_mul]; exact this

theorem bd (k1 : St_k1) (k1b : LieDerivativeRules) {f : GL (Fin n) ℝ → ℂ} (hf : Sm f) {K : ℕ} {M : ℝ}
    (hM : ∀ g : GL (Fin n) ℝ, HasEntriesBoundedBy ((n : ℝ) * 1) g → PBk K (fun x => f (x * g)) M)
    {a b : Fin n} (hab : a ≠ b) (o g₀ : GL (Fin n) ℝ) (ho : IsUnitaryGL o) (h0 : IsUnitaryGL g₀) (y : ℝ) (hy : |y| ≤ 1) (k : ℕ) (hk : k ≤ K) :
    ‖((li (o⁻¹.val * single a b 1 * o.val))^[k] f) (g₀ * uu (single a b 1) (sq0 hab) y * o)‖ ≤ M := by
  have hb : HasEntriesBoundedBy ((n : ℝ) * 1) (uu (single a b 1) (sq0 hab) y * o) := SmoothTranslationBounds.entryBound_mul₆ _ _ 1 (entryBound_squareZeroUnipotent hab y hy) (SmoothIwasawaBounds.bn1 ho)
  have := hM _ hb (List.replicate k (a, b, false)) (by simpa using hk) g₀ h0
  rw [wdk_replicate_eq_iterate, iter k1 k1b hf _ _ _ (conjugation₂ _ (sq0 hab) y o) k] at this
  rw [mul_assoc g₀]
  exact this

end GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
