import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity

section pure
variable {R : Type} [CommRing R] {i l n : ℕ}

theorem lo_val (h : i + l = n) (x : GL (Fin l) R) (a b : Fin n) : (lo h x).val a b =
    if h' : i ≤ a.val ∧ i ≤ b.val then x.val ⟨a.val - i, by omega⟩ ⟨b.val - i, by omega⟩ else if a = b then 1 else 0 := by
  subst h
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      have : ¬ (i ≤ a.val ∧ i ≤ b.val) := by omega
      simp [lo, bl, this, Matrix.one_apply, Fin.ext_iff]
    | right b =>
      have : ¬ (i ≤ a.val) := by omega
      have h2 : ¬ (a.val = i + b.val) := by omega
      simp [lo, bl, this, Fin.ext_iff, h2]
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      have : ¬ (i ≤ b.val) := by omega
      have h2 : ¬ (i + a.val = b.val) := by omega
      simp [lo, bl, this, Fin.ext_iff, h2]
    | right b =>
      simp [lo, bl]

theorem lo_mul (h : i + l = n) (x y : GL (Fin l) R) : lo h (x * y) = lo h x * lo h y := by
  subst h
  apply Units.ext
  simp only [lo, bl, Units.val_mul, reindex_apply]
  rw [Matrix.submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem lo_one (h : i + l = n) : lo h (1 : GL (Fin l) R) = 1 := by
  subst h
  apply Units.ext
  simp [lo, bl]

def loH (h : i + l = n) : GL (Fin l) R →* GL (Fin n) R where
  toFun := lo h
  map_one' := lo_one h
  map_mul' := lo_mul h

theorem lo_inv (h : i + l = n) (x : GL (Fin l) R) : lo h x⁻¹ = (lo h x)⁻¹ := map_inv (loH h) x

theorem lo_det (h : i + l = n) (x : GL (Fin l) R) : (lo h x).val.det = x.val.det := by
  subst h
  simp [lo, bl]

theorem lo_lo (h : i + (l + 1) = n) (h' : i + 1 + l = n) (x : GL (Fin l) R) : lo h (lo (Nat.add_comm 1 l) x) = lo h' x := by
  apply Units.ext
  ext a b
  rw [lo_val, lo_val]
  by_cases h1 : i ≤ a.val ∧ i ≤ b.val
  · rw [dif_pos h1, lo_val]
    by_cases h2 : i + 1 ≤ a.val ∧ i + 1 ≤ b.val
    · rw [dif_pos h2, dif_pos (by constructor <;> simp <;> omega)]
      congr 2 <;> omega
    · rw [dif_neg h2, dif_neg (by simp; omega)]
      simp only [Fin.ext_iff]
      congr 1
      apply propext; omega
  · rw [dif_neg h1, dif_neg (by omega)]

theorem uni_val {m j : ℕ} (x : Blk m j → R) (p q : Fin m) : (uni x).val p q = (1 : Matrix (Fin m) (Fin m) R) p q + (if h : p.val < j ∧ j ≤ q.val then x ⟨(p, q), h⟩ else 0) := rfl

theorem lo_uni (h : i + (l + 1) = n) (x : Blk (l + 1) 1 → R) : Uni (lo h (uni x)) ∧ sup (i + 1) (lo h (uni x)) = 0 := by
  constructor
  · intro a b hab
    rw [lo_val]
    split_ifs with h1 h2 h2
    · subst h2; simp [uni, blk]
    · have : ¬ (a.val - i < 1 ∧ 1 ≤ b.val - i) := by have := Fin.le_def.1 hab; omega
      have h3 : ¬ (a.val - i = b.val - i) := by intro h4; apply h2; apply Fin.ext; omega
      rw [uni_val, dif_neg this, Matrix.one_apply_ne (by simpa [Fin.ext_iff] using h3), add_zero]
    · rfl
    · rfl
  · unfold sup
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h1
    · rw [lo_val, dif_pos (by omega)]
      have : ¬ (a.val - i < 1 ∧ 1 ≤ b.val - i) := by omega
      have h3 : ¬ (a.val - i = b.val - i) := by omega
      rw [uni_val, dif_neg this, Matrix.one_apply_ne (by simpa [Fin.ext_iff] using h3), add_zero]
    · rfl

theorem lowerBlock_diagonal_eq (h : i + (l + 1) = n) (τ : Rˣ) : lo h (blockScalarDiagonal 1 τ) = dg fun j : Fin n => if j.val = i then τ else 1 := by
  apply Units.ext
  ext a b
  rw [lo_val]
  by_cases hab : a = b
  · subst hab
    by_cases h1 : i ≤ a.val
    · rw [dif_pos ⟨h1, h1⟩]
      by_cases h2 : a.val = i
      · simp [blockScalarDiagonal, dg, h2]
      · have : ¬ (a.val - i = 0) := by omega
        simp [blockScalarDiagonal, dg, h2, this]
    · have h2 : ¬ a.val = i := by omega
      simp [dg, h1, h2]
  · have h3 : ∀ h1 h2, (⟨a.val - i, h1⟩ : Fin (l + 1)) ≠ ⟨b.val - i, h2⟩ ∨ ¬ (i ≤ a.val ∧ i ≤ b.val) := by
      intro h1 h2
      by_cases h4 : i ≤ a.val ∧ i ≤ b.val
      · left; intro h5; apply hab; apply Fin.ext; have := Fin.ext_iff.1 h5; simp at this; omega
      · right; exact h4
    split_ifs with h1
    · rcases h3 (by omega) (by omega) with h4 | h4
      · simp [blockScalarDiagonal, dg, Matrix.diagonal_apply_ne _ h4, Matrix.diagonal_apply_ne _ hab]
      · exact absurd h1 h4
    · simp [dg, Matrix.diagonal_apply_ne _ hab]

end pure
end GeneralLinearForms.Proofs₂.GammaInductiveStep
