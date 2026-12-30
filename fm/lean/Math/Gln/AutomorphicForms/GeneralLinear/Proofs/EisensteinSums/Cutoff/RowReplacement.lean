import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRowCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {R : Type} [CommRing R] {n : ℕ}

def T (i : Fin n) (r : Fin n → R) : Matrix (Fin n) (Fin n) R := fun a b => if a = i then r b else if a = b then 1 else 0

theorem mul_T (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (r : Fin n → R) (a b : Fin n) :
    (A * T i r) a b = (if b = i then 0 else A a b) + A a i * r b := by
  rw [Matrix.mul_apply]
  have : ∀ j, A a j * T i r j b = (if j = b then (if b = i then 0 else A a b) else 0) + (if j = i then A a i * r b else 0) := by
    intro j
    unfold T
    by_cases h1 : j = i
    · subst h1
      by_cases h2 : j = b
      · subst h2; simp
      · simp [h2]
    · by_cases h2 : j = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem T_inv (i : Fin n) (r : Fin n → R) (u : R) (h : r i * u = 1) :
    T i r * T i (fun b => if b = i then u else - r b * u) = 1 := by
  ext a b
  rw [mul_T, Matrix.one_apply]
  unfold T
  by_cases h1 : a = i
  · subst h1
    by_cases h2 : b = a
    · subst h2; simp [h]
    · have : a ≠ b := fun e => h2 e.symm
      simp only [h2, this, if_true, if_false]
      linear_combination (- r b) * h
  · by_cases h2 : b = i
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem exT (i : Fin n) (r : Fin n → R) (u : R) (h : r i * u = 1) :
    ∃ e : GL (Fin n) R, e.val = T i r ∧ e.inv = T i (fun b => if b = i then u else - r b * u) :=
  ⟨⟨_, _, T_inv i r u h, mul_eq_one_comm.1 (T_inv i r u h)⟩, rfl, rfl⟩

def IsIdentityOffRowSegment (l : ℕ) (e : GL (Fin n) R) : Prop := ∀ a b : Fin n, a.val ≠ l ∨ l < b.val → e.val a b = if a = b then 1 else 0

theorem IsIdentityOffRowSegment.eq {l : ℕ} {e : GL (Fin n) R} (h : IsIdentityOffRowSegment l e) (i : Fin n) (hi : i.val = l) : e.val = T i (e.val i) := by
  ext a b
  unfold T
  by_cases h1 : a = i
  · subst h1; simp
  · rw [if_neg h1]; exact h a b (Or.inl fun e => h1 (Fin.ext (e.trans hi.symm)))

theorem IsIdentityOffRowSegment.mul {l : ℕ} {e : GL (Fin n) R} (h : IsIdentityOffRowSegment l e) (i : Fin n) (hi : i.val = l) (A : GL (Fin n) R) (a b : Fin n) :
    (A * e).val a b = (if b = i then 0 else A.val a b) + A.val a i * e.val i b := by
  rw [Units.val_mul]; conv_lhs => rw [h.eq i hi]
  exact mul_T _ _ _ _ _

theorem row_of {l : ℕ} {e h : GL (Fin n) R} (he : IsIdentityOffRowSegment l e) (i : Fin n) (hi : i.val = l) (hh : IsUnipotentFromRow l h) (b : Fin n) (hb : b ≤ i) :
    (h * e).val i b = e.val i b := by
  rw [he.mul i hi, hh i i hi.ge le_rfl, hh i b hi.ge hb]
  by_cases h2 : b = i
  · simp [h2]
  · have : i ≠ b := fun e => h2 e.symm
    simp [h2, this]

theorem partialUnipotent_of_rowReplacement {l : ℕ} {e g : GL (Fin n) R} (he : IsIdentityOffRowSegment l e) (i : Fin n) (hi : i.val = l) (hg : IsUnipotentFromRow (l + 1) g)
    (hr : ∀ b ≤ i, e.val i b = g.val i b) : IsUnipotentFromRow l (g * e⁻¹) := by
  set h := g * e⁻¹ with hh
  have hge : h * e = g := by rw [hh]; group
  have key : ∀ a b, g.val a b = (if b = i then 0 else h.val a b) + h.val a i * e.val i b := fun a b => by
    rw [← he.mul i hi, hge]
  have hu : (e⁻¹).val i i * e.val i i = 1 := by
    have := he.mul i hi e⁻¹ i i
    rw [inv_mul_cancel] at this
    simpa using this.symm
  have hai : ∀ a, h.val a i = g.val a i * (e⁻¹).val i i := fun a => by
    have := key a i
    rw [if_pos rfl, zero_add] at this
    rw [this, mul_assoc, mul_comm (e.val i i), hu, mul_one]
  intro a b ha hb
  by_cases h1 : a = i
  · subst h1
    have h11 : h.val a a = 1 := by rw [hai, ← hr a le_rfl, mul_comm, hu]
    by_cases h2 : b = a
    · subst h2; simp [h11]
    · have k := key a b
      rw [if_neg h2, h11, one_mul, hr b hb] at k
      have : a ≠ b := fun e => h2 e.symm
      rw [if_neg this]; linear_combination -k
  · have lt : l + 1 ≤ a.val := by
      have : a.val ≠ l := fun e => h1 (Fin.ext (e.trans hi.symm))
      omega
    have ia : i ≤ a := by rw [Fin.le_def]; omega
    have h0 : h.val a i = 0 := by rw [hai, hg a i lt ia, if_neg h1, zero_mul]
    by_cases h2 : b = i
    · subst h2; rw [h0, if_neg h1]
    · have k := key a b
      rw [if_neg h2, h0, zero_mul, add_zero] at k
      rw [← k]; exact hg a b lt hb

theorem blk {l : ℕ} {e y : GL (Fin n) R} (he : IsIdentityOffRowSegment l e) (i : Fin n) (hi : i.val = l)
    (hy : ∀ a b : Fin n, l ≤ a.val ∨ l ≤ b.val → y.val a b = if a = b then 1 else 0) (a b : Fin n) (hab : l + 1 ≤ a.val ∨ l + 1 ≤ b.val) :
    (y * e).val a b = if a = b then 1 else 0 := by
  rw [he.mul i hi, hy a i (Or.inr hi.ge)]
  rcases hab with h | h
  · have h1 : a ≠ i := fun e => by rw [e, hi] at h; omega
    rw [if_neg h1, zero_mul, add_zero]
    by_cases h2 : b = i
    · subst h2; rw [if_pos rfl, if_neg h1]
    · rw [if_neg h2]; exact hy a b (Or.inl (by omega))
  · have h2 : b ≠ i := fun e => by rw [e, hi] at h; omega
    rw [if_neg h2, he i b (Or.inr (by omega)), if_neg (show ¬ i = b from fun e => h2 e.symm), mul_zero, add_zero]
    exact hy a b (Or.inr (by omega))

theorem mirabolic_of_identity_outside_block {l : ℕ} {y : GL (Fin n) R}
    (hy : ∀ a b : Fin n, l ≤ a.val ∨ l ≤ b.val → y.val a b = if a = b then 1 else 0) : IsUnipotentFromRow l y := fun a b h _ => hy a b (Or.inl h)

theorem mirabolic_mono {l l' : ℕ} {y : GL (Fin n) R} (h : l ≤ l') (hy : IsUnipotentFromRow l y) : IsUnipotentFromRow l' y := fun a b e e' => hy a b (h.trans e) e'

end GeneralLinearForms.Proofs₂.OneRowCutoff
