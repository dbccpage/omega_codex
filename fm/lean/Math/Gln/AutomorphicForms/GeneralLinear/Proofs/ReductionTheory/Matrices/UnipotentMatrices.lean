import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.MatrixSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {R : Type} [CommRing R] {n : ℕ}

theorem mirabolicChain_of_unipotent (p : ℕ) {y : GL (Fin n) R} (h : Uni y) : IsUnipotentFromRow p y := fun a b _ hab => h a b hab

theorem entry_mul {p : ℕ} {g h : GL (Fin n) R} (hg : IsUnipotentFromRow p g) (hh : IsUnipotentFromRow p h) (a b : Fin n) (ha : p ≤ a.val)
    (hab : a.val + 1 = b.val) : (g * h).val a b = g.val a b + h.val a b := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  rw [Units.val_mul, mul_apply, Finset.sum_eq_add a b hne]
  · rw [hg a a ha le_rfl, hh b b (by omega) le_rfl]; simp [add_comm]
  · rintro c - ⟨h1, h2⟩
    have h1' : c.val ≠ a.val := fun e => h1 (Fin.ext e)
    have h2' : c.val ≠ b.val := fun e => h2 (Fin.ext e)
    by_cases hc : c.val < a.val
    · rw [hg a c ha (Fin.le_def.2 hc.le), if_neg (Ne.symm h1), zero_mul]
    · rw [hh c b (by omega) (Fin.le_def.2 (by omega)), if_neg h2, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sup_mul {p : ℕ} {g h : GL (Fin n) R} (hg : IsUnipotentFromRow p g) (hh : IsUnipotentFromRow p h) : sup p (g * h) = sup p g + sup p h := by
  unfold sup
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hc
  · exact entry_mul hg hh a b hc.1 hc.2
  · simp

theorem sup_one (p : ℕ) : sup p (1 : GL (Fin n) R) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hc
  · have hne : a ≠ b := fun e => by rw [e] at hc; omega
    simp [hne]
  · rfl

def P (l : ℕ) (E : Matrix (Fin n) (Fin n) R) : Prop := ∀ c d : Fin n, (d ≤ c ∨ d.val < l) → E c d = 0

theorem P_mul_right {p l : ℕ} (hpl : p ≤ l) {E : Matrix (Fin n) (Fin n) R} {g : GL (Fin n) R} (hE : P l E) (hg : IsUnipotentFromRow p g) :
    P l (E * g.val) := by
  intro c b hb
  rw [mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d ≤ c ∨ d.val < l
  · rw [hE c d hd, zero_mul]
  · push Not at hd
    have h1 : c.val < d.val := Fin.lt_def.1 hd.1
    have hbd : b.val < d.val := by
      rcases hb with hb | hb
      · have := Fin.le_def.1 hb; omega
      · omega
    have hne : d ≠ b := fun e => by rw [e] at hbd; omega
    rw [hg d b (by omega) (Fin.le_def.2 hbd.le), if_neg hne, mul_zero]

theorem P_mul_left {p l : ℕ} (hpl : p ≤ l) {E : Matrix (Fin n) (Fin n) R} {g : GL (Fin n) R} (hE : P l E) (hg : IsUnipotentFromRow p g) :
    P l (g.val * E) := by
  intro a b hb
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hbl : b.val < l
  · rw [hE c b (Or.inr hbl), mul_zero]
  · have hba : b ≤ a := hb.resolve_right hbl
    have hba' := Fin.le_def.1 hba
    by_cases hc : c.val < a.val
    · have hne : a ≠ c := fun e => by rw [e] at hc; omega
      rw [hg a c (by omega) (Fin.le_def.2 hc.le), if_neg hne, zero_mul]
    · rw [hE c b (Or.inl (Fin.le_def.2 (by omega))), mul_zero]

theorem columnUnipotent_iff_sub_one (l : ℕ) (y : GL (Fin n) R) : IsUnipotentTrivialColumns₂ l y ↔ P l (y.val - 1) := by
  constructor
  · rintro ⟨h1, h2⟩ c d hd
    rw [Matrix.sub_apply, one_apply]
    by_cases hdc : d ≤ c
    · rw [h1 c d hdc, sub_self]
    · have hne : c ≠ d := fun e => hdc (by rw [e])
      rw [h2 c d (hd.resolve_left hdc) hne, if_neg hne, sub_self]
  · intro h
    refine ⟨fun a b hab => ?_, fun a b hb hne => ?_⟩
    · have := h a b (Or.inl hab)
      rw [Matrix.sub_apply, one_apply, sub_eq_zero] at this; exact this
    · have := h a b (Or.inr hb)
      rw [Matrix.sub_apply, one_apply, if_neg hne, sub_zero] at this; exact this

theorem main : UnipotentSubgroupClosure → UnipotentSubgroupNormalisation := by
  intro h1 R _ n
  refine ⟨fun p l γ y hpl hγ hy => ?_, fun p y y' hy hy' => sup_mul (mirabolicChain_of_unipotent p hy) (mirabolicChain_of_unipotent p hy')⟩
  have hγi : IsUnipotentFromRow p γ⁻¹ := ((h1 R n).1 p).2.2 γ hγ
  have hyq : IsUnipotentFromRow p y := mirabolicChain_of_unipotent p hy.1
  refine ⟨?_, fun _ => ?_⟩
  · rw [columnUnipotent_iff_sub_one] at hy ⊢
    have e : (γ⁻¹ * y * γ).val - 1 = γ⁻¹.val * (y.val - 1) * γ.val := by
      have : γ⁻¹.val * γ.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, this]
    rw [e]
    exact P_mul_right hpl (P_mul_left hpl hy hγi) hγ
  · have h2 : sup p γ⁻¹ + sup p γ = 0 := by rw [← sup_mul hγi hγ, inv_mul_cancel, sup_one]
    rw [sup_mul (((h1 R n).1 p).2.1 _ _ hγi hyq) hγ, sup_mul hγi hyq]
    linear_combination h2

end GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices
