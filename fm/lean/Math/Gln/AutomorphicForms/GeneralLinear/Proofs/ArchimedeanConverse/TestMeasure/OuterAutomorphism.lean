import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply tinv_apply_eq_inv_transpose invTranspose_mul₁₁ longWeylElement_mul_self invTranspose_blockEmbed)

variable {R : Type} [CommRing R] {m : ℕ}

def rho (a : GL (Fin m) R) : GL (Fin (m + 1)) R := wl (m + 1) * transposeInverse₃ (up m.le_succ a) * wl (m + 1)

theorem rho_mul (a b : GL (Fin m) R) : rho (a * b) = rho a * rho b := by
  unfold rho
  rw [map_mul, invTranspose_mul₁₁]
  calc wl (m + 1) * (transposeInverse₃ (up m.le_succ a) * transposeInverse₃ (up m.le_succ b)) * wl (m + 1)
      = wl (m + 1) * transposeInverse₃ (up m.le_succ a) * 1 * transposeInverse₃ (up m.le_succ b) * wl (m + 1) := by group
    _ = _ := by rw [← longWeylElement_mul_self (R := R) (n := m + 1)]; group

theorem rho_uni (hm : St_mat) (y : GL (Fin m) R) (hy : Uni y) : Uni (rho y) ∧ sup 0 (rho y) = -sup 0 y := by
  have hw := GeneralLinearForms.Proofs₂.LongWeylElement.main hm R (m + 1)
  have h1 : Uni (up m.le_succ y) := ((hm R (m + 1)).z0 _).2.1.2 (((hm R (m + 1)).up m m.le_succ y).2.2.1 0 (((hm R m).z0 y).2.1.1 hy))
  have := hw.2.2.2.1 _ h1
  refine ⟨this.1, ?_⟩
  unfold rho
  rw [this.2, ((hm R (m + 1)).up m m.le_succ y).2.2.2.1 0]

def tp (t : Fin m → Rˣ) (a : Fin (m + 1)) : Rˣ := if h : a.val = 0 then 1 else (t ⟨m - a.val, by omega⟩)⁻¹

theorem tp0 (t : Fin m → Rˣ) {a : Fin (m + 1)} (h : a.val = 0) : tp t a = 1 := dif_pos h
theorem tp1 (t : Fin m → Rˣ) {a : Fin (m + 1)} (h : a.val ≠ 0) : tp t a = (t ⟨m - a.val, by omega⟩)⁻¹ := dif_neg h

theorem rho_diagonal (hm : St_mat) (t : Fin m → Rˣ) : rho (dg t) = dg (tp t) := by
  apply Units.ext
  ext a b
  unfold rho
  rw [conj_apply, invTranspose_blockEmbed, ((hm R (m + 1)).up m m.le_succ _).2.2.2.2]
  have ra : (Fin.rev a).val = m - a.val := by simp [Fin.val_rev]
  have rb : (Fin.rev b).val = m - b.val := by simp [Fin.val_rev]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a = b
  · subst hab
    by_cases h0 : a.val = 0
    · rw [dif_neg (by rw [ra]; omega)]
      simp [dg, tp0 t h0]
    · rw [dif_pos (by rw [ra]; omega), tinv_apply_eq_inv_transpose]
      simp [dg, tp1 t h0, ra]
  · have hv : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have e2 : (dg (tp t)).val a b = 0 := by simp [dg, hab]
    rw [e2]
    split_ifs with h1 h2
    · rw [tinv_apply_eq_inv_transpose]
      have : (⟨(Fin.rev b).val, h1.2⟩ : Fin m) ≠ ⟨(Fin.rev a).val, h1.1⟩ := by
        intro e
        have := congrArg Fin.val e
        simp only [ra, rb] at this
        omega
      show (diagonal fun i => ((t i)⁻¹ : Rˣ).val) _ _ = 0
      exact diagonal_apply_ne _ this
    · exact absurd (Fin.rev_injective h2) hab
    · rfl

theorem rho_dia_inv (hm : St_mat) (x : Rˣ) (i j : ℕ) (hi : 0 < i) (hij : i + j = m + 1) :
    rho ((blockScalarDiagonal j x : GL (Fin m) R)⁻¹) = blockScalarDiagonal i x⁻¹ * blockScalarDiagonal (m + 1) x := by
  have e1 : (blockScalarDiagonal j x : GL (Fin m) R)⁻¹ = dg fun a => if a.val < j then x⁻¹ else 1 := by
    rw [inv_eq_iff_mul_eq_one, ((hm R m).dg).2.2.1, ← ((hm R m).dg).1]
    apply Units.ext
    ext a b
    by_cases hab : a = b
    · subst hab; by_cases h : a.val < j <;> simp [dg, h]
    · simp [dg, hab]
  rw [e1, rho_diagonal hm, ((hm R (m + 1)).dg).2.2.1, ((hm R (m + 1)).dg).2.2.1, ← ((hm R (m + 1)).dg).1]
  congr 1
  ext a
  have ha : a.val ≤ m := Nat.lt_succ_iff.1 a.isLt
  by_cases h0 : a.val = 0
  · rw [tp0 _ h0]; simp [h0, hi]
  · rw [tp1 _ h0]
    by_cases h1 : a.val < i
    · have : ¬ (m - a.val < j) := by omega
      simp [h1, this, ha]
    · have : m - a.val < j := by omega
      simp [h1, this, ha]

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
