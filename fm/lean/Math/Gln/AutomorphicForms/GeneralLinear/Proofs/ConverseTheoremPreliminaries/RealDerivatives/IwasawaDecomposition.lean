import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.Cholesky

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {n : ℕ}

theorem dg3 (a b c : Fin n → ℝˣ) : (dg a * dg b * dg c).val = diagonal fun i => (a i : ℝ) * b i * c i := by
  show (diagonal fun i => (a i : ℝ)) * (diagonal fun i => (b i : ℝ)) * (diagonal fun i => (c i : ℝ)) = _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]

theorem exists_iwasawa_decomposition₁₂ (hw : InverseTransposeLongWeylRules) (g : GL (Fin n) ℝ) : ∃ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (x : GL (Fin n) ℝ),
    Uni y ∧ transposeInverse₃ x = x ∧ g = y * dg t * x := by
  have hgd : (g.inv).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det g.inv_val
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  obtain ⟨M, hMd, hM0, hM1, e, he, hMe⟩ := exists_unitriangular_ldl_decomposition g.inv hgd
  let m : GL (Fin n) ℝ := GeneralLinearGroup.mkOfDetNeZero M hMd
  let eu : Fin n → ℝˣ := fun i => Units.mk0 (e i) (he i).ne'
  let s : Fin n → ℝˣ := fun i => Units.mk0 (Real.sqrt (e i))⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr (he i)).ne')
  have key : ∀ i, (Real.sqrt (e i))⁻¹ * e i * (Real.sqrt (e i))⁻¹ = 1 := by
    intro i
    have hr := (Real.sqrt_pos.mpr (he i)).ne'
    have hs := Real.mul_self_sqrt (he i).le
    have : (Real.sqrt (e i))⁻¹ * e i * (Real.sqrt (e i))⁻¹ =
        (Real.sqrt (e i))⁻¹ * (Real.sqrt (e i) * Real.sqrt (e i)) * (Real.sqrt (e i))⁻¹ := by rw [hs]
    rw [this]
    field_simp
  have h1 : dg s * dg eu * dg s = 1 := Units.ext (by
    rw [dg3, Units.val_one, ← diagonal_one]; congr 1; funext i; exact key i)
  have h2 : dg s * dg s * dg eu = 1 := Units.ext (by
    rw [dg3, Units.val_one, ← diagonal_one]; congr 1; funext i
    show (Real.sqrt (e i))⁻¹ * (Real.sqrt (e i))⁻¹ * e i = 1
    rw [← key i]; ring)
  have H : m * transposeInverse₃ g * g⁻¹ * (transposeInverse₃ m)⁻¹ = dg eu := Units.ext (by
    show M * g.invᵀ * g.inv * Mᵀ = diagonal fun i => e i
    rw [Matrix.mul_assoc M g.invᵀ g.inv]; exact hMe)
  have tm : ∀ a b : GL (Fin n) ℝ, transposeInverse₃ (a * b) = transposeInverse₃ a * transposeInverse₃ b := fun a b => ((hw ℝ n).1 a b).1
  have tt : ∀ a : GL (Fin n) ℝ, transposeInverse₃ (transposeInverse₃ a) = a := fun a => ((hw ℝ n).1 a a).2.1
  have tds : transposeInverse₃ (dg s) = (dg s)⁻¹ := Units.ext (by
    show (diagonal fun i => ((s i)⁻¹ : ℝˣ).val)ᵀ = diagonal fun i => ((s i)⁻¹ : ℝˣ).val
    exact diagonal_transpose _)
  have hm' : m * transposeInverse₃ g = dg eu * transposeInverse₃ m * g := by
    calc m * transposeInverse₃ g = (m * transposeInverse₃ g * g⁻¹ * (transposeInverse₃ m)⁻¹) * transposeInverse₃ m * g := by group
      _ = dg eu * transposeInverse₃ m * g := by rw [H]
  have hs1 : dg s * dg eu = (dg s)⁻¹ := eq_inv_of_mul_eq_one_left h1
  refine ⟨(transposeInverse₃ m)⁻¹, s, dg s * m * transposeInverse₃ g, ?_, ?_, ?_⟩
  · intro a b hba
    show Mᵀ a b = _
    rw [transpose_apply]
    rcases hba.lt_or_eq with h | h
    · rw [if_neg (ne_of_gt h), hM0 b a h]
    · subst h; rw [if_pos rfl, hM1]
  · rw [tm, tm, tt, tds, mul_assoc (dg s), hm', ← hs1]; group
  · calc g = (transposeInverse₃ m)⁻¹ * (dg s * dg s * dg eu) * transposeInverse₃ m * g := by rw [h2]; group
      _ = (transposeInverse₃ m)⁻¹ * dg s * (dg s * (dg eu * transposeInverse₃ m * g)) := by group
      _ = (transposeInverse₃ m)⁻¹ * dg s * (dg s * m * transposeInverse₃ g) := by rw [← hm']; group

theorem main : InverseTransposeLongWeylRules → St_r2 := fun hw n =>
  ⟨cpt, fun _ hx => bn1 hx, fun g C hg => by
    obtain ⟨y, t, x, hy, hx, he⟩ := exists_iwasawa_decomposition₁₂ hw g
    exact ⟨y, t, x, hy, hx, he, bound g y x t C hg hy hx he⟩⟩

end GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries
