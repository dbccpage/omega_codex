import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealPrincipalSeries.RestrictionToOrthogonal

open Matrix MeasureTheory
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace

section
variable {n : ℕ}

theorem add_mem_and_smul_mem_smoothRealPrincipalSeries (hext : St_ext) (c : ℕ → ℕ × ℂ) : (0 : GL (Fin n) ℝ → ℂ) ∈ SmoothRealPrincipalSeries n c ∧
    (∀ f ∈ SmoothRealPrincipalSeries n c, ∀ g ∈ SmoothRealPrincipalSeries n c, f + g ∈ SmoothRealPrincipalSeries n c) ∧ ∀ (a : ℂ), ∀ f ∈ SmoothRealPrincipalSeries n c, a • f ∈ SmoothRealPrincipalSeries n c := by
  have hs := (hext n c).2.1
  refine ⟨?_, fun f hf g hg => ?_, fun a f hf => ?_⟩
  · rw [← hs]; exact (Submodule.span ℂ (SmoothRealPrincipalSeries n c)).zero_mem
  · rw [← hs]; exact Submodule.add_mem _ (Submodule.subset_span hf) (Submodule.subset_span hg)
  · rw [← hs]; exact Submodule.smul_mem _ a (Submodule.subset_span hf)

def PolynomialPrincipalSeries (hext : St_ext) (n : ℕ) (c : ℕ → ℕ × ℂ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := OrthogonalPolynomialVectors n c
  add_mem' := by
    rintro f g ⟨hf, P, hP⟩ ⟨hg, Q, hQ⟩
    exact ⟨(add_mem_and_smul_mem_smoothRealPrincipalSeries hext c).2.1 f hf g hg, P + Q, fun o ho => by simp [evM, hP o ho, hQ o ho]⟩
  zero_mem' := ⟨(add_mem_and_smul_mem_smoothRealPrincipalSeries hext c).1, 0, fun o _ => by simp [evM]⟩
  smul_mem' := by
    rintro a f ⟨hf, P, hP⟩
    exact ⟨(add_mem_and_smul_mem_smoothRealPrincipalSeries hext c).2.2 a f hf, a • P, fun o ho => by simp [evM, hP o ho]⟩

def OrthogonalPolynomialVectors₂ (W : Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ)) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f | ∃ B ∈ W, ∀ o, transposeInverse₃ o = o → f o = evM B o.val}
  add_mem' := by
    rintro f g ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    exact ⟨B + B', W.add_mem hB hB', fun o ho => by simp [evM, h o ho, h' o ho]⟩
  zero_mem' := ⟨0, W.zero_mem, fun o _ => by simp [evM]⟩
  smul_mem' := by
    rintro a f ⟨B, hB, h⟩
    exact ⟨a • B, W.smul_mem a hB, fun o ho => by simp [evM, h o ho]⟩

theorem ind_field (hwl : InverseTransposeLongWeylRules) (hr1 : St_r1) (hr2 : St_r2) (hlcR : St_lcR) (hext : St_ext) (c : ℕ → ℕ × ℂ)
    (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ PolynomialPrincipalSeries hext n c) :
    Ind (fun i => realQuasiCharacter₂ (c i)) f ∧ Continuous f ∧ (∀ κ ∈ OO n, (fun g => f (g * κ)) ∈ PolynomialPrincipalSeries hext n c) ∧
      FiniteDimensional ℂ (Submodule.span ℂ {f' | ∃ κ ∈ OO n, f' = fun g => f (g * κ)}) := by
  obtain ⟨⟨hind, hsm⟩, P, hP⟩ := hf
  obtain ⟨W, hW, hB⟩ := poly_right P
  have htr : ∀ κ ∈ OO n, (fun g => f (g * κ)) ∈ OrthogonalPolynomialVectors₂ W ∧ Ind (fun i => realQuasiCharacter₂ (c i)) (fun g => f (g * κ)) := by
    intro κ hκ
    have hκ' : transposeInverse₃ κ = κ := (hlcR.1 n κ).mp hκ
    obtain ⟨B, hBW, e⟩ := hB κ.val
    refine ⟨⟨B, hBW, fun o ho => ?_⟩, fun y t g hy => ?_⟩
    · have hoκ : transposeInverse₃ (o * κ) = o * κ := by rw [((hwl ℝ n).1 o κ).1, ho, hκ']
      show f (o * κ) = evM B o.val
      rw [hP _ hoκ]
      exact e o.val
    · show f (y * dg t * g * κ) = _ * f (g * κ)
      rw [mul_assoc (y * dg t) g κ]
      exact hind y t (g * κ) hy
  refine ⟨hind, (hr1 n f hsm).1, fun κ hκ => ?_, ?_⟩
  · obtain ⟨⟨B, _, e⟩, hi⟩ := htr κ hκ
    exact ⟨⟨hi, (hr1 n f hsm).2.1 κ⟩, B, e⟩
  · refine fd_of_ind hr2 (fun i => realQuasiCharacter₂ (c i)) _ ?_ W ?_
    · rw [Submodule.span_le]
      rintro _ ⟨κ, hκ, rfl⟩
      exact (htr κ hκ).2
    · intro f' hf'
      have : Submodule.span ℂ {f' | ∃ κ ∈ OO n, f' = fun g => f (g * κ)} ≤ OrthogonalPolynomialVectors₂ W := by
        rw [Submodule.span_le]
        rintro _ ⟨κ, hκ, rfl⟩
        exact (htr κ hκ).1
      exact this hf'

end
end GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
