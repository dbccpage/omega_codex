import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.LaplaceEigenvalues.NewtonIdentity

open NumberField Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues

theorem dd (h1 : ConverseTheoremPreliminaries.St_r1) (h2 : ColumnDeterminantCoefficients₂) (n : ℕ) (f : GL (Fin n) ℝ → ℂ) (l : Multiset ℂ)
    (hI : InfAt (MonoidHom.id _) f l) (x : GL (Fin n) ℝ) :
    ∑ a, ∑ b, wd [(a, a), (b, b)] f x = l.sum ^ 2 * f x := by
  have hs := hI.2.1
  have hD : (∑ a, ElementaryDerivation h1 n a a) ⟨f, hs⟩ = l.sum • (⟨f, hs⟩ : SmoothRealGLSubmodule h1 n) := by
    apply Subtype.ext
    funext y
    rw [← ev_apply, map_sum]
    exact (cas h1 h2 n f l hI y).1
  have h : (((∑ a, ElementaryDerivation h1 n a a) * (∑ a, ElementaryDerivation h1 n a a)) ⟨f, hs⟩).1 x = (l.sum • l.sum • (⟨f, hs⟩ : SmoothRealGLSubmodule h1 n)).1 x := by
    rw [Module.End.mul_apply, hD, map_smul, hD]
  rw [Finset.sum_mul_sum, ← ev_apply, map_sum] at h
  simp only [map_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · show l.sum * (l.sum * f x) = _
    ring

theorem main : ConverseTheoremPreliminaries.St_r1 → GodementJacquet.ColumnDeterminantCoefficients₂ → GodementJacquet.St_lie → InfinitesimalCharacterLaplaceEigenvalue := by
  intro h1 h2 h3 n f l hI
  have hs := hI.2.1
  refine ⟨hs, fun x => ?_⟩
  have h := fin n (fun a b => wd [(a, b), (b, a)] f x) (fun a b => wd [(a, a), (b, b)] f x) (fun a => wd [(a, a)] f x)
    (f x) l.sum (l.esymm 2) _ (fun _ => rfl)
    (fun a b => by simpa using h3 n f hs a b b a x)
    (fun a b => by
      have := h3 n f hs a a b b x
      by_cases hab : a = b
      · subst hab; rfl
      · rw [if_neg hab, if_neg (Ne.symm hab), sub_zero] at this
        exact sub_eq_zero.1 this)
    (dd h1 h2 n f l hI x) (cas h1 h2 n f l hI x).2 (newton l)
  show -(1 / 2) * ∑ a, ∑ b, wd [(a, b), (b, a)] f x = _
  rw [h, laplaceEigenvalue]
  ring

end GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue
