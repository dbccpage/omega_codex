import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.LongWeylConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CuspidalInverseTranspose
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → GeneralLinearForms.GodementJacquet.St_iota := by
  intro hb hwl k _ _ _ n D hD hCu
  have qs : ∀ γ : GL (Fin n) k, IsUnipotentFromRow n γ := fun γ a b h => absurd a.isLt (not_lt.2 h)
  have hrat_t : ∀ γ : GL (Fin n) k, transposeInverse₃ (rat γ) = rat (transposeInverse₃ γ) := fun γ =>
    (((hwl k n).2.2.2.2.2 (Ad k) (algebraMap k (Ad k))).2 γ).symm
  have hwlA : (wl n : G k n) = rat (wl n) := ((hwl k n).2.2.2.2.2 (Ad k) (algebraMap k (Ad k))).1.symm
  have hmul : ∀ g h : G k n, transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := fun g h => ((hwl (Ad k) n).1 g h).1
  refine ⟨fun γ g _ => ?_, fun i hi0 hin g => ?_⟩
  · show D (transposeInverse₃ (rat γ * g)) = D (transposeInverse₃ g)
    rw [hmul, hrat_t]
    exact hCu.1 _ _ (qs _)
  · show avg (fun x : Blk n i → Ad k => D (transposeInverse₃ (uni x * g))) = 0
    set g' : G k n := wl n * transposeInverse₃ g with hg'
    set F : (Blk n (n - i) → Ad k) → ℂ := fun y => D (uni y * g') with hF_def
    have hF : Continuous F := hD.comp ((GeneralLinearForms.Proofs₂.BlockUnipotentElements.cont_uni (k := k) (n := n) (i := n - i)).mul continuous_const)
    have e1 : ∀ x : Blk n i → Ad k, D (transposeInverse₃ (uni x * g)) = F (fun p => - x (tau i hin.le p)) := by
      intro x
      have : transposeInverse₃ (uni x * g) = rat (wl n) * (uni (fun p => - x (tau i hin.le p)) * g') := by
        rw [hmul, tinv_uni_eq_wl_mul_uni_mul_wl i hin.le, ← hwlA, hg']
        simp only [mul_assoc]
      rw [this]
      exact hCu.1 _ _ (qs _)
    have e2 : (fun x : Blk n i → Ad k => D (transposeInverse₃ (uni x * g))) =
        fun x => (fun y => F (-y)) (x ∘ tau i hin.le) := by
      funext x
      rw [e1]
      rfl
    rw [e2, GeneralLinearForms.Proofs₂.L_c69.marg hb.avg (tau i hin.le) (tau_inj i hin.le) (fun y => F (-y)) (hF.comp continuous_neg)]
    have hper : Per F := by
      intro ξ y
      simp only [hF_def]
      rw [GeneralLinearForms.Proofs₂.BlockUnipotentElements.uni_add, show ra ξ = fun p => algebraMap k (Ad k) (ξ p) from rfl, GeneralLinearForms.Proofs₂.BlockUnipotentElements.uni_rat, mul_assoc]
      exact hCu.1 _ _ (qs _)
    have hlin := (hb.avg k (Blk n (n - i))).lin F (-1) hF hper
    have hlin' : avg (fun y => F (-y)) = avg F := by
      rw [← hlin]
      congr 1
      funext y
      congr 1
      funext p
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [hlin']
    exact hCu.2 (n - i) (by omega) (by omega) g'

end GeneralLinearForms.GodementJacquet.CuspidalInverseTranspose
