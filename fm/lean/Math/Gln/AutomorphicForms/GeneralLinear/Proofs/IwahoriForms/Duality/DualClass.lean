import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ConjugationDuality
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.DualCoefficients.Factorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InverseTranspose.LocalInvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory Matrix
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriDualClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces (transposeInv_mul_eq map_transposeInv_eq map_longWeyl transposeInv_one_eq)
open GeneralLinearForms.Proofs₂.InvolutionLocalWhittaker (longWeyl_mul_apply tri one_norm)

theorem wl_mul_self {R : Type} [CommRing R] (n : ℕ) : (wl n : GL (Fin n) R) * wl n = 1 := by
  apply Units.ext
  ext a b
  rw [Units.val_mul, longWeyl_mul_apply]
  show (1 : Matrix (Fin n) (Fin n) R) (Fin.revPerm (Fin.rev a)) b = _
  rw [Fin.revPerm_apply, Fin.rev_rev]; rfl

theorem th_mul' {R : Type} [CommRing R] {n : ℕ} (g y : GL (Fin n) R) : wl n * transposeInverse₃ (g * y) * wl n = (wl n * transposeInverse₃ g * wl n) * (wl n * transposeInverse₃ y * wl n) := by
  rw [transposeInv_mul_eq]
  have h := wl_mul_self (R := R) n
  calc wl n * (transposeInverse₃ g * transposeInverse₃ y) * wl n = wl n * transposeInverse₃ g * 1 * transposeInverse₃ y * wl n := by group
    _ = wl n * transposeInverse₃ g * (wl n * wl n) * transposeInverse₃ y * wl n := by rw [h]
    _ = _ := by group

theorem map_th' {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (f : R →+* R') (g : GL (Fin n) R) :
    GeneralLinearGroup.map f (wl n * transposeInverse₃ g * wl n) = wl n * transposeInverse₃ (GeneralLinearGroup.map f g) * wl n := by
  rw [map_mul, map_mul, map_longWeyl, map_transposeInv_eq]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → DualIsCuspForm → DualSatakeParameters → DualInvolutionLocalProperties → DualMapsClassToClass := by
  intro _ _ hsatU hbas hcmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdlF hdlS hdlJ k _ _ n pos φ₀ φ₁ h₀ h₁ φ hpar hCl
  obtain ⟨hc, hS, M, hMd, hLev⟩ := hCl
  refine ⟨hdlF k n φ hc, ?_, M, hMd, fun y g hy => ?_⟩
  · filter_upwards [hpar, hS] with u ⟨a, x1, x2⟩ ⟨a', x3, x4⟩
    have : a = a' := hsatU k ⟨n, pos, φ₀, h₀⟩ u a a' x1 x3
    exact ⟨_, x2, hdlS k u n φ a hc.ne (this ▸ x4)⟩
  · show φ (wl n * transposeInverse₃ (g * y) * wl n) = φ (wl n * transposeInverse₃ g * wl n)
    rw [th_mul']
    apply hLev
    have hg1 : glInfiniteComponent y = 1 := by
      have := hy.1
      have h0 : (glInfiniteComponent y).val - 1 = 0 := norm_le_zero_iff.mp this
      exact Units.ext (sub_eq_zero.mp h0)
    refine ⟨?_, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
    · have : glInfiniteComponent (wl n * transposeInverse₃ y * wl n) = 1 := by
        show GeneralLinearGroup.map pinf _ = 1
        rw [map_th']
        show wl n * transposeInverse₃ (glInfiniteComponent y) * wl n = 1
        rw [hg1, transposeInv_one_eq, mul_one, wl_mul_self]
      rw [this]; simp
    · have e : gv u (wl n * transposeInverse₃ y * wl n) = wl n * transposeInverse₃ (gv u y) * wl n := map_th' (pv u) y
      rw [e]
      obtain ⟨-, hK, hent⟩ := hdlJ k u n (gv u y)
      obtain ⟨hyK, hyM⟩ := hy.2.2 u
      refine ⟨hK hyK, fun a b => ?_⟩
      have hko := (hcmp k n).ko u
      rw [Matrix.sub_apply, hent]
      have e1 : (gv u y)⁻¹.val (Fin.rev b) (Fin.rev a) - (1 : Matrix (Fin n) (Fin n) (u.adicCompletion k)) a b = ((((gv u y)⁻¹).val * (1 - (gv u y).val) * 1 : Matrix (Fin n) (Fin n) (u.adicCompletion k))) (Fin.rev b) (Fin.rev a) := by
        have h0 : ((gv u y)⁻¹).val * (gv u y).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, h0, Matrix.sub_apply]
        congr 1
        rw [Matrix.one_apply, Matrix.one_apply]
        by_cases h : a = b
        · subst h; simp
        · have : Fin.rev b ≠ Fin.rev a := fun e => h (Fin.rev_injective e).symm
          simp [h, this]
      rw [e1]
      have := tri hbas u ((gv u y)⁻¹).val (1 - (gv u y).val) 1 1 ‖pv u M.val‖ 1 zero_le_one (norm_nonneg _) zero_le_one (fun i j => ((hko _).mp hyK i j).2)
        (fun i j => by rw [← norm_neg]; simpa using hyM i j) (fun i j => one_norm u i j) (Fin.rev b) (Fin.rev a)
      simpa using this

end GeneralLinearForms.Proofs₂.IwahoriDualClass
