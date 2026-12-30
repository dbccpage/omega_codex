import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LowerTriangularCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

theorem wlL (A : Matrix (Fin r) (Fin r) 𝕜) (a c : Fin r) : ((wl r : GL (Fin r) 𝕜).val * A) a c = A (Fin.rev a) c := by
  show (((1 : Matrix (Fin r) (Fin r) 𝕜).submatrix Fin.revPerm (Equiv.refl _)) * A) a c = _
  rw [Matrix.mul_apply]
  simp [Matrix.one_apply]

theorem wlR (A : Matrix (Fin r) (Fin r) 𝕜) (a c : Fin r) : (A * ((wl r : GL (Fin r) 𝕜)⁻¹).val) a c = A a (Fin.rev c) := by
  show (A * ((1 : Matrix (Fin r) (Fin r) 𝕜).submatrix (Equiv.refl _) Fin.revPerm)) a c = _
  rw [Matrix.mul_apply]
  simp [Matrix.one_apply]

theorem dgR (A : Matrix (Fin r) (Fin r) 𝕜) (t : Fin r → 𝕜ˣ) (a c : Fin r) : (A * ((dg t)⁻¹).val) a c = A a c * ((t c)⁻¹ : 𝕜ˣ).val := by
  show (A * diagonal fun i => ((t i)⁻¹ : 𝕜ˣ).val) a c = _
  rw [Matrix.mul_diagonal]

theorem det_lowerTriangular_eq_prod (b : Tri r → 𝕜) : (of fun a c : Fin r => tri b c a).det = ∏ a, b (dgT a) := by
  rw [Matrix.det_of_lowerTriangular _ (fun i j hij => by
    have h : i < j := hij
    simp [tri, not_le.mpr h])]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [tri, dgT]

theorem lowerTriangular_val (b : Tri r → 𝕜) (hb : ∀ a, b (dgT a) ≠ 0) : (ArchimedeanWhittakerIntegrals.lw b).val = of fun a c : Fin r => tri b c a := by
  unfold ArchimedeanWhittakerIntegrals.lw
  apply GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_val
  rw [Matrix.isUnit_iff_isUnit_det, det_lowerTriangular_eq_prod, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => hb a

theorem duv (b : Tri r → 𝕜) (hb : ∀ a, b (dgT a) ≠ 0) (a : Fin r) : (du b a).val = b (dgT a) := by
  unfold ArchimedeanRankinSelberg.du; rw [dif_neg (hb a)]; rfl

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → PrincipalSeriesLowerTriangularValues := by
  intro _ 𝕜 _ r X f hf b o hb
  have hv := lowerTriangular_val b hb
  refine ⟨?_, ?_⟩
  · set t : Fin r → 𝕜ˣ := fun i => du b (Fin.rev i) with ht
    set y : GL (Fin r) 𝕜 := wl r * ArchimedeanWhittakerIntegrals.lw b * (wl r)⁻¹ * (dg t)⁻¹ with hy
    have hyU : Uni y := by
      intro a c hca
      rw [hy, Units.val_mul, dgR, Units.val_mul, wlR, Units.val_mul, wlL, hv, of_apply]
      rcases eq_or_lt_of_le hca with h | h
      · subst h
        rw [if_pos rfl]
        have : tri b (Fin.rev c) (Fin.rev c) = (t c).val := by
          rw [ht]; simp only [duv b hb]; simp [tri, dgT]
        rw [this]; simp
      · rw [if_neg (ne_of_gt h)]
        have h' : ¬ Fin.rev c ≤ Fin.rev a := by rw [Fin.rev_le_rev]; exact not_le.mpr h
        simp [tri, h']
    have e : wl r * (ArchimedeanWhittakerIntegrals.lw b * o) = y * dg t * (wl r * o) := by rw [hy]; group
    rw [e, hf.2 y t _ hyU]
    congr 1
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h1 : (Fin.revPerm a : Fin r) = Fin.rev a := rfl
    have h2 : t (Fin.rev a) = du b a := by rw [ht]; simp
    have h3 : X.getD (Fin.rev a).val 0 = xr r X a := by
      unfold xr; congr 1; rw [Fin.val_rev]; omega
    rw [h1, h2, h3, duv b hb]
    congr 2
    rw [Fin.val_rev]
    have : a.val + 1 ≤ r := a.isLt
    push_cast [Nat.cast_sub this]; ring
  · apply Units.ext
    show (ArchimedeanWhittakerIntegrals.lw b).val.det = _
    rw [hv, det_lowerTriangular_eq_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun a _ => (duv b hb a).symm

end GeneralLinearForms.Proofs₂.LowerTriangularCoordinates
