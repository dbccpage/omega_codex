import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModulusPowerProductNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → UnipotentAbsIntegralTransform := by
  intro hsc hch hnh 𝕜 _ _ _ μ hμ n L f hf y t g hy
  have := hμ
  obtain ⟨h1, h2, h3, -, h5⟩ := hnh 𝕜 μ hμ n
  obtain ⟨mmul, mpos, -, -⟩ := hch 𝕜
  have hS := (h5 y hy).1
  have fc := f_cont f hf.1
  set c : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 := fun p => (t p.1.2).val / (t p.1.1).val with hc
  have c0 : ∀ p, c p ≠ 0 := fun p => div_ne_zero (t _).ne_zero (t _).ne_zero
  set P : ℂ := ∏ i : Fin n, ch (L.getD i 0) (t (Fin.rev i)) * mp (t (Fin.rev i)).val (((n : ℂ) - 1) / 2 - i.val) with hP
  have hF : Measurable fun z : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ‖f (wl n * nN z * g)‖ₑ :=
    (fc.comp ((continuous_const.mul h3).mul continuous_const)).enorm.measurable
  have hD : Measurable (fun (z : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) p => c p * z p) :=
    measurable_pi_lambda fun p => (measurable_pi_apply p).const_mul _
  have pt : ∀ z, ‖f (wl n * nN z * (y * dg t * g))‖ₑ = ‖P‖ₑ * ‖f (wl n * nN (fun p => c p * cN (nN z * y) p) * g)‖ₑ := by
    intro z
    have e1 : nN z * y = nN (cN (nN z * y)) := (h2 _ (uni_mul (h1 z).1 hy)).symm
    have e2 : wl n * nN z * (y * dg t * g) = 1 * dg (fun i => t (Fin.rev i)) * (wl n * nN (fun p => c p * cN (nN z * y) p) * g) := by
      calc _ = wl n * ((nN z * y) * dg t) * g := by group
        _ = wl n * (dg t * nN (fun p => c p * cN (nN z * y) p)) * g := by rw [e1, unipotent_mul_torusDiag h1, ← e1]
        _ = (wl n * dg t) * nN (fun p => c p * cN (nN z * y) p) * g := by group
        _ = _ := by rw [longElement_mul_torusDiag]; group
    rw [e2, hf.2 1 _ _ (fun a b _ => by simp [Matrix.one_apply]), enorm_mul]
  simp only [pt]
  have m2 : Measurable (fun z : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ‖f (wl n * nN (fun p => c p * z p) * g)‖ₑ) := hF.comp hD
  have m3 : Measurable (fun z : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ‖f (wl n * nN (fun p => c p * cN (nN z * y) p) * g)‖ₑ) := m2.comp hS.measurable
  have i1 := hS.lintegral_comp m2
  have i2 := lintegral_map (μ := Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => μ) hF hD
  beta_reduce at i1 i2
  rw [lintegral_const_mul _ m3, i1, ← i2, scal hsc μ hμ c c0, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ofReal_norm, P_norm hch, ← ENNReal.ofReal_prod_of_nonneg (fun p _ => inv_nonneg.2 (mpos _ (c0 p)).le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (mpos _ (t i).ne_zero) _).le)]
  congr 1
  have e : ∀ p, (md (c p))⁻¹ = (md (t p.1.2).val / md (t p.1.1).val)⁻¹ := fun p => by
    have : md (c p) * md (t p.1.1).val = md (t p.1.2).val := by
      rw [← mmul, hc]; congr 1; field_simp
    rw [← this, mul_div_assoc, div_self (mpos _ (t p.1.1).ne_zero).ne', mul_one]
  rw [Finset.prod_congr rfl fun p _ => e p, cnt n (fun i => md (t i).val) (fun i => mpos _ (t i).ne_zero), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (mpos _ (t i).ne_zero)]
  congr 1; ring

end GeneralLinearForms.Proofs₂.ModulusPowerProductNorm
