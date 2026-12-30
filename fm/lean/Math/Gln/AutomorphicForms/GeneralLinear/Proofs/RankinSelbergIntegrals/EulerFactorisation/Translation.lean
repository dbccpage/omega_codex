import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorisationTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem logNormDet_mul₇ (hom : ReductionTheoryDef3) {m : ℕ} (g h : G k m) : lnd (g * h) = lnd g + lnd h := (hom k m).lnd.2.1 g h

theorem logNormDet_unipotent₂ (hmat : St_mat) (hom : ReductionTheoryDef3) {m : ℕ} {y : G k m} (hy : Uni y) : lnd y = 0 := by
  have h1 : lnd (1 : G k m) = 0 := by
    have := logNormDet_mul₇ hom (1 : G k m) 1; rw [mul_one] at this; linarith
  have : GeneralLinearGroup.det y = GeneralLinearGroup.det (1 : G k m) := by
    rw [map_one]; exact ((hmat (Ad k) m).z0 y).2.2.2.2.2.2 hy
  unfold lnd at h1 ⊢; rw [this]; exact h1

variable [AdeleTopologyProperties k]

theorem main : ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_trans → ReductionTheory.St_mod → GeneralLinearForms.RankinSelbergIntegrals.TorusTranslationIntegrability := by
  intro hmat hom htr hmod k _ _ _ m H t w hH hZ
  set δ := Real.exp (∑ i, ((m : ℝ) - 1 - 2 * i.val) * ln (t i))
  set F' : G k m → ℂ := fun g => H g * exp (w * lnd g)
  set F : G k m → ℂ := fun g => F' (dg t * g)
  have hlm : Measurable (lnd : G k m → ℝ) := (hom k m).lnd.1.measurable
  have hF' : Measurable F' := hH.mul (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp hlm)))
  have hF : Measurable F := hF'.comp (measurable_const_mul _)
  have hZ' : ∀ h : ℂ → ℝ≥0∞, IsInvariantUnipotentTrivialColumns 0 (fun g => h (F' g)) := by
    intro h y g hy
    have hu : Uni y := ((hmat (Ad k) m).z0 y).2.1.mpr hy
    simp only [F', hZ y g hy, logNormDet_mul₇ hom, logNormDet_unipotent₂ hmat hom hu, zero_add]
  have key := htr (G k m) (G k m) (qm k m 0) (qm k m 0) F F' δ (Real.exp_pos _) hF hF' (fun h hh _ =>
    ((hmod k m).1 (fun g => h (F' g)) t (hh.comp hF') (hZ' h)))
  have hne : exp (w * lnd (dg t : G k m)) ≠ 0 := Complex.exp_ne_zero _
  have hfe : F = fun g => exp (w * lnd (dg t : G k m)) * (H (dg t * g) * exp (w * lnd g)) := by
    funext g; simp only [F, F', logNormDet_mul₇ hom]; push_cast; rw [mul_add, Complex.exp_add]; ring
  rw [hfe, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne), integral_const_mul] at key
  refine ⟨key.1.symm, ?_⟩
  have e2 := congrArg (fun z => exp (-(w * lnd (dg t : G k m))) * z) key.2
  simp only [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at e2
  rw [e2]; ring

end GeneralLinearForms.Proofs₂.EulerFactorisationTranslation
