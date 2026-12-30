import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.DeterminantScaling

open MeasureTheory Matrix Set
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalFieldLinearChange

variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

theorem poly_null (μ : Measure K) [SigmaFinite μ] [NullSingletonClass μ] : ∀ (m : ℕ) (p : MvPolynomial (Fin m) K), p ≠ 0 →
    (Measure.pi fun _ : Fin m => μ) {x | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have : {x : Fin 0 → K | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      rw [p.eq_C_of_isEmpty] at hp ⊢
      simp only [MvPolynomial.eval_C, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hp (by rw [h, map_zero])
    rw [this, measure_empty]
  | m + 1, p, hp => by
    set q := MvPolynomial.finSuccEquiv K m p with hqdef
    have hq : q ≠ 0 := by
      intro h; apply hp
      exact (MvPolynomial.finSuccEquiv K m).injective (by rw [← hqdef, h, map_zero])
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq
    have ih := poly_null μ m q.leadingCoeff hlc
    have hc : Continuous fun z : K × (Fin m → K) => MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (m + 1) → K) p :=
      (MvPolynomial.continuous_eval p).comp (by fun_prop)
    have hmeas : MeasurableSet {z : K × (Fin m → K) | MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (m + 1) → K) p = 0} :=
      (isClosed_eq hc continuous_const).measurableSet
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ => K) 0).symm ⁻¹' {x : Fin (m + 1) → K | MvPolynomial.eval x p = 0} =
        {z : K × (Fin m → K) | MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (m + 1) → K) p = 0} := by
      ext z
      simp only [mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
      rfl
    rw [← (e.symm _).measure_preimage_equiv, hpre, Measure.prod_apply_symm hmeas]
    have h : ∀ᵐ y ∂(Measure.pi fun _ : Fin m => μ),
        μ ((fun t => (t, y)) ⁻¹' {z : K × (Fin m → K) | MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (m + 1) → K) p = 0}) = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 ih] with y hy
      have hy' : MvPolynomial.eval y q.leadingCoeff ≠ 0 := hy
      have hQ : Polynomial.map (MvPolynomial.eval y) q ≠ 0 := by
        intro h0
        apply hy'
        have := congrArg (fun r => Polynomial.coeff r q.natDegree) h0
        simpa [Polynomial.coeff_map] using this
      refine measure_mono_null ?_ ((Polynomial.finite_setOfPred_isRoot hQ).measure_zero μ)
      intro t ht
      simp only [mem_preimage, mem_ofPred_eq] at ht
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at ht
      exact ht
    exact (lintegral_congr_ae (g := fun _ => 0) h).trans lintegral_zero

theorem sing_null (μ : Measure K) [SigmaFinite μ] [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ), IsUnit (of x) := by
  set P := det (mvPolynomialX (Fin n) (Fin n) K) with hP0
  have hP : P ≠ 0 := det_mvPolynomialX_ne_zero (Fin n) K
  set e := Fintype.equivFin (Fin n × Fin n)
  have hR : MvPolynomial.rename e P ≠ 0 := by
    intro h; apply hP
    exact MvPolynomial.rename_injective e e.injective (by rw [h, map_zero])
  have h1 := poly_null μ _ _ hR
  have hA := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e.symm (MeasurableEquiv.refl K)
    (fun _ => ⟨MeasurableEquiv.measurable _, Measure.map_id⟩)
  have hev : ∀ f : Fin n × Fin n → K, MvPolynomial.eval f P = det (of fun i j => f (i, j)) := by
    intro f
    rw [hP0, RingHom.map_det]
    exact congrArg det (mvPolynomialX_mapMatrix_eval (fun i j => f (i, j)))
  have hZ : MeasurableSet {f : Fin n × Fin n → K | MvPolynomial.eval f P = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet
  have h2 : (Measure.pi fun _ : Fin n × Fin n => μ) {f | MvPolynomial.eval f P = 0} = 0 := by
    rw [← hA.measure_preimage_equiv]
    refine (measure_mono_null ?_ h1)
    intro y hy
    simp only [mem_preimage, mem_ofPred_eq] at hy ⊢
    rw [MvPolynomial.eval_rename]
    convert hy using 2
    rfl
  have h3 := (measurePreserving_uncurry_pi (α := Fin n) (β := Fin n) μ).measure_preimage hZ.nullMeasurableSet
  rw [h2] at h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with x hx
  simp only [mem_preimage, mem_ofPred_eq, hev] at hx
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hx

end GeneralLinearForms.GodementJacquet.LocalFieldLinearChange
