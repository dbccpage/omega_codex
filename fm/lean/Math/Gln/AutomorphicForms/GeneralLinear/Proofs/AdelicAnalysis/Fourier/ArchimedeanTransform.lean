import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.ChangeOfVariables

open NumberField MeasureTheory Measure Complex Matrix
open scoped Classical ContDiff ComplexConjugate

namespace GeneralLinearForms.Proofs₂.ArchimedeanFourierTransform₃
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem trace_single {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A] [Module.Free ℝ A] [Module.Finite ℝ A]
    (i : ι) (a : A) : Algebra.trace ℝ (ι → A) (Pi.single i a) = Algebra.trace ℝ A a := by
  classical
  let b := Module.Free.chooseBasis ℝ A
  rw [Algebra.trace_eq_matrix_trace (Pi.basis fun _ : ι => b), Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace,
    Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_repr, Pi.basis_apply, Pi.mul_apply, Pi.single_eq_same]
  · intro j _ hj
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_repr, Pi.basis_apply, Pi.mul_apply,
      Pi.single_eq_of_ne hj, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · simp

theorem nd (k : Type) [Field k] [NumberField k] (z : EE k) (h : ∀ y, Algebra.trace ℝ (EE k) (y * z) = 0) : z = 0 := by
  classical
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have h1 := h (Pi.single w 1, 0)
    rw [Algebra.trace_prod_apply] at h1
    have e : (Pi.single w (1 : ℝ) : {w : InfinitePlace k // w.IsReal} → ℝ) * z.1 = Pi.single w (z.1 w) := by
      ext j; by_cases hj : j = w
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    simp only [Prod.fst_mul, Prod.snd_mul, zero_mul, map_zero, add_zero, e, trace_single, Algebra.trace_self_apply] at h1
    exact h1
  · have e : ∀ c : ℂ, (Pi.single w c : {w : InfinitePlace k // w.IsComplex} → ℂ) * z.2 = Pi.single w (c * z.2 w) := fun c => by
      ext j; by_cases hj : j = w
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    have h2 : ∀ c : ℂ, 2 * (c * z.2 w).re = 0 := fun c => by
      have h1 := h (0, Pi.single w c)
      rw [Algebra.trace_prod_apply] at h1
      simpa only [Prod.fst_mul, Prod.snd_mul, zero_mul, map_zero, zero_add, e, trace_single, Algebra.trace_complex_apply] using h1
    have a1 := h2 1
    have a2 := h2 I
    simp at a1 a2
    exact Complex.ext a1 a2

theorem main : ArchimedeanFourierTransform := by
  intro k _ _ m
  let B : (Fin m → EE k) →ₗ[ℝ] (Fin m → EE k) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x u => Algebra.trace ℝ (EE k) (x ⬝ᵥ u))
      (fun x x' u => by rw [add_dotProduct, map_add]) (fun r x u => by rw [smul_dotProduct, map_smul])
      (fun x u u' => by rw [dotProduct_add, map_add]) (fun r x u => by rw [dotProduct_smul, map_smul])
  have hB : ∀ u, (∀ x, B x u = 0) → u = 0 := fun u hu => funext fun i => nd k _ fun y => by
    have := hu (Pi.single i y)
    rwa [LinearMap.mk₂_apply, single_dotProduct] at this
  have bs0 : BorelSpace (EE k) := Prod.borelSpace
  have bs : BorelSpace (Fin m → EE k) := Pi.borelSpace
  have i1 : (volume : Measure (EE k)).IsAddHaarMeasure := inferInstance
  have i2 : MeasurableAdd (EE k) := inferInstance
  have i3 : SigmaFinite (volume : Measure (EE k)) := inferInstance
  have i4 : (volume : Measure (Fin m → EE k)).IsAddHaarMeasure := inferInstance
  obtain ⟨c, hc⟩ := gen (volume : Measure (Fin m → EE k)) B hB
  refine ⟨c, fun V _ _ _ v hv hs v' hv' => ?_⟩
  have e1 : ∀ t : EE k, conj (ee t) = cexp (↑(-2 * Real.pi * Algebra.trace ℝ (EE k) t) * I) := fun t => by
    rw [ee, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast; ring
  have e2 : ∀ t : EE k, ee t = cexp (↑(2 * Real.pi * Algebra.trace ℝ (EE k) t) * I) := fun t => by
    rw [ee]; congr 1; push_cast; ring
  obtain ⟨a1, a2, a3⟩ := hc V v hv hs v' fun u => by
    rw [hv' u]; simp only [e1]; rfl
  refine ⟨a1, a2, fun x => ?_⟩
  rw [a3 x]; simp only [e2]; rfl

end GeneralLinearForms.Proofs₂.ArchimedeanFourierTransform₃
