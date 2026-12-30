import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem avg_mul (c : ℂ) (F : (ι → Ad k) → ℂ) : avg (fun x => c * F x) = c * avg F := integral_const_mul _ _

instance : FirstCountableTopology (G k n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _

theorem op (a : (ι → Ad k) → G k n) (w : (ι → Ad k) → ℂ) (ha : Continuous a) (hw : Continuous w) (h1 : ∀ x, ‖w x‖ ≤ 1) :
    ∃ L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n, (∀ φ, ‖L φ‖ ≤ ‖φ‖) ∧ ∀ φ g, L φ g = avg fun x => φ (a x * g) * w x := by
  have A := adelicAnalysis_average_holds k ι
  have hc : ∀ φ : AdelicBoundedContinuous k n, Continuous fun g => avg fun x => φ (a x * g) * w x := fun φ => A.cont _ _
    ((φ.continuous.comp ((ha.comp continuous_snd).mul continuous_fst)).mul (hw.comp continuous_snd))
  have hi : ∀ (φ : AdelicBoundedContinuous k n) g, IntegrableOn (fun x => φ (a x * g) * w x) _ _ := fun φ g => A.int _ ((φ.continuous.comp (ha.mul continuous_const)).mul hw)
  have hb : ∀ (φ : AdelicBoundedContinuous k n) g, ‖avg fun x => φ (a x * g) * w x‖ ≤ ‖φ‖ := fun φ g => A.le _ _ fun x => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (h1 x)).trans (φ.norm_coe_le_norm _)
  let T : AdelicBoundedContinuous k n →ₗ[ℂ] AdelicBoundedContinuous k n :=
    { toFun := fun φ => BoundedContinuousFunction.ofNormedAddCommGroup _ (hc φ) _ (hb φ)
      map_add' := fun φ φ' => by
        ext g
        refine Eq.trans ?_ (integral_add (hi φ g) (hi φ' g))
        show avg _ = avg _
        simp only [BoundedContinuousFunction.add_apply, add_mul]
      map_smul' := fun c φ => by
        ext g
        refine Eq.trans ?_ (avg_mul c fun x => φ (a x * g) * w x)
        show avg _ = avg _
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_assoc] }
  have hT : ∀ φ, ‖T φ‖ ≤ ‖φ‖ := fun φ => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) (hb φ)
  exact ⟨T.mkContinuous 1 fun φ => by rw [one_mul]; exact hT φ, hT, fun _ _ => rfl⟩

def IsRationalContinuousAdditive (f : (ι → Ad k) → μ → Ad k) : Prop := Continuous f ∧ (∀ x y, f (x + y) = f x + f y) ∧ ∀ ξ, ∃ ζ, f (ra ξ) = ra ζ

theorem smear {F : (μ → Ad k) → ℂ} (hF : Continuous F) (hP : Per F) {f : (ι → Ad k) → μ → Ad k} (hf : IsRationalContinuousAdditive f) {F' : (μ → Ad k) → ℂ}
    (e : F' = fun z => avg fun x => F (z + f x)) : Continuous F' ∧ Per F' ∧ avg F' = avg F ∧ ∀ z x, F' (z + f x) = F' z := by
  subst e
  have c := hf.1
  have hc : Continuous (Function.uncurry fun z x => F (z + f x)) := by unfold Function.uncurry; fun_prop
  refine ⟨(adelicAnalysis_average_holds k ι).cont _ _ hc, fun ξ z => by simp only [add_assoc, hP ξ], ?_, fun z x => ?_⟩
  · rw [(adelicAnalysis_average_holds k μ).swap ι _ hc]
    simp only [(adelicAnalysis_average_holds k μ).shift F _ hF hP, L_c69.avg_const adelicAnalysis_average_holds]
  · beta_reduce
    rw [← (adelicAnalysis_average_holds k ι).shift (fun y => F (z + f y)) x (by fun_prop) fun ξ y => by
      obtain ⟨ζ, e⟩ := hf.2.2 ξ
      simp only [hf.2.1, e, add_left_comm z, hP ζ]]
    simp only [hf.2.1, add_assoc, add_comm (f x)]

theorem split {F : (μ → Ad k) → ℂ} (hF : Continuous F) (hP : Per F) {f : (ι → Ad k) → μ → Ad k} {g : (κ → Ad k) → μ → Ad k} (hf : IsRationalContinuousAdditive f) (hg : IsRationalContinuousAdditive g)
    (h : ∀ z, ∃ x y, z = f x + g y) : avg F = avg fun x => avg fun y => F (f x + g y) := by
  obtain ⟨c1, p1, a1, i1⟩ := smear hF hP hg rfl
  obtain ⟨-, -, a2, i2⟩ := smear c1 p1 hf rfl
  rw [← a1, ← a2, ← L_c69.avg_const (k := k) adelicAnalysis_average_holds μ (avg fun x => avg fun y => F (f x + g y))]
  congr 1; funext z
  obtain ⟨x, y, rfl⟩ := h z
  rw [add_comm (f x), i2]
  congr 1; funext x
  rw [add_comm (g y)]; exact i1 _ _

theorem four {F : (ι → Ad k) → ℂ} (hF : Continuous F) (hP : Per F) : ‖F 0‖ₑ ≤ ∑' ξ, ‖cf F ξ‖ₑ := by
  rcases eq_or_ne (∑' ξ, ‖cf F ξ‖ₑ) ⊤ with h | h
  · rw [h]; exact le_top
  · have := adelic_analysis_fourier_statement k ι F hF hP (by simpa using ENNReal.summable_toReal h) 0
    rw [← this.tsum_eq]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun ξ => ?_)
    rw [enorm_mul, ← ofReal_norm (psi _), (adelic_analysis_additive_character k).2.1]; simp

theorem unfold {f : (ι → Ad k) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Set.univ.pi fun _ => D0 k, ∑' ξ : ι → k, f (-ra ξ + z) ∂muP k ι = ∫⁻ z, f z ∂muP k ι := by
  have A := adelicAnalysis_average_holds k ι
  have := A.haar
  have : Countable k := Countable.of_equiv _ (Module.finBasis ℚ k).equivFun.toEquiv.symm
  have := Countable.of_equiv _ (PoissonUnfolding.eqv (k := k) (ι := ι))
  rw [A.dom.lintegral_eq_tsum' f, ← (PoissonUnfolding.eqv (k := k) (ι := ι)).tsum_eq, lintegral_tsum (f := fun (ξ : ι → k) z => f (-ra ξ + z)) fun ξ => (hf.comp (measurable_const_add _)).aemeasurable]
  rfl

theorem subst {f : (Fin n → Ad k) → ℝ≥0∞} (hf : Measurable f) (h : G k n) :
    ∫⁻ z, f z ∂muP k _ = .ofReal (Real.exp (lnd h)) * ∫⁻ z, f (h.val *ᵥ z) ∂muP k _ := by
  have e := reduction_theory_linear_statement k n (transposeInverse₃ h⁻¹)
  have e1 : lnd (transposeInverse₃ h⁻¹) = lnd h := congrArg ln (Units.ext (det_transpose h.val))
  have e2 : (fun z : Fin n → Ad k => z ᵥ* (transposeInverse₃ h⁻¹).val) = fun z => h.val *ᵥ z := funext fun z => vecMul_transpose h.val z
  rw [e1, e2] at e
  rw [← lintegral_map hf (by fun_prop : Continuous fun z : Fin n → Ad k => h.val *ᵥ z).measurable, e, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

theorem exists_lintegral_prod_lt_top : ∃ j, ∀ N : (Ad k)ˣ, pinf N.val = 1 → ∫⁻ z, .ofReal (∏ a, gz j N (z a)) ∂muP k ι < ⊤ := by
  refine ⟨Module.finrank ℝ (EE k) + 1, fun N hN => ?_⟩
  set j := Module.finrank ℝ (EE k) + 1 with hj
  have B := adelic_analysis_basis_statement k
  obtain ⟨h0, -, c, -, hc⟩ := adelicAnalysis_measure_holds k
  have h1 : Integrable (gz j (1 : (Ad k)ˣ)) (muA k) := by
    have i1 : Integrable (fun x : EE k => (1 + ‖x‖) ^ (-(j : ℝ))) (ENNReal.ofReal c • volume) :=
      (integrable_one_add_norm (by rw [hj]; push_cast; linarith)).smul_measure ENNReal.ofReal_ne_top
    rw [← hc] at i1
    have i2 := (integrable_indicator_iff B.opn.isOpen.measurableSet).2 (i1.comp_measurable B.cont.1.measurable)
    convert i2 using 1
    funext x
    simp only [gz, Set.indicator, Set.mem_ofPred_eq, Units.val_one, one_mul, Function.comp]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h2 : Integrable (gz j N) (muA k) := by
    have i1 := h1.smul_measure (c := .ofReal (Real.exp (-ln N))) ENNReal.ofReal_ne_top
    rw [← adelic_analysis_aux_three k N] at i1
    convert i1.comp_measurable (measurable_const_mul _) using 1
    funext x
    simp [gz, hN]
  exact (Integrable.fintype_prod (f := fun _ : ι => gz j N) (μ := fun _ => muA k) fun _ => h2).lintegral_lt_top

end RootExchange₄
end GeneralLinearForms.Growth
