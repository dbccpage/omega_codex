import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.ChangeOfCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.TorusIntegralRootProduct (T P rt' P_step prod_rootCoordinate_eq P_top T_P T_mul lint_pi)

variable {k : Type} [Field k] [NumberField k]

theorem torusLogNorm_cons {m : ℕ} (a : (Ad k)ˣ) (b : Fin m → (Ad k)ˣ) (j : ℕ) (hj : 1 ≤ j) :
    torusLogNorm ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => (Ad k)ˣ) 0).symm (a, b)) j =
      torusLogNorm ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => (Ad k)ˣ) 0).symm (1, b)) j := by
  unfold torusLogNorm T
  split_ifs with h
  · have e : (⟨j, h⟩ : Fin (m + 1)) = Fin.succ ⟨j - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero', Fin.cons_succ]
  · rfl

theorem splitC (hl : IdeleLogNormProperties k) [AdeleTopologyProperties k] {m p : ℕ} (hp : 0 < p) (f : (Ad k)ˣ → ℝ≥0∞) (hf : Measurable f)
    (hinv : ∀ s a, f (zr k s * a) = f a) (Hf : ℝ → ℝ≥0∞) (hH : Measurable Hf)
    (ψ : Fin (m + 1) → (Ad k)ˣ → ℝ≥0∞) (hψ : ∀ j, Measurable (ψ j)) (h0 : ∀ a, ψ 0 a = 1) :
    ∫⁻ u, f (u 0) * Hf (p * ln (u 0) + WeightedCoordinateSum p (m + 1) (torusLogNorm u)) * ∏ j, ψ j (u j)
      ∂Measure.pi (fun _ : Fin (m + 1) => (Measure.haar : Measure (Ad k)ˣ)) =
    (∫⁻ a, f a * ind (p * ln a) ∂Measure.haar) * (∫⁻ y, Hf y) * ∏ i : Fin m, ∫⁻ a, ψ i.succ a ∂Measure.haar := by
  set μ := (Measure.haar : Measure (Ad k)ˣ)
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => (Ad k)ˣ) 0
  set G := fun u : Fin (m + 1) → (Ad k)ˣ => f (u 0) * Hf (p * ln (u 0) + WeightedCoordinateSum p (m + 1) (torusLogNorm u)) * ∏ j, ψ j (u j)
  have hG : Measurable G := by
    have h1 : Measurable fun u : Fin (m + 1) → (Ad k)ˣ => p * ln (u 0) + WeightedCoordinateSum p (m + 1) (torusLogNorm u) :=
      ((continuous_const.mul (hl.cont.comp (continuous_apply 0))).add (continuous_weightedCoordinateSum hl p)).measurable
    exact ((hf.comp (measurable_pi_apply 0)).mul (hH.comp h1)).mul
      (Finset.measurable_prod _ fun j _ => (hψ j).comp (measurable_pi_apply j))
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
  rw [show ∫⁻ u, f (u 0) * Hf (p * ln (u 0) + WeightedCoordinateSum p (m + 1) (torusLogNorm u)) * ∏ j, ψ j (u j)
      ∂Measure.pi (fun _ : Fin (m + 1) => μ) = ∫⁻ u, G u ∂Measure.pi (fun _ : Fin (m + 1) => μ) from rfl,
    MeasurePreserving.lintegral_map_equiv G _ e]
  set R := fun b : Fin m → (Ad k)ˣ => WeightedCoordinateSum p (m + 1) (torusLogNorm (E.symm (1, b)))
  have h2 : ∀ (a : (Ad k)ˣ) (b : Fin m → (Ad k)ˣ), G (E.symm (a, b)) = (∏ i : Fin m, ψ i.succ (b i)) * (f a * Hf (p * ln a + R b)) := by
    intro a b
    have hR : WeightedCoordinateSum p (m + 1) (torusLogNorm (E.symm (a, b))) = R b := weightedCoordinateSum_congr hp _ _ fun j hj => torusLogNorm_cons a b j hj
    simp only [G, hR, Fin.prod_univ_succ]
    simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply, h0]
    ring
  have hGe : Measurable fun x : (Ad k)ˣ × (Fin m → (Ad k)ˣ) => G (E.symm x) := hG.comp E.symm.measurable
  rw [show ∀ F : (Ad k)ˣ × (Fin m → (Ad k)ˣ) → ℝ≥0∞, ∫⁻ a, F a ∂(μ.prod (Measure.pi fun j : Fin m =>
      (fun _ : Fin (m + 1) => μ) ((0 : Fin (m + 1)).succAbove j))) = ∫⁻ a, F a ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) from fun _ => rfl,
    lintegral_prod_symm _ hGe.aemeasurable]
  have h3 : ∀ b : Fin m → (Ad k)ˣ, ∫⁻ a, G (E.symm (a, b)) ∂μ =
      (∏ i : Fin m, ψ i.succ (b i)) * ((∫⁻ a, f a * ind (p * ln a) ∂μ) * ∫⁻ y, Hf y) := by
    intro b
    simp_rw [h2]
    rw [lintegral_const_mul _ (f := fun a => f a * Hf (p * ln a + R b)) (hf.mul (hH.comp ((measurable_const.mul hl.cont.measurable).add_const _))),
      L1 hl f hf hinv p (by exact_mod_cast hp) Hf hH (R b)]
  simp_rw [h3]
  rw [lintegral_mul_const _ (Finset.measurable_prod _ fun i _ => (hψ i.succ).comp (measurable_pi_apply i)),
    lint_pi μ m (fun i => ψ i.succ) (fun i => hψ i.succ)]
  ring

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
