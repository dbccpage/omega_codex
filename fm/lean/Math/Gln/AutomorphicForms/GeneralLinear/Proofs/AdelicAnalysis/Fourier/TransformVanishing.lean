import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.CharacterOnIntegralAdeles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PureTensorFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem sigmaFinite_ofReal_smul₂ {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (a : ℝ) : SigmaFinite (ENNReal.ofReal a • μ) :=
  inferInstanceAs (SigmaFinite (Real.toNNReal a • μ))

theorem pi_smul' {m : ℕ} {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (a : ℝ) :
    Measure.pi (fun _ : Fin m => ENNReal.ofReal a • μ) = ENNReal.ofReal a ^ m • Measure.pi fun _ => μ := by
  have := sigmaFinite_ofReal_smul₂ μ a
  refine Measure.pi_eq fun s hs => ?_
  simp [Measure.smul_apply, Measure.pi_pi, Finset.prod_mul_distrib]

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem one_dim (B : AdeleComponentProperties k) (hH : (muA k).IsAddHaarMeasure) {c : ℝ}
    (hc : ((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf = ENNReal.ofReal c • (volume : Measure (EE k)))
    (hs : ∀ a : (Ad k)ˣ, (muA k).map (a.val * ·) = ENNReal.ofReal (Real.exp (-ln a)) • muA k)
    {M : (Ad k)ˣ} {e : Ad k} (hM : pinf M.val = 1) (he : pinf e = 0) :
    ((muA k).restrict {x | IsIntegralAdele₂ ((M⁻¹).val * (x - e))}).map pinf =
      ENNReal.ofReal (c * Real.exp (ln M)) • (volume : Measure (EE k)) := by
  have hT : Measurable (fun x : Ad k => M.val * x + e) := ((continuous_const.mul continuous_id).add continuous_const).measurable
  have h1 : (muA k).map (fun x => M.val * x + e) = ENNReal.ofReal (Real.exp (-ln M)) • muA k := by
    have : (fun x : Ad k => M.val * x + e) = (· + e) ∘ (M.val * ·) := rfl
    rw [this, ← Measure.map_map (f := fun x : Ad k => M.val * x) (g := fun x : Ad k => x + e) (continuous_id.add continuous_const).measurable (continuous_const.mul continuous_id).measurable,
      hs, Measure.map_smul _ (measurable_add_const e).aemeasurable, map_add_right_eq_self]
  have h2 : muA k = ENNReal.ofReal (Real.exp (ln M)) • (muA k).map (fun x => M.val * x + e) := by
    rw [h1, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  have hS : MeasurableSet {x : Ad k | IsIntegralAdele₂ ((M⁻¹).val * (x - e))} :=
    (B.opn.isOpen.preimage (continuous_const.mul (continuous_id.sub continuous_const))).measurableSet
  have hpre : (fun x => M.val * x + e) ⁻¹' {x | IsIntegralAdele₂ ((M⁻¹).val * (x - e))} = {x | IsIntegralAdele₂ x} := by
    ext x; simp [← mul_assoc]
  have hco : pinf ∘ (fun x : Ad k => M.val * x + e) = pinf := by
    funext x; simp [hM, he]
  conv_lhs => rw [h2]
  rw [Measure.restrict_smul, Measure.restrict_map hT hS, hpre, Measure.map_smul _ B.cont.1.measurable.aemeasurable, Measure.map_map B.cont.1.measurable hT,
    hco, hc, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

theorem prod_dim (B : AdeleComponentProperties k) (hH : (muA k).IsAddHaarMeasure) {c : ℝ}
    (hc : ((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf = ENNReal.ofReal c • (volume : Measure (EE k)))
    (hs : ∀ a : (Ad k)ˣ, (muA k).map (a.val * ·) = ENNReal.ofReal (Real.exp (-ln a)) • muA k)
    {m : ℕ} {M : (Ad k)ˣ} {e : Fin m → Ad k} (hM : pinf M.val = 1) (he : ∀ i, pinf (e i) = 0) :
    ((muP k (Fin m)).restrict {x | ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i))}).map (fun x => pinf ∘ x) =
      ENNReal.ofReal (c * Real.exp (ln M)) ^ m • (volume : Measure (Fin m → EE k)) := by
  have h0 : {x : Fin m → Ad k | ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i))} =
      Set.univ.pi fun i => {x | IsIntegralAdele₂ ((M⁻¹).val * (x - e i))} := by ext; simp
  have h1 := fun i => one_dim B hH hc hs hM (he i)
  have : ∀ i, SigmaFinite (((muA k).restrict {x | IsIntegralAdele₂ ((M⁻¹).val * (x - e i))}).map pinf) := fun i => by
    rw [h1 i]; exact sigmaFinite_ofReal_smul₂ _ _
  rw [h0, muP, Measure.restrict_pi_pi]
  have h2 := Measure.pi_map_pi (μ := fun i => (muA k).restrict {x | IsIntegralAdele₂ ((M⁻¹).val * (x - e i))})
    (f := fun _ => (pinf : Ad k → EE k)) (fun i => B.cont.1.measurable.aemeasurable)
  change Measure.map (fun (x : Fin m → Ad k) i => pinf (x i)) _ = _
  rw [h2]
  simp only [h1]
  rw [pi_smul', volume_pi]

theorem integral_adele_add_iff_of_right (B : AdeleComponentProperties k) {a b : Ad k} (hb : IsIntegralAdele₂ b) : IsIntegralAdele₂ (a + b) ↔ IsIntegralAdele₂ a :=
  ⟨fun h => by simpa using integralAdele_add B h (neg_integralAdele hb), fun h => integralAdele_add B h hb⟩

theorem fourier_pureTensor_eq_zero (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) {m : ℕ} (hH : (muP k (Fin m)).IsAddHaarMeasure) {M : (Ad k)ˣ} {e y t : Fin m → Ad k}
    (f : (Fin m → EE k) → ℂ) (h0 : ∀ i, pinf (t i) = 0) (h1 : ∀ i, IsIntegralAdele₂ ((M⁻¹).val * t i)) (h2 : psi (t ⬝ᵥ y) ≠ 1) :
    ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) y = 0 := by
  set F : (Fin m → Ad k) → ℂ := fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0 with hF
  have hFt : ∀ x, F (x + t) = F x := fun x => by
    have a1 : (∀ i, IsIntegralAdele₂ ((M⁻¹).val * ((x + t) i - e i))) ↔ ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) := by
      refine forall_congr' fun i => ?_
      have : (M⁻¹).val * ((x + t) i - e i) = (M⁻¹).val * (x i - e i) + (M⁻¹).val * t i := by
        rw [Pi.add_apply]; ring
      rw [this, integral_adele_add_iff_of_right B (h1 i)]
    have a2 : pinf ∘ (x + t) = pinf ∘ x := by funext i; simp [h0 i]
    simp only [hF, a1, a2]
  have key : ft F y = conj (psi (t ⬝ᵥ y)) * ft F y := by
    unfold ft
    conv_lhs => rw [← integral_add_right_eq_self _ t]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hFt, add_dotProduct, P.add, map_mul]
    ring
  have hne : conj (psi (t ⬝ᵥ y)) ≠ 1 := fun h => h2 (by simpa using congrArg conj h)
  have : (1 - conj (psi (t ⬝ᵥ y))) * ft F y = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))

end GeneralLinearForms.Proofs₂.PureTensorFourierTransform
