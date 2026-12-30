import Mathlib

namespace ArthurParameters.Spectrum
open MeasureTheory Measure Filter Function
open scoped ENNReal
variable {A S T X Y : Type} [Group A] [Group S] [Group T] [MulAction A X] [MulAction S Y] [MulAction.IsPretransitive S Y]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableMul S] [MeasurableMul T] [MeasurableSMul₂ A X] [MeasurableConstSMul S Y]

theorem lintegral_le_of_fibres (σ : Measure S) [SFinite σ] [NeZero σ] [σ.IsMulRightInvariant] (θ : Measure T) [SFinite θ] [NeZero θ]
    [θ.IsMulRightInvariant] (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure S Y μ] (m : Measure X) [SigmaFinite m]
    [SMulInvariantMeasure A X m] {φ : S →* A} {τ : T →* A} {j : Y → X} (mφ : Measurable φ) (mτ : Measurable τ) (mj : Measurable j)
    (equi : ∀ s y, j (s • y) = φ s • j y) (normal : ∀ s t, ∃ s', φ s * τ t = τ t * φ s') (cover : ∀ x, ∃ t y, τ t • j y = x)
    {F F' : X → ℝ≥0∞} (mF : Measurable F) (mF' : Measurable F') (le : ∀ t, ∫⁻ y, F (τ t • j y) ∂μ ≤ ∫⁻ y, F' (τ t • j y) ∂μ) :
    ∫⁻ x, F x ∂m ≤ ∫⁻ x, F' x ∂m := by
  let Θ (p : T × Y) := τ p.1 • j p.2
  have mΘ : Measurable Θ := by fun_prop
  let m' := (θ.toFinite.prod μ).map Θ
  have pres (s) : MeasurePreserving (φ s • ·) m' m' := ⟨by fun_prop, Measure.ext_of_lintegral _ fun f mf => by
    rw [lintegral_map mf (by fun_prop), lintegral_map mf mΘ, lintegral_map (by fun_prop) mΘ, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun t => ?_
    obtain ⟨s', e⟩ := normal s t
    simpa [Θ, equi, smul_smul, e] using (measurePreserving_smul s' μ).lintegral_comp (f := fun y => f (τ t • j y)) (by fun_prop)⟩
  have orbit (P : X → Prop) (t y y') (h : ∀ᵐ s ∂σ, P (φ s • τ t • j y)) : ∀ᵐ s ∂σ, P (φ s • τ t • j y') := by
    obtain ⟨r, rfl⟩ := MulAction.exists_smul_eq S y y'
    obtain ⟨r', e⟩ := normal r t⁻¹
    rw [map_inv, mul_inv_eq_iff_eq_mul] at e
    simpa [equi, e, mul_smul] using (measurePreserving_mul_right σ r').quasiMeasurePreserving.ae h
  have good (P : X → S → Prop) (mP : MeasurableSet {p : X × S | P p.1 p.2}) (h : ∀ s, ∀ᵐ x ∂m', P x s) :
      ∀ᵐ t ∂θ, ∀ᵐ y ∂μ, ∀ᵐ s ∂σ, P (τ t • j y) s :=
    ae_toFinite (μ := θ) ▸ ae_ae_of_ae_prod (ae_of_ae_map mΘ.aemeasurable ((ae_ae_comm (ν := σ) mP).2 (.of_forall h)))
  have ac : m ≪ m' := .mk fun Z mZ null => by
    have h := good (fun x s => φ s • x ∉ Z) (mZ.compl.preimage (f := fun p : X × S => φ p.2 • p.1) (by fun_prop))
      fun s => (pres s).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 null)
    have (x : X) : ∀ᵐ p ∂θ.prod σ, φ p.2 • τ p.1 • x ∉ Z := by
      refine (ae_prod_iff_ae_ae (mZ.compl.preimage (f := fun p : T × S => φ p.2 • τ p.1 • x) (by fun_prop))).2 ?_
      obtain ⟨r, y, rfl⟩ := cover x
      filter_upwards [(measurePreserving_mul_right θ r).quasiMeasurePreserving.ae h] with t h
      obtain ⟨y', h⟩ := h.exists
      simpa [mul_smul] using orbit (· ∉ Z) _ y' y h
    have _ : NeZero (θ.prod σ) := ⟨measure_univ_ne_zero.1 (by rw [← Set.univ_prod_univ, prod_prod]; simp [NeZero.ne])⟩
    obtain ⟨p, h⟩ := ((ae_ae_comm (μ := m) (p := fun x (p : T × S) => φ p.2 • τ p.1 • x ∉ Z)
      (mZ.compl.preimage (f := fun p : X × T × S => φ p.2.2 • τ p.2.1 • p.1) (by fun_prop))).1
      (.of_forall this)).exists
    rw [← measure_preimage_smul m (φ p.2 * τ p.1), measure_eq_zero_iff_ae_notMem]
    simpa [mul_smul] using h
  have mρ := measurable_rnDeriv m m'
  have h := good (fun x s => m.rnDeriv m' (φ s • x) = m.rnDeriv m' x) (measurableSet_eq_fun (by fun_prop) (by fun_prop)) fun s => by
    simpa only [(pres s).map_eq, (measurePreserving_smul (φ s) m).map_eq] using! (measurableEmbedding_const_smul (φ s)).rnDeriv_map m m'
  rw [← lintegral_rnDeriv_mul ac mF.aemeasurable, ← lintegral_rnDeriv_mul ac mF'.aemeasurable]
  generalize m.rnDeriv m' = ρ at *
  rw [lintegral_map (by fun_prop) mΘ, lintegral_map (by fun_prop) mΘ, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  rw [ae_toFinite]
  filter_upwards [h] with t h
  obtain ⟨y₀, h₀⟩ := h.exists
  have (F : X → ℝ≥0∞) (mF : Measurable F) : ∫⁻ y, ρ (Θ (t, y)) * F (Θ (t, y)) ∂μ = ρ (τ t • j y₀) * ∫⁻ y, F (τ t • j y) ∂μ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae (h.mono fun y h => ?_)
    obtain ⟨s, p, q⟩ := (h.and (orbit (ρ · = _) t y₀ y h₀)).exists
    exact congrArg (· * _) (p.symm.trans q)
  rw [this F mF, this F' mF']
  gcongr 1
  exact le t

end ArthurParameters.Spectrum
