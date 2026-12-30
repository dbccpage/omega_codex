import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] {n m l : ℕ}
def tv (p q : ℕ) (r : 𝕜) : GL (Fin n) 𝕜 := gm fun i k => if i = k then 1 else if i.val = p ∧ k.val = q then r else 0
def ShiftedStandardRows : Fin m → Fin (m + 1) → 𝕜 := fun i => Pi.single i.succ 1
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def RowFourierIntegral (Φ : (Fin (m + 1) → 𝕜) → ℂ) (x : GL (Fin (m + 1)) 𝕜) : ℂ := ∫ c : Fin (m + 1) → 𝕜, Φ (c ᵥ* x.val) * ek (c 0) ∂Measure.pi fun _ => μ
def iLa (W : GL (Fin (m + 1)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (Φ : (Fin (m + 1) → 𝕜) → ℂ) (x' : Fin m → Fin (m + 1) → 𝕜) (z : Fin (m + 1) → 𝕜) : ℂ :=
  Φ z * ex0 (fun x => W x * k (a * dt x) * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ)) (Fin.cons z x' : Mx (m + 1) 𝕜)
def inductiveIdentityIntegrand (W : GL (Fin (m + 1)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (Φ : (Fin (m + 1) → 𝕜) → ℂ) (x' : Fin m → Fin (m + 1) → 𝕜) (z : Fin (m + 1) → 𝕜) : ℂ :=
  ex0 (fun x => W x * k (a * dt x) * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ) * RowFourierIntegral μ Φ x) (Fin.snoc (α := fun _ => Fin (m + 1) → 𝕜) x' z : Mx (m + 1) 𝕜)
def ph (Φ : (Fin (l + 2) → 𝕜) → ℂ) (t : 𝕜) : ℂ := ∫ c : Fin (l + 1) → 𝕜, Φ (Fin.cons t c) * ek (c 0) ∂Measure.pi fun _ => μ
end

def SchwartzIntegralsWeakIdentity : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (m : ℕ) (W : GL (Fin (m + 1)) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  FEk μ (MonoidHom.id _) kL kR W → ∀ (a : 𝕜ˣ) (Φ : 𝓢(Fin (m + 1) → 𝕜, ℂ)) (γ : 𝓢(Fin m → Fin (m + 1) → 𝕜, ℂ)),
  ∫ x', γ x' * ∫ z, iLa W kL a Φ x' z ∂(Measure.pi fun _ => μ) ∂muM μ m (m + 1) = ∫ x', γ x' * ∫ z, inductiveIdentityIntegrand μ W kR a Φ x' z ∂(Measure.pi fun _ => μ) ∂muM μ m (m + 1)
def LeftIntegrandIntegrable : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (m : ℕ) (c : 𝕜) (W : GL (Fin (m + 1)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges c W → IsRapidDecayAtZeroAndInfinity k →
  ∀ (a : 𝕜ˣ) (Φ : 𝓢(Fin (m + 1) → 𝕜, ℂ)), (∀ x', Integrable (iLa W k a Φ x') (Measure.pi fun _ => μ)) ∧ Continuous fun x' => ∫ z, iLa W k a Φ x' z ∂Measure.pi fun _ => μ
def RightIntegrandIntegrable : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (m : ℕ) (c : 𝕜) (W : GL (Fin (m + 1)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges c W → IsRapidDecayAtZeroAndInfinity k →
  ∀ (a : 𝕜ˣ) (Φ : 𝓢(Fin (m + 1) → 𝕜, ℂ)), (∀ x', Integrable (inductiveIdentityIntegrand μ W k a Φ x') (Measure.pi fun _ => μ)) ∧ Continuous fun x' => ∫ z, inductiveIdentityIntegrand μ W k a Φ x' z ∂Measure.pi fun _ => μ
def St_q1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (m : ℕ) (W : GL (Fin (m + 1)) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  FEk μ (MonoidHom.id _) kL kR W → ∀ (a : 𝕜ˣ) (Φ : 𝓢(Fin (m + 1) → 𝕜, ℂ)) x', ∫ z, iLa W kL a Φ x' z ∂(Measure.pi fun _ => μ) = ∫ z, inductiveIdentityIntegrand μ W kR a Φ x' z ∂Measure.pi fun _ => μ
def LeftIntegralEvaluation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (l : ℕ) (W : GL (Fin (l + 2)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity k →
  ∀ (a : 𝕜ˣ) (Φ : 𝓢(Fin (l + 2) → 𝕜, ℂ)), ∫ z, iLa W k a Φ ShiftedStandardRows z ∂(Measure.pi fun _ => μ) = ∫ t, ph μ Φ t * L3 W k a 1 0 (t, 0) ∂μ
def RightIntegralFourierEvaluation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (l : ℕ) (W : GL (Fin (l + 2)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity k →
  ∀ (a : 𝕜ˣ) (Φ : 𝓢(Fin (l + 2) → 𝕜, ℂ)), ∫ z, inductiveIdentityIntegrand μ W k a Φ ShiftedStandardRows z ∂(Measure.pi fun _ => μ) = ∫ r, F1 μ (ph μ Φ) (-r) * ∫ p, R3 W k a (tv 0 1 r) 0 p ∂μ.prod (Measure.pi fun _ => μ) ∂μ
def St_q2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (l : ℕ) (W : GL (Fin (l + 2)) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  FEk μ (MonoidHom.id _) kL kR W → ∀ (a : 𝕜ˣ) (α : 𝓢(𝕜, ℂ)), ∫ t, α t * L3 W kL a 1 0 (t, 0) ∂μ = ∫ r, F1 μ α (-r) * ∫ p, R3 W kR a (tv 0 1 r) 0 p ∂μ.prod (Measure.pi fun _ => μ) ∂μ
def St_c3 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges c W → IsRapidDecayAtZeroAndInfinity k →
  ∀ j, j + 2 ≤ n → ∀ a : 𝕜ˣ, (∀ g, Integrable (L3 W k a g j) (μ.prod (Measure.pi fun _ => μ)) ∧ Integrable (R3 W k a g j) (μ.prod (Measure.pi fun _ => μ))) ∧
    Continuous (fun g => ∫ p, L3 W k a g j p ∂μ.prod (Measure.pi fun _ => μ)) ∧ Continuous (fun g => ∫ p, R3 W k a g j p ∂μ.prod (Measure.pi fun _ => μ)) ∧
    ∃ (C : ℝ) (M : ℕ), ∀ (g : GL (Fin n) 𝕜) (R : ℝ), 1 ≤ R → HasEntriesBoundedBy R g → ‖∫ p, L3 W k a g j p ∂μ.prod (Measure.pi fun _ => μ)‖ ≤ C * R ^ M ∧ ‖∫ p, R3 W k a g j p ∂μ.prod (Measure.pi fun _ => μ)‖ ≤ C * R ^ M
def GaussianApproximateIdentity : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → (∀ (ε : ℝ) (s : 𝕜), 0 < ε →
    ∫ r, gau 0 ((ε : 𝕜) * r) * ek (r * s) ∂μ = ((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∧
  ∀ (G : 𝕜 → ℂ) (B : ℝ) (M : ℕ), Continuous G → (∀ s, ‖G s‖ ≤ B * (1 + ‖s‖) ^ M) → Tendsto (fun ε : ℝ => ∫ s, G s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∂μ) (𝓝[>] 0) (𝓝 (G 0)) ∧
    (M = 0 → ∀ ε : ℝ, 0 < ε → ‖∫ s, G s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∂μ‖ ≤ B)
def St_q3 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (W : GL (Fin n) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ), 2 ≤ n → IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  FEk μ (MonoidHom.id _) kL kR W → ∀ (a : 𝕜ˣ) (g : GL (Fin n) 𝕜), ∫ p, L3 W kL a g 0 p ∂μ.prod (Measure.pi fun _ => μ) = ∫ p, R3 W kR a g 0 p ∂μ.prod (Measure.pi fun _ => μ)
def St_s1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n j : ℕ) (h : j + 3 ≤ n) (t r : 𝕜) (z : Fin j → 𝕜) (y : Fin (n - 2 - j) → 𝕜), t ≠ 0 →
  (cj j t z * tv (j + 1) 0 r : GL (Fin n) 𝕜) = cj (j + 1) t (Fin.snoc (α := fun _ => 𝕜) z r) ∧
  (∃ v : GL (Fin n) 𝕜, Uni v ∧ sup 0 v = -(r / t * y ⟨0, by omega⟩) ∧ sg n * uj j t y * tv (j + 1) 0 r = v * (sg n * uj j t y)) ∧
  (y ⟨0, by omega⟩ = 0 → (uj j t y : GL (Fin n) 𝕜) = uj (j + 1) t fun i => y ⟨i.val + 1, by have := i.isLt; omega⟩)
def St_s2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (W : GL (Fin n) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → ∀ j, j + 3 ≤ n →
  (∀ (a : 𝕜ˣ) (g : GL (Fin n) 𝕜), ∫ p, L3 W kL a g j p ∂μ.prod (Measure.pi fun _ => μ) = ∫ p, R3 W kR a g j p ∂μ.prod (Measure.pi fun _ => μ)) →
  ∀ (a : 𝕜ˣ) (g : GL (Fin n) 𝕜), ∫ p, L3 W kL a g (j + 1) p ∂μ.prod (Measure.pi fun _ => μ) = ∫ p, R3 W kR a g (j + 1) p ∂μ.prod (Measure.pi fun _ => μ)

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
