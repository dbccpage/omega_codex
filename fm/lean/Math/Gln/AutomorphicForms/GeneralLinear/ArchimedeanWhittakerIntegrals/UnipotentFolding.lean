import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n m : ℕ}
def f1 (Ψ : Mx n 𝕜 → ℂ) (x : GL (Fin n) 𝕜) : ℂ := ∫ c : Mx n 𝕜, Ψ (of.symm (of c * x.val)) * ek (of c).trace ∂muM μ n n
def f2 (Ψ : Mx (m + 1) 𝕜 → ℂ) (x : GL (Fin (m + 1)) 𝕜) : ℂ :=
  ∫ c : Fin (m + 1) → 𝕜, Ψ (Fin.cons (c ᵥ* x.val) fun i : Fin m => x.val i.castSucc) * ek (c 0) ∂Measure.pi fun _ => μ
def f3 (Ψ : Mx n 𝕜 → ℂ) (x : GL (Fin n) 𝕜) : ℂ :=
  ∫ c : Tri n → 𝕜, Ψ (of.symm ((tri c + of fun a b : Fin n => if b.val + 1 = a.val then 1 else 0) * x.val)) * ek (∑ i, c (dgT i)) ∂Measure.pi fun _ => μ
end

def St_th : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ n : ℕ, ∃ Θ : GL (Fin n) 𝕜 → ℝ, Measurable Θ ∧ (∀ x, 0 ≤ Θ x) ∧
  ∀ x : GL (Fin n) 𝕜, Integrable (fun u => Θ (nN u * x)) (Measure.pi fun _ => μ) ∧ ∫ u, Θ (nN u * x) ∂(Measure.pi fun _ => μ) = 1
def St_fold : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (A f f' : GL (Fin n) 𝕜 → ℂ),
  (∀ y x, Uni y → A (y * x) = ek (sup 0 y) * A x) → IGc μ (fun x => A x * f x) → IGc μ (fun x => A x * f' x) →
  (∀ x, ∫ u, ek (sup 0 (nN u : GL (Fin n) 𝕜)) * f (nN u * x) ∂(Measure.pi fun _ => μ) = ∫ u, ek (sup 0 (nN u : GL (Fin n) 𝕜)) * f' (nN u * x) ∂Measure.pi fun _ => μ) →
  GeneralLinearIntegral μ (fun x => A x * f x) = GeneralLinearIntegral μ fun x => A x * f' x
def St_r1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (Ψ : Mx n 𝕜 → ℂ) (W : GL (Fin n) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ),
  GeneralLinearIntegral μ (fun y => MatrixFourierTransform₂ μ Ψ y.val * W y⁻¹ * k (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) = GeneralLinearIntegral μ (fun x => W x * k (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * f1 μ Ψ x) ∧
  (IGc μ (fun y => MatrixFourierTransform₂ μ Ψ y.val * W y⁻¹ * k (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) ↔ IGc μ fun x => W x * k (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * f1 μ Ψ x)
def UnipotentFoldingHaar : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (m : ℕ) (Ψ : 𝓢(Mx (m + 1) 𝕜, ℂ)) (x : GL (Fin (m + 1)) 𝕜),
  ∫ u, ek (sup 0 (nN u : GL (Fin (m + 1)) 𝕜)) * f2 μ Ψ (nN u * x) ∂(Measure.pi fun _ => μ) = f3 μ Ψ x
def UnipotentFoldingSelfDual : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x : GL (Fin n) 𝕜),
  ∫ u, ek (sup 0 (nN u : GL (Fin n) 𝕜)) * f1 μ Ψ (nN u * x) ∂(Measure.pi fun _ => μ) = f3 μ Ψ x
def WhittakerTypeRightTranslate : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜),
  (IsWhittakerTypeWithGauges c W → IsWhittakerTypeWithGauges c (fun x => W (x * g)) ∧ LG (MonoidHom.id _) W) ∧ ∀ kL kR, FEk μ (MonoidHom.id _) kL kR W → FEk μ (MonoidHom.id _) kL kR fun x => W (x * g)
def IwasawaHeightBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), ∃ K : ℕ, ∀ (X y o : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (C : ℝ), 1 ≤ C → Uni y → IsUnitaryGL o → X = y * dg t * o → HasEntriesBoundedBy C X → hgt t ≤ K * C ^ K
def IwasawaExtremeEntriesComparable : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (X y o : GL (Fin (m + 1)) 𝕜) (t : Fin (m + 1) → 𝕜ˣ), Uni y → IsUnitaryGL o → X = y * dg t * o →
  ‖X.val (Fin.last m)‖ ≤ ‖(t (Fin.last m)).val‖ ∧ ‖(t (Fin.last m)).val‖ ≤ (m + 1) * ‖X.val (Fin.last m)‖ ∧
  ‖fun a => X⁻¹.val a 0‖ ≤ ‖(t 0).val‖⁻¹ ∧ ‖(t 0).val‖⁻¹ ≤ (m + 1) * ‖fun a => X⁻¹.val a 0‖
def St_d0 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (c : 𝕜) (W : GL (Fin (m + 1)) 𝕜 → ℂ), IsWhittakerTypeWithGauges c W → ∀ N : ℕ, ∃ (M : ℕ) (C : ℝ), ∀ (g x : GL (Fin (m + 1)) 𝕜) (R : ℝ), 1 ≤ R → HasEntriesBoundedBy R g →
  ‖W (x * g)‖ * (1 + ‖x.val (Fin.last m)‖) ^ N ≤
    C * (R * (1 + ‖fun i : Fin m => x.val i.castSucc‖) * (md (dt x).val + (md (dt x).val)⁻¹) * (1 + ‖fun a => x⁻¹.val a 0‖)) ^ M
def St_i2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (m : ℕ) (c : 𝕜) (W : GL (Fin (m + 1)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (ρ : ℝ) (Ψ : 𝓢(Mx (m + 1) 𝕜, ℂ)),
  IsWhittakerTypeWithGauges c W → IsRapidDecayAtZeroAndInfinity k → IGc μ fun x => W x * k (dt x) * (md (dt x).val ^ ρ : ℝ) * f2 μ Ψ x
def St_p1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (m : ℕ) (W : GL (Fin (m + 1)) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  FEk μ (MonoidHom.id _) kL kR W → ∀ (a : 𝕜ˣ) (Ψ : 𝓢(Mx (m + 1) 𝕜, ℂ)),
  GeneralLinearIntegral μ (fun x => Ψ x.val * W x * kL (a * dt x) * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ)) = GeneralLinearIntegral μ fun x => W x * kR (a * dt x) * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ) * f2 μ Ψ x

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
