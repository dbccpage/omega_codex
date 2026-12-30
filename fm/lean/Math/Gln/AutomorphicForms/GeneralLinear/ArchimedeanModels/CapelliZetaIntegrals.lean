import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.Defs

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def PartialDerivativeRulesOnGroup : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f : GL (Fin n) 𝕜 → ℂ), SmoothAt (MonoidHom.id _) f →
  (∀ k b, SmoothAt (MonoidHom.id _) (pd k b f)) ∧ (∀ k b k' b', pd k b (pd k' b' f) = pd k' b' (pd k b f)) ∧
  (∀ f', SmoothAt (MonoidHom.id _) f' → SmoothAt (MonoidHom.id _) (fun g => f g * f' g) ∧ SmoothAt (MonoidHom.id _) (fun g => f g + f' g) ∧
    ∀ k b g, pd k b (fun g => f g * f' g) g = pd k b f g * f' g + f g * pd k b f' g ∧ pd k b (fun g => f g + f' g) g = pd k b f g + pd k b f' g) ∧
  (∀ k b : Fin n, SmoothAt (MonoidHom.id _) (fun g : GL (Fin n) 𝕜 => cc (g.val k b)) ∧ ∀ k' b' g, pd k' b' (fun g : GL (Fin n) 𝕜 => cc (g.val k b)) g = if k' = k ∧ b' = b then 1 else 0) ∧
  (∀ a b g, elementaryLieDerivative (MonoidHom.id _) a b f g = ∑ k, cc (g.val k a) * pd k b f g) ∧ ∀ c : ℂ, SmoothAt (MonoidHom.id _) (fun _ : GL (Fin n) 𝕜 => c)
def DetCharacterShiftsDiagonalOperators : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (x : CharacterEntry), SmoothAt (MonoidHom.id _) (fun g : GL (Fin n) 𝕜 => ch x (dt g)) ∧
  ∀ f : GL (Fin n) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) f → ∀ a b g, elementaryLieDerivative (MonoidHom.id _) a b (fun y => ch x (dt y) * f y) g = ch x (dt g) * (elementaryLieDerivative (MonoidHom.id _) a b f g + if a = b then rA 𝕜 x * f g else 0)
def TwistedCapelliIdentityOnGroup : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f : GL (Fin n) 𝕜 → ℂ) (x : CharacterEntry) (g : GL (Fin n) 𝕜), SmoothAt (MonoidHom.id _) f →
  capelli (MonoidHom.id _) (rA 𝕜 x + ((n : ℂ) - 1) / 2) f g * ch x (dt g) = cc g.val.det * partialDerivDet (fun y => ch x (dt y) * f y) g
def CapelliOperatorRowDeterminant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f : GL (Fin n) 𝕜 → ℂ) (u : ℂ) (g : GL (Fin n) 𝕜), SmoothAt (MonoidHom.id _) f →
  capelli (MonoidHom.id _) u f g = ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) *
    (List.finRange n).foldr (fun a h y => elementaryLieDerivative (MonoidHom.id _) a (σ a) h y + if σ a = a then (u - ((n : ℂ) - 1) / 2 + a.val) * h y else 0) f g
def DetDerivIntegrationByParts : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (β : Mx n 𝕜 → ℂ) (f : GL (Fin n) 𝕜 → ℂ), μ.IsAddHaarMeasure →
  Cpt β → ContDiff ℝ (⊤ : ℕ∞) β → SmoothAt (MonoidHom.id _) f →
  ∫ x, ex0 (fun g => partialDerivDet (fun y => β y.val) g * f g) x ∂muM μ n n = (-1) ^ n * ∫ x, ex0 (fun g => β g.val * partialDerivDet f g) x ∂muM μ n n
def DeterminantOperatorFourierTransform : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (Ψ : 𝓢(Mx n 𝕜, ℂ)), μ.IsAddHaarMeasure →
  (∃ Ψ' : 𝓢(Mx n 𝕜, ℂ), (∀ g : GL (Fin n) 𝕜, Ψ' g.val = partialDerivDet (fun y => Ψ y.val) g) ∧ tsupport Ψ' ⊆ tsupport Ψ ∧ ∀ y, MatrixFourierTransform₂ μ Ψ' y = (-(2 * Real.pi * I)) ^ n * cc (of y).det * MatrixFourierTransform₂ μ Ψ y) ∧
  ∃ Ψ' : 𝓢(Mx n 𝕜, ℂ), (∀ g : GL (Fin n) 𝕜, Ψ' g.val = conjDerivDet (fun y => Ψ y.val) g) ∧ tsupport Ψ' ⊆ tsupport Ψ ∧ ∀ y, MatrixFourierTransform₂ μ Ψ' y = (-(2 * Real.pi * I)) ^ n * conj (cc (of y).det) * MatrixFourierTransform₂ μ Ψ y
def MellinZetaFunctionalEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ), μ.IsAddHaarMeasure → LG j w →
  ∃ σ₀ : ℝ, ∀ kL kR, IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → FEk μ j kL kR w → ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x : CharacterEntry) (g : H),
    ((Cpt Ψ ∧ x.2.re < -σ₀) ∨ (Cpt (MatrixFourierTransform₂ μ Ψ) ∧ σ₀ < x.2.re)) → UnitsMellinTransform μ kL x * GodementJacquetIntegralLeft μ j w Ψ x g = UnitsMellinTransform μ kR x * GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) x g
def CapelliZetaIntegralRecursion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (l : Multiset ℂ) (β β' : Mx n 𝕜 → ℂ) (x : CharacterEntry) (g : H),
  μ.IsAddHaarMeasure → Cpt β → ContDiff ℝ (⊤ : ℕ∞) β → Cpt β' →
  (InfAt j w l → (∀ y : GL (Fin n) 𝕜, β' y.val = partialDerivDet (fun y => β y.val) y) → GodementJacquetIntegralLeft μ j w β' (x + e1 𝕜) g = (-1) ^ n * (l.map (rA 𝕜 x + ·)).prod * GodementJacquetIntegralLeft μ j w β x g) ∧
  (HasConjugateInfinitesimalCharacter j w l → (∀ y : GL (Fin n) 𝕜, β' y.val = conjDerivDet (fun y => β y.val) y) → GodementJacquetIntegralLeft μ j w β' (x + e1b 𝕜) g = (-1) ^ n * (l.map (rB 𝕜 x + ·)).prod * GodementJacquetIntegralLeft μ j w β x g)
def TwistedBumpIsFourierTransform : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (β : Mx n 𝕜 → ℂ) (i : ℤ) (N : ℕ), IsSelfDualMeasure μ → Cpt β → ContDiff ℝ (⊤ : ℕ∞) β →
  ∃ C : ℝ, ∀ t : ℝ, ∃ Ψ : 𝓢(Mx n 𝕜, ℂ), (∀ y, MatrixFourierTransform₂ μ Ψ y = β y * ex0 (fun g => ch (i, I * t) (dt g)) y) ∧ ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C * (1 + |t|) ^ N

end GeneralLinearForms.ArchimedeanModels
