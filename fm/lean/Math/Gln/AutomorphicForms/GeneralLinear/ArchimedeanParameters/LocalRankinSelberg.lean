import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Poles
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] {m n r : ℕ}
def eta (y : Fin (m + 1) → 𝕜) : GL (Fin (m + 1)) 𝕜 := gm fun a b => if a = Fin.last m then y b else if a = b then 1 else 0
def dualZetaInnerIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (Y : Fin r → Fin (n - r - 1) → 𝕜) (x : GL (Fin r) 𝕜) : ℂ :=
  W (sg n ^ r * hY x Y) * W' x * mp x.val.det (s - ((n : ℂ) - r) / 2)
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜) (ν : Measure (GL (Fin r) 𝕜))
def zetaWithLastRowTest (h : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (Φ : (Fin r → 𝕜) → ℂ) (s : ℂ) : ℂ := UnipotentQuotientIntegral₄ μ ν fun x => archZetaIntegrand h W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)
structure Fam (hr : r < n) (T : Multiset CharacterEntry) (e : ℂ) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (σ : ℝ) (E : GL (Fin n) 𝕜 → GL (Fin r) 𝕜 → ℂ → ℂ) : Prop where
  cont : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 × ℂ => E p.1 p.2.1 p.2.2
  bs : ∀ y z, IsEntireBoundedInStrips (E y z)
  grow : ∀ a b R : ℝ, ∃ (C : ℝ) (M : ℕ), ∀ y z (s : ℂ) (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → a ≤ s.re → s.re ≤ b → ‖E y z s‖ ≤ C * B ^ M
  majorantRight : ∀ (R : ℝ) (s : ℂ), σ < s.re → ∃ (G : GL (Fin r) 𝕜 × (Fin r → 𝕜) → ℝ) (M : ℕ), Integrable G (ν.prod (Measure.pi fun _ => μ)) ∧
    ∀ y z (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → ∀ p, IsUnitaryGL p.1 → ‖inI (archZetaIntegrand hr.le (fun g => W (g * y)) (fun g => W' (g * z)) s) p.1 p.2‖ ≤ B ^ M * G p
  eqR : ∀ y z (s : ℂ), σ < s.re → ze μ ν hr.le (fun g => W (g * y)) (fun g => W' (g * z)) s * GaussianGammaProductLeft 𝕜 T s = E y z s
  majorantLeft : ∀ (R : ℝ) (s : ℂ), s.re < -σ → ∃ (G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) → ℝ) (M : ℕ),
    Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) ∧
    ∀ y z (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → ∀ p, IsUnitaryGL p.1.1 → ‖inI (dualZetaInnerIntegrand (fun g => W (g * y)) (fun g => W' (g * z)) s p.2) p.1.1 p.1.2‖ ≤ B ^ M * G p
  eqL : ∀ y z (s : ℂ), s.re < -σ → zd μ ν (fun g => W (g * y)) (fun g => W' (g * z)) s * e * GaussianGammaProductRight 𝕜 T s = E y z s
end

def St_fam : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν →
  ∀ (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ), β.length = n → X.length = r → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) β W → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X,
    ∃ σ E, Fam μ ν hr (entrySums β X) (ArchimedeanRankinSelberg.characterSignPow 𝕜 n X) W (Wf μ (-1) X f) σ E
def St_row : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (m : ℕ) (ν : Measure (GL (Fin m) 𝕜)) (ν' : Measure (GL (Fin (m + 1)) 𝕜)),
  NuK ν → NuK ν' → ∃ c : ℝ, 0 < c ∧ ∀ F : GL (Fin (m + 1)) 𝕜 → ℂ, Measurable F → (∀ u g, Uni u → F (u * g) = F g) →
    (INi μ ν' F ↔ Integrable (fun p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) =>
      inI (fun a => F (up m.le_succ a * eta p.1) * mp a.val.det (-1)) p.2.1 p.2.2 / md (p.1 (Fin.last m))) ((Measure.pi fun _ => μ).prod (ν.prod (Measure.pi fun _ => μ)))) ∧
    (INi μ ν' F → UnipotentQuotientIntegral₄ μ ν' F = c * ∫ y, UnipotentQuotientIntegral₄ μ ν (fun a => F (up m.le_succ a * eta y) * mp a.val.det (-1)) / md (y (Fin.last m)) ∂Measure.pi fun _ => μ)
def St_van : Prop := ∀ (X : Type) [MeasurableSpace X] (l : Measure X) (w : X → ℂ) (K : X → ℂ → ℂ) (g : X → ℝ) (s₁ : ℂ) (j : ℕ), (∀ x, Differentiable ℂ (K x)) →
  Measurable (fun p : X × ℂ => K p.1 p.2) → Measurable w → (∀ x s, ‖s - s₁‖ ≤ 1 → ‖K x s‖ ≤ g x) → Integrable (fun x => ‖w x‖ * g x) l →
  (∀ x, (j : ℕ∞) < analyticOrderAt (K x) s₁) → (j : ℕ∞) < analyticOrderAt (fun s => ∫ x, w x * K x s ∂l) s₁
def RankinSelbergPoleInductionStep : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (m n : ℕ) (h : m + 1 ≤ n) (ν : Measure (GL (Fin m) 𝕜)) (ν' : Measure (GL (Fin (m + 1)) 𝕜)),
  NuK ν → NuK ν' → ∀ (β X : List CharacterEntry) (x₁ : CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) (s₁ : ℂ) (p : ℕ), β.length = n → X.length = m → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) β W → ∀ f' ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m) X,
    Pol (ze μ ν (Nat.le_of_succ_le h) W (Wf μ (-1) X f')) s₁ p → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m + 1) (x₁ :: X), ∃ Φ : (Fin (m + 1) → 𝕜) → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ Φ 0 = 0 ∧
      Pol (zetaWithLastRowTest μ ν' h W (Wf μ (-1) (x₁ :: X) f) fun y => Φ y) s₁ p

end GeneralLinearForms.ArchimedeanParameters
