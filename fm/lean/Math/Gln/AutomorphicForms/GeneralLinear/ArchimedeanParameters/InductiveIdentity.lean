import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def IntegralIdentityForExtraEntry : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (m n : ℕ) (h : m + 1 ≤ n) (ν : Measure (GL (Fin m) 𝕜)) (ν' : Measure (GL (Fin (m + 1)) 𝕜)),
  NuK ν → NuK ν' → ∃ c : ℝ, 0 < c ∧ ∀ (T : Multiset CharacterEntry) (e : ℂ) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin m) 𝕜 → ℂ) (W'' : GL (Fin (m + 1)) 𝕜 → ℂ) σ E
    (U : Set (GL (Fin (m + 1)) 𝕜)) (S : Set (Fin m → 𝕜)) (cf : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → ℂ) (mu : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → GL (Fin m) 𝕜) (Φ : (Fin (m + 1) → 𝕜) → ℂ),
    Fam μ ν h T e W W' σ E → IsWhittakerTypeWithGauges 1 W → Continuous W' → IsWhittakerTypeWithGauges (-1) W'' → IsOpen U → IsCompact S → (∀ x ∉ S, ∀ η ∈ U, cf x η = 0) →
    ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => cf p.1 p.2) (Set.univ ×ˢ U) → ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => mu p.1 p.2) (S ×ˢ U) →
    (∀ (a : GL (Fin m) 𝕜), ∀ η ∈ U, W'' (up m.le_succ a * η) = mp a.val.det (1 / 2) *
      ∫ x, cf x η * W' (a * mu x η) * ek (-((-1 : 𝕜) * ∑ i, ArchimedeanWhittaker.lastRow₃ a i * x i)) ∂Measure.pi fun _ => μ) →
    Continuous Φ → HasCompactSupport Φ → (∀ y ∈ tsupport Φ, y (Fin.last m) ≠ 0 ∧ eta y ∈ U) → ∀ s : ℂ, σ < s.re →
    INi μ ν' (fun x => archZetaIntegrand h W W'' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)) ∧ zetaWithLastRowTest μ ν' h W W'' Φ s = c * ∫ y, Φ y * mp (y (Fin.last m)) (s - ((n : ℂ) - (m + 1 : ℕ)) / 2 - 1) *
      ∫ x in S, cf x (eta y) * ze μ ν (Nat.le_of_succ_le h) (fun g => W (g * (col m x * up h (eta y)))) (fun g => W' (g * mu x (eta y))) s ∂(Measure.pi fun _ => μ) ∂Measure.pi fun _ => μ
def PoleAfterRemovingTestFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν →
  ∀ (T : Multiset CharacterEntry) (e : ℂ) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) σ E (Φ : (Fin r → 𝕜) → ℝ) (s₁ : ℂ) (p : ℕ), Fam μ ν hr T e W W' σ E → IsWhittakerTypeWithGauges 1 W → Continuous W' → ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    Pol (zetaWithLastRowTest μ ν hr.le W W' fun y => Φ y) s₁ p → ∃ x : Fin r → 𝕜, Pol (ze μ ν hr.le (fun g => W (g * col r x)) W') s₁ p

end GeneralLinearForms.ArchimedeanParameters
