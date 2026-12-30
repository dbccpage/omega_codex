import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.OrbitalSwap
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

def hh (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) (a₁ a₂ : Q.x.G r) : ℂ :=
  Q.OrS n r Φ a₁.val a₂.val * W₁ a₁ * W₂ a₂ * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - r - 1) / 2)

theorem splitOrbitalZetaIntegral_eq (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) :
    Q.SplitOrbitalZetaIntegral n r Φ W₁ W₂ s = LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ => hh Q n r Φ W₁ W₂ s a₁ a₂ := rfl

def gg (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ)
    (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (a₁ a₂ : Q.x.G (r' + 1)) : ℂ :=
  lastCoordinateWeightCharacter Q z * hh Q n (r' + 1) (unipotentTwoSidedTranslate Q n r' Φ z) W₁ W₂ s a₁ a₂

def ff (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ)
    (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (a₁ : Q.x.G (r' + 1)) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ => gg Q n r' Φ W₁ W₂ s z a₁ a₂

theorem latAvg_fubini_of_absolutely_convergent (n r' L : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ)
    [SFinite (om Q n (r' + 1))] [SFinite (zm Q r')]
    (H1 : IwasawaIntegrable Q.D ((zm Q r').restrict (box Q r' L)) (ff Q n r' Φ W₁ W₂ s))
    (H3 : ∀ μ₁ : Fin (r' + 1) → ℤ, ∀ᵐ k₁ ∂Q.D.dk (r' + 1), ∀ a₁ : Q.x.G (r' + 1), a₁.val = pt Q.D μ₁ k₁ →
      IwasawaIntegrable Q.D ((zm Q r').restrict (box Q r' L)) (fun z a₂ => gg Q n r' Φ W₁ W₂ s z a₁ a₂))
    (H5 : ∀ μ₁ : Fin (r' + 1) → ℤ, ∀ᵐ k₁ ∂Q.D.dk (r' + 1), ∀ μ₂ : Fin (r' + 1) → ℤ, ∀ᵐ k₂ ∂Q.D.dk (r' + 1),
      ∀ a₁ a₂ : Q.x.G (r' + 1), a₁.val = pt Q.D μ₁ k₁ → a₂.val = pt Q.D μ₂ k₂ → W₁ a₁ * W₂ a₂ ≠ 0 → Integrable (fun q => lastCoordinateWeightCharacter Q q.1 * translatedOrbitalIntegrand Q n r' Φ a₁.val a₂.val q.1 q.2)
      (((zm Q r').restrict (box Q r' L)).prod (om Q n (r' + 1)))) :
    Q.SplitOrbitalZetaIntegral n (r' + 1) (Q.latAvg n r' L Φ) W₁ W₂ s =
      ∫ z in box Q r' L, Q.SplitOrbitalZetaIntegral n (r' + 1) (unipotentTwoSidedTranslate Q n r' Φ z) W₁ W₂ s * lastCoordinateWeightCharacter Q z ∂zm Q r' := by
  have := sFinite_dk Q.D (r' + 1)
  have e1 : ∀ z, Q.SplitOrbitalZetaIntegral n (r' + 1) (unipotentTwoSidedTranslate Q n r' Φ z) W₁ W₂ s * lastCoordinateWeightCharacter Q z = LocalCorrespondence.iwasawaIntegral₂ Q.D (ff Q n r' Φ W₁ W₂ s z) := by
    intro z
    rw [splitOrbitalZetaIntegral_eq, mul_comm, ← iwasawaIntegral_const_mul]
    congr 1; funext a₁
    rw [← iwasawaIntegral_const_mul]
    rfl
  simp only [e1]
  rw [integral_iwasawaIntegral_swap_of_iwasawaIntegrable Q.D _ _ H1, splitOrbitalZetaIntegral_eq]
  refine iwasawaIntegral_congr_ae Q.D _ _ fun μ₁ => (H3 μ₁).mp ((H5 μ₁).mono fun k₁ h5 h3 a₁ ha₁ => ?_)
  rw [show (fun z => ff Q n r' Φ W₁ W₂ s z a₁) = fun z => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ => gg Q n r' Φ W₁ W₂ s z a₁ a₂ from rfl,
    integral_iwasawaIntegral_swap_of_iwasawaIntegrable Q.D _ (fun z a₂ => gg Q n r' Φ W₁ W₂ s z a₁ a₂) (h3 a₁ ha₁)]
  refine iwasawaIntegral_congr_ae Q.D _ _ fun μ₂ => (h5 μ₂).mono fun k₂ h5' a₂ ha₂ => ?_
  have e2 : ∀ z, gg Q n r' Φ W₁ W₂ s z a₁ a₂ = (lastCoordinateWeightCharacter Q z * Q.OrS n (r' + 1) (unipotentTwoSidedTranslate Q n r' Φ z) a₁.val a₂.val) *
      (W₁ a₁ * W₂ a₂ * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - (r' + 1 : ℕ) - 1) / 2)) := by
    intro z; simp only [gg, hh]; ring
  simp only [e2]
  rw [integral_mul_const]
  by_cases hW : W₁ a₁ * W₂ a₂ = 0
  · simp only [hh, mul_assoc, hW, zero_mul, mul_zero]
  rw [integral_splitOrbital_translate_eq_latAvg Q n r' L Φ a₁.val a₂.val (h5' a₁ a₂ ha₁ ha₂ hW), hh]
  ring

end ArtinGaloisProofs.SplitLatticeFubini
