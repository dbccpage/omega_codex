import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.StabiliserSection
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def InertOrbitalIterationDoubling : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : kˣ) (j : ℤ) (L₀ : ℕ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (lev : ℕ), Q.Test ω Φ →
    (∀ (s g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖g i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤
        (Q.x.q : ℝ) ^ (-(lev : ℤ))) → Φ (Q.act s g) = Φ s) →
    ∀ lv : ℕ → ℕ, lev + L₀ ≤ lv 0 → (∀ i, 2 * lv i + lev + L₀ ≤ lv (i + 1)) → ∀ g : Q.x.G (r' + 1),
      Q.OrbitalIntegral₂ (m + 1) (r' + 1) Φ g.val = ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j *
        Q.absDetPow g (((m + 1 : ℂ) - (r' + 1) - 1) / 2) * ∫ b : Tri (r' + 1) → Q.y.K,
          Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) lv Φ) (Q.unipotentQuotientRepresentative b * g.val) (Q.eLast (r' + 1)) * conj (Q.inertBaseUnipotentCharacter b)
          ∂Measure.pi fun _ => Q.Dy.dx

def InertDoublingIterationOfSteps : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertFactoredStepZero (F := F) (k := k) → InertFactoredStepPos (F := F) (k := k) → InertLastOrbitUnfolding (F := F) (k := k) → InertOrbitalIterationDoubling (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
