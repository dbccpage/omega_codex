import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.RightReduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnGluing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MixedParameterIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS ArtinGaloisProofs.SplitOrbitStepPositive

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem phiEtaP_test {G : Glob F k} (Q : QS G) {n r j : ℕ} (hrj : r ≤ j) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ}
    (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η) : Q.Test ω (PhiEtaP Q n r j Φ η) := by
  set S : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ := fun ζ =>
    ∫ y, η y * (Q.D.ψ (-(∑ i, y.1 i * ζ.1 i) + ∑ i, y.2 i * ζ.2 i) : ℂ) ∂muP Q.D r
  have hcs : HasCompactSupport S := (pairHat_lc_cs Q.D h1 h2).2
  have hT := ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_split Q hrj hΦ hcs.isCompact (isClosed_tsupport S).measurableSet S (mu2 Q r)
  have hf : PhiEtaP Q n r j Φ η = fun s => ∫ z in tsupport S, S z * Φ ((Q.nUp n r j z.1)⁻¹ * s * Q.nUp n r j z.2)
      ∂mu2 Q r := by
    funext s
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]]
    rfl
  rw [hf]; exact hT

theorem conj1 (hO : SplitOrbitalIntegrable (F := F) (k := k)) (hOJ : SplitOrbitalJointIntegrable (F := F) (k := k)) (G : Glob F k) (Q : QS G)
    (n r j : ℕ) (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r) (hN : IsCompactMeasureNormalized Q.D)
    (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : Q.Test ω Φ)
    (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (hη1 : IsLocallyConstant η) (hη2 : HasCompactSupport η)
    (g₁ g₂ : Q.x.G r) :
    Integrable (fun U : QL.Tri (j + r - n + 1) → Q.x.K => (∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val U q *
        SR Q n r j η g₁.val g₂.val U (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j) * conj (Q.splitUnipotentCharacter U))
      (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  have hT := phiEtaP_test Q (j := j) h3.le hΦ hη1 hη2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hi := (hO G m r' h1 Q ω _ hT j h3.le h4 g₁ g₂).2
  refine hi.congr (Filter.Eventually.of_forall fun U => ?_)
  simp only
  rw [redR_holds hO hOJ G Q (m + 1) (r' + 1) j h1 h2 h3 h4 h5 hN ω Φ hΦ η hη1 hη2 g₁ g₂ U]

end ArtinGaloisProofs.MixedParameterIntegrability
