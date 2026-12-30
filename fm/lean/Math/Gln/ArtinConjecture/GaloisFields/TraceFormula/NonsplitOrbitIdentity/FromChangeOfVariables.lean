import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.WeightedStep
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIdentity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.ChangeOfCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_a59
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem core_of_theta (hT : OrbitSectionsMeasurePreserving (F := F) (k := k)) : OrbitIdentityPointwisePos (F := F) (k := k) := by
  intro G m r' hmr Q a εf rr lam hL hlam hNx hNy j l hrj hjm hjl
  refine ⟨1, 0, fun ω Φ hΦ x g => ?_⟩
  obtain ⟨Θ, hmp, hpt⟩ := hT G m r' hmr Q j l hrj hjm hjl x
  rw [← hmp.integral_comp' (fun q : (Fin (l + 1) → Q.y.K) × Q.SectionCoordinates (m + 1) (r' + 1) (j - 1) =>
    Φ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) q.1)
      (Q.uP (m + 1) (r' + 1) (j - 1) q.2 * Q.nRow (m + 1) (r' + 1) j x * Q.ul (m + 1) g.val)) *
    conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) q.2)))]
  have h1 : ((‖algebraMap k Q.x.K ((1 : kˣ) : k)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ (0 : ℤ) = 1 := by
    simp
  rw [h1, one_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  obtain ⟨hA, hW⟩ := hpt q
  show Φ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) (Θ q).1)
      (Q.uP (m + 1) (r' + 1) (j - 1) (Θ q).2 * Q.nRow (m + 1) (r' + 1) j x * Q.ul (m + 1) g.val)) *
      conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) (Θ q).2)) = _
  rw [← ArtinGaloisProofs.TestFunctionAverage.act_mul, hA, ArtinGaloisProofs.TestFunctionAverage.act_mul, hW]
  ring

end ArtinGaloisProofs.a5y_a59
