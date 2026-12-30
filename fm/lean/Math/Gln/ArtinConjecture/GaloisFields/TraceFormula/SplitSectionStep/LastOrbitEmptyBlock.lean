import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.StabiliserSection
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.LastOrbit
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CorrectedSectionLastOrbit
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem factoredUnipotentSection_last (m r : ℕ) (X : Fin (m - r) × Fin r → Q.x.K) (yd : QL.TYd (m + 1) r m → Q.x.K)
    (yk : QL.TYk (m + 1) r m → Q.x.K) (z : Fin r × Fin (m + 1 - m - 1) → Q.x.K) :
    Q.factoredUnipotentSection (m + 1) r m X yd yk z = Q.splitBlockSectionMatrix (m + 1) r m X yd yk z := by
  have : IsEmpty (Fin r × Fin (m + 1 - m - 1)) := ⟨fun p => by have := p.2.isLt; omega⟩
  have h : Q.nZS (m + 1) r m z = 1 := by
    ext i c
    simp only [QS.nZS, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> first | rfl | omega
  rw [QS.factoredUnipotentSection, h, Matrix.mul_one]
  congr 1
  exact Subsingleton.elim _ _

theorem factoredOrbitalIntegral_last (m r : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.FactoredOrbitalIntegral (m + 1) r m Φ a₁ a₂ = Q.OjS (m + 1) r m Φ a₁ a₂ := by
  simp only [QS.FactoredOrbitalIntegral, QS.FactoredOrbitalIntegrand, QS.FactoredOrbitalMeasure, QS.OjS, factoredUnipotentSection_last]

end ArtinGaloisProofs.CorrectedSectionLastOrbit

namespace ArtinGalois.EllipticWhittakerLocal

theorem splitFactoredLastOrbitAllFields_holds : ArtinGalois.EllipticWhittakerLocal.SplitFactoredLastOrbitAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitFactoredLastOrbitAllFields SplitFactoredLastOrbit
  intro F k _ _ _ _ _ G m r' hm Q a εf rr hL hD hDy
  have h := splitLastOrbitUnfoldingAllFields_holds
  unfold ArtinGalois.EllipticWhittakerLocal.SplitLastOrbitUnfoldingAllFields SplitLastOrbitUnfolding at h
  obtain ⟨c, hc⟩ := h F k G m r' hm Q a εf rr hL hD hDy
  refine ⟨c, fun ω Φ hΦ g₁ g₂ => ?_⟩
  rw [ArtinGaloisProofs.CorrectedSectionLastOrbit.factoredOrbitalIntegral_last Q m (r' + 1) Φ g₁.val g₂.val]
  exact hc ω Φ hΦ g₁ g₂

end ArtinGalois.EllipticWhittakerLocal
