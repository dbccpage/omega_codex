import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ProperOrbitMap
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.ConvergenceOfBounded
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalConvergence
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes
set_option linter.unusedSectionVars false

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem bounded_of_orbit_bounded (h : OrbBddSt (F := F) (k := k)) (G : Glob F k) (Q : QS G) (n r j : ℕ)
    (hn : 2 * r < n) (h1 : 1 ≤ r) (hr : r ≤ j) (hj : j < n) : SplitOrbitBound Q n r j := by
  intro R
  have hle : r ≤ n := by omega
  obtain ⟨R', hR'⟩ := h G Q n r j hn h1 hr hj 1 1 (by simp) (by simp) R
  refine ⟨max R' 0, fun U p hb _ => ?_⟩
  have e : SectionOrbitPoint Q n r j 1 1 U p = SplitOrbitPoint Q n r j U p := by
    rw [Mf_eq_ulG_inv_mul_Nm_mul_ulG Q hle, upperLeftBlockEmbed_one_of_le Q hle, inv_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨hU, hX, hd, hk1, hz1, hk2, hz2⟩ := hR' U p (fun i c => by
    have := hb i c
    rw [← e] at this
    exact this)
  have h0 : (0 : ℝ) ≤ max R' 0 := le_max_right _ _
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → Q.x.K), (∀ t, ‖f t‖ ≤ R') → ‖f‖ ≤ max R' 0 :=
    fun f hf => (pi_norm_le_iff_of_nonneg h0).2 fun t => (hf t).trans (le_max_left _ _)
  exact ⟨hp U hU, max_le (hp _ hX) (max_le (hp _ hd) (max_le (max_le (hp _ hk1) (hp _ hz1))
    (max_le (hp _ hk2) (hp _ hz2))))⟩

end ArtinGaloisProofs.SplitOrbitalConvergence

namespace ArtinGalois.EllipticWhittakerLocal

theorem splitIntegrableOfProperOrbit_holds : ArtinGalois.EllipticWhittakerLocal.SplitIntegrableOfProperOrbit := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitIntegrableOfProperOrbit
  intro F k _ _ _ _ _ h G m r' hm Q ω Φ hΦ j hj1 hj2 g₁ g₂
  exact ArtinGaloisProofs.SplitOrbitalConvergence.integ Q hj1 hj2 hΦ g₁ g₂
    (ArtinGaloisProofs.SplitOrbitalConvergence.bounded_of_orbit_bounded h G Q (m + 1) (r' + 1) j hm (by omega) hj1 hj2)

end ArtinGalois.EllipticWhittakerLocal
