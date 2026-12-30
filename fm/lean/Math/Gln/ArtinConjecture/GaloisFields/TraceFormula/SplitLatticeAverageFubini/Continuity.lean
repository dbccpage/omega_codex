import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.FubiniOfAbsolute
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.BlockForm
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitMean.FiniteQuadrature
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS

theorem inv_cont {T : Type} [TopologicalSpace T] {x : LocalCorrespondence.LF} {n : ℕ} {A : T → Matrix (Fin n) (Fin n) x.K}
    (hA : Continuous A) (hd : ∀ t, (A t).det ≠ 0) : Continuous fun t => (A t)⁻¹ := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  refine (continuousAt_matrix_inv (A t) ?_).comp hA.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (hd t)

theorem phi_cont {x : LocalCorrespondence.LF} {n : ℕ} (Φ : Matrix (Fin n) (Fin n) x.K → ℂ)
    (hV : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det →
      Φ (g₁⁻¹ * s * g₂) = Φ s)
    (s : Matrix (Fin n) (Fin n) x.K) (hs : s.det ≠ 0) : ContinuousAt Φ s := by
  obtain ⟨V, hV1, hV⟩ := hV
  have hc : Continuous fun t : Matrix (Fin n) (Fin n) x.K => s⁻¹ * t := continuous_const.mul continuous_id
  have h1 : s⁻¹ * s = 1 := Matrix.nonsing_inv_mul s (isUnit_iff_ne_zero.2 hs)
  have hT : Tendsto (fun t => s⁻¹ * t) (𝓝 s) (𝓝 1) := by
    have := hc.tendsto s; rwa [h1] at this
  have hdet : ∀ᶠ t in 𝓝 s, (s⁻¹ * t).det ≠ 0 := by
    have hd : Continuous fun t : Matrix (Fin n) (Fin n) x.K => (s⁻¹ * t).det := hc.matrix_det
    have : (s⁻¹ * s).det ≠ 0 := by rw [h1, det_one]; exact one_ne_zero
    exact hd.continuousAt.eventually_ne this
  have hmem : ∀ᶠ t in 𝓝 s, s⁻¹ * t ∈ V := hT hV1
  have h1V : (1 : Matrix (Fin n) (Fin n) x.K) ∈ V := mem_of_mem_nhds hV1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hdet, hmem] with t ht hm
  have e := hV s 1 (s⁻¹ * t) h1V hm (by rw [det_one]; exact isUnit_one) (isUnit_iff_ne_zero.2 ht)
  rw [inv_one, one_mul, ← mul_assoc, Matrix.mul_nonsing_inv s (isUnit_iff_ne_zero.2 hs), one_mul] at e
  exact e.symm

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem det_splitUnipotentSection (n r : ℕ) (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (z : Fin r × Fin (n - r - 1) → Q.x.K) :
    (Q.splitUnipotentSection n r bA bB z).det = 1 := by
  have hT : (Q.splitUnipotentSection n r bA bB z).BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    have hij' : j.val < i.val := hij
    simp only [QS.splitUnipotentSection, of_apply]
    rw [if_neg (fun h => by subst h; exact lt_irrefl _ hij)]
    rw [dif_neg (by omega), dif_neg (by omega)]
  rw [Matrix.det_of_upperTriangular hT]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [QS.splitUnipotentSection]

theorem nUp_det (n r : ℕ) (z : Fin r → Q.x.K) : (Q.nUp n r r z).det = 1 := by
  have hT : (Q.nUp n r r z).BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    have hij' : j.val < i.val := hij
    simp only [QS.nUp, of_apply]
    rw [if_neg (fun h => by subst h; exact lt_irrefl _ hij)]
    rw [dif_neg (by omega)]
  rw [Matrix.det_of_upperTriangular hT]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [QS.nUp]

theorem continuous_splitUnipotentSection (n r : ℕ) : Continuous fun p : (QL.TA n r → Q.x.K) × (QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K) =>
    Q.splitUnipotentSection n r p.1 p.2.1 p.2.2 := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.splitUnipotentSection, of_apply]
  split_ifs <;> fun_prop

theorem nUp_cont (n r : ℕ) : Continuous fun z : Fin r → Q.x.K => Q.nUp n r r z := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.nUp, of_apply]
  split_ifs <;> fun_prop

theorem continuous_splitCharacter (n : ℕ) : Continuous fun u : Matrix (Fin n) (Fin n) Q.x.K => Q.splitOrbitalSuperdiagonalCharacter u := by
  unfold QS.splitOrbitalSuperdiagonalCharacter
  have hψ : Continuous fun a : Q.x.K => ((Q.D.ψ a : Circle) : ℂ) := continuous_subtype_val.comp Q.D.cont
  refine hψ.comp ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs <;> fun_prop

end ArtinGaloisProofs.SplitLatticeFubini
