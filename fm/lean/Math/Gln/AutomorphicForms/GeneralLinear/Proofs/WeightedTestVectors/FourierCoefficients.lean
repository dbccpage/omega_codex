import Gln.AutomorphicForms.GeneralLinear.WeightedTestVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.UnequalRankLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorFourierCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.UnequalRankTestFamily

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem co_rightTranslate_up_eq_mul_aF {m : ℕ} (X : Dat k k) (hι : X.ι = RingHom.id _) (h : m < n) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n)
    (v : (Fin m → EE k) → AdelicBoundedContinuous k n) (w₀ : AdelicBoundedContinuous k n) (t' : Fin n → (Ad k)ˣ) (ρ : (Fin m → EE k) → ℂ)
    (hCo : CoefficientOperatorProperties k n X.c) (hR : RightTranslationProperties k n) (hC : AdelicGLComponentProperties k m) (hM : MatApi (Ad k) m) (hE : ExtensionEmbeddingProperties X.toExt h.le)
    (hfm : ∀ p (w w' : AdelicBoundedContinuous k n) (z z' : G k n) (r : ℂ), (∀ y, glInfiniteComponent y = 1 → co X.c p w (z * y) = r * co X.c p w' (z' * y)) →
      ∀ y, glInfiniteComponent y = 1 → co X.c p (T w) (z * y) = r * co X.c p (T w') (z' * y))
    (htop : ∀ p < m, ∀ (g : GL (Fin m) (EE k)) y, glInfiniteComponent y = 1 →
      co X.c p w₀ (X.j h.le (jE g) * y) = ρ (lastRow₄ g) * co X.c p (v (lastRow₄ g)) (X.j h.le (jE g) * y))
    (hτ : glInfiniteComponent (tau m t') = 1) (p : ℕ) (hp : p < m) (g : G k m) :
    co X.c p (RightTranslationOperator₂ (tau m t') (T w₀)) (up h.le g) = ρ (pinf ∘ lastRow₄ g) * cutoffFirstFactor X h.le T v (tau m t') (fun _ => True) p g := by
  have e1 : ⇑(RightTranslationOperator₂ (tau m t') (T w₀)) = fun x => (T w₀) (x * tau m t') := funext fun x => hR.app _ x _
  rw [e1, hCo.rt]
  unfold cutoffFirstFactor
  rw [if_pos trivial, j_id X.toExt hι h.le g]
  have hg : up h.le g = X.j h.le (jE (glInfiniteComponent g)) * X.j h.le ((jE (glInfiniteComponent g))⁻¹ * g) := by
    rw [← map_mul, mul_inv_cancel_left, j_id X.toExt hι]
  have hy : glInfiniteComponent (X.j h.le ((jE (glInfiniteComponent g))⁻¹ * g) * tau m t') = 1 := by
    rw [map_mul, hτ, mul_one, hE.inf, map_mul, map_inv, (hC.jE _).1, inv_mul_cancel, map_one, map_one]
  have hl : lastRow₄ (glInfiniteComponent g) = pinf ∘ lastRow₄ g := ((hM.map (EE k) pinf).2.2.2 g).1
  rw [hg, mul_assoc, ← hl]
  exact hfm p w₀ (v (lastRow₄ (glInfiniteComponent g))) (X.j h.le (jE (glInfiniteComponent g))) (X.j h.le (jE (glInfiniteComponent g))) (ρ (lastRow₄ (glInfiniteComponent g)))
    (fun y hy' => htop p hp _ y hy') _ hy

end GeneralLinearForms.Proofs₂.TestVectorFourierCoefficients
