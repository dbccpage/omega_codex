import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]

theorem cyclotomic_uniformizer_and_integers_atEveryPrime : ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ k, 1 ≤ k → ‖X.ζ k - 1‖ ^ (p ^ (k - 1) * (p - 1)) = (p : ℝ)⁻¹ ∧ (∀ x ∈ ℚ_[p]⟮X.ζ k⟯, (x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖X.ζ k - 1‖ ^ n) ∧ (‖x‖ ≤ 1 → ∃ q : ℤ_[p][X], x = q.eval₂ ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom) (X.ζ k))) :=
  fun _ _ X _ k hk => ⟨norm_primitiveRoot_sub_one_pow₂ hk (X.ep k).1, fun _ hx => cyclotomic_norm_eq_zpow_and_integers hk (X.ep k).1 hx⟩

end ProPGrothendieck.SenTheoryCharts
