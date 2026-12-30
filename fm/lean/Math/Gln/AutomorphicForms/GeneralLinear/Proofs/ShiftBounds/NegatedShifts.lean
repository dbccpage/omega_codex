import Gln.AutomorphicForms.GeneralLinear.Background.AdditiveArchimedeanExponents
import Gln.AutomorphicForms.GeneralLinear.Background.FinitePlaceExponents
import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights
import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.AutomorphicForms.GeneralLinear.Background.QuadraticSymbol
import Gln.AutomorphicForms.GeneralLinear.Proofs.PairGroupings.Shift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.NegatedShiftBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings GeneralLinearForms.Proofs₂.PairGroupingShift

theorem map_tensor_of_map_mul (f : ℂ → ℂ) (hf : ∀ x y, f (x * y) = f x * f y) (a b : Multiset ℂ) : (ten a b).map f = ten (a.map f) (b.map f) := by
  simp only [ten, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, hf]

theorem fix (l : Multiset ℂ) (h : l.map (·⁻¹) = l.map conj) : l.map (fun z => (conj z)⁻¹) = l := by
  have : l.map (fun z => (conj z)⁻¹) = (l.map conj).map (·⁻¹) := by simp [Multiset.map_map, Function.comp_def]
  rw [this, ← h]; simp [Multiset.map_map, Function.comp_def]

section
variable {k : Type} [Field k] [NumberField k]

theorem mem_terms {S : Finset (Pl k)} {a b : Sys k} {m} (ht : Terms S a b m) {v} (hv : v ∉ S) {x} (hx : x ∈ m) {z} (hz : z ∈ x.2 v) :
    z * ((q v ^ x.1 : ℝ) : ℂ) ∈ ten (a v) (b v) := by
  rw [ht v hv]; exact Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨z, hz, rfl⟩⟩

theorem neg (Θ : CuspFormTheory) (api : Θ.CuspClosureRules k) (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (a b : Sys k) m (ha : Θ.Cusp S a) (hb : Θ.Cusp S b) (hm : Tm Θ S a b m) :
    Tm Θ S a b (m.map fun x => (-x.1, x.2)) := by
  refine ⟨fun x hx => ?_, fun v hv => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; exact hm.1 y hy
  · have hf : ∀ x y : ℂ, (conj (x * y))⁻¹ = (conj x)⁻¹ * (conj y)⁻¹ := fun x y => by rw [map_mul, mul_inv]
    have e := map_tensor_of_map_mul (fun z => (conj z)⁻¹) hf (a v) (b v)
    rw [fix _ (api.uni S a ha v hv).1, fix _ (api.uni S b hb v hv).1, hm.2 v hv, Multiset.map_bind] at e
    rw [hm.2 v hv, ← e, Multiset.bind_map]
    refine Multiset.bind_congr fun x hx => ?_
    have hc : (conj ((q v ^ x.1 : ℝ) : ℂ))⁻¹ = ((q v ^ (-x.1) : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal, Real.rpow_neg (by linarith [hq v]), Complex.ofReal_inv]
    conv_rhs => rw [← fix _ (api.uni S x.2 (hm.1 x hx) v hv).1]
    simp only [Multiset.map_map, Function.comp_def, hf, hc]

end

end GeneralLinearForms.Proofs₂.NegatedShiftBounds
