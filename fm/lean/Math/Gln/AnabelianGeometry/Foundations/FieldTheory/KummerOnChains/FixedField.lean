import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PowerFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR Polynomial

theorem chainFixedElementIsRational_of (hCi : NormalisedChainInTower) : ChainFixedElementIsRational := by
  classical
  intro k _ l n a hk hl hl0 hn ha z S hz f hf
  obtain ⟨hzM, -, -, -, htz, -, -⟩ := hCi k l n a hk hl hl0 hn ha z S hz
  have : IsGalois (RatFunc k) (MarkedLineTower l a) :=
    isGalois_proLTower k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)
  set Kz : IntermediateField k (AlgebraicClosure (RatFunc k)) := IntermediateField.adjoin k {z} with hKz
  have hzK : z ∈ Kz := IntermediateField.mem_adjoin_simple_self k z
  have htK : algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ∈ Kz := by
    have hle : Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z}) ≤
        Kz.toSubfield := by
      rw [Subfield.closure_le]
      rintro x (⟨c, rfl⟩ | hx)
      · exact Kz.algebraMap_mem c
      · rw [Set.mem_singleton_iff.mp hx]; exact hzK
    exact hle htz
  have polarization_condition : ∀ p : k[X], algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))
      (algebraMap k[X] (RatFunc k) p) ∈ Kz := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact Kz.algebraMap_mem c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial m c h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]
      exact mul_mem h htK
  have hrat : ∀ r : RatFunc k, algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) r ∈ Kz := by
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact div_mem (polarization_condition _) (polarization_condition _)
  let E0 : Subfield (MarkedLineTower l a) := Kz.toSubfield.comap (MarkedLineTower l a).val.toRingHom
  let E : IntermediateField (RatFunc k) (MarkedLineTower l a) := E0.toIntermediateField (fun x => by
    change ((MarkedLineTower l a).val (algebraMap (RatFunc k) (MarkedLineTower l a) x)) ∈ Kz
    rw [AlgHom.commutes]
    exact hrat x)
  have hfE : f ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσz : σ ∈ fx l a z := by
      intro hz'
      exact (IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ ⟨z, hz'⟩ hzK
    exact hf ⟨σ, hσz⟩
  have hfK : (f : AlgebraicClosure (RatFunc k)) ∈ Kz := hfE
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff k (f : AlgebraicClosure (RatFunc k))).mp hfK
  by_cases hQ : aeval z Q = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hPQ, hQ, div_zero, map_zero, zero_div]
  · exact ⟨P, Q, hQ, hPQ⟩

end G
end PadicSections
