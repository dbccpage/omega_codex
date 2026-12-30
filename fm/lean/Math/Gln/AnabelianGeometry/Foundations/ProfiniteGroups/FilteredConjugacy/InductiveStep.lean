import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.CocycleStatements

namespace PadicSections
namespace G

theorem pshStep_holds : FiltrationStepCorrection := by
  intro A P M _ _ _ _ F j nu hsurj hker r r' act hn hact hd adm hadm hcob
  have hcoc : IsAdditiveActionCocycle act (fun x => Multiplicative.toAdd (nu ⟨r' x * (r x)⁻¹, hd x⟩)) := by
    intro x y
    have heq : (⟨r' (x * y) * (r (x * y))⁻¹, hd (x * y)⟩ : F.K j) =
        ⟨r' x * (r x)⁻¹, hd x⟩ * ⟨r x * (r' y * (r y)⁻¹) * (r x)⁻¹, hn x _ (hd y)⟩ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
      group
    show Multiplicative.toAdd (nu ⟨r' (x * y) * (r (x * y))⁻¹, hd (x * y)⟩) = _
    rw [heq, map_mul, hact x ⟨_, hd y⟩, toAdd_mul, toAdd_ofAdd]
  obtain ⟨m, hm⟩ := hcob _ hadm hcoc
  obtain ⟨ka, hka⟩ := hsurj (Multiplicative.ofAdd (-m))
  refine ⟨ka, ka.2, fun x => ?_⟩
  have heqA : r' x * (pshConj (ka : A) r x)⁻¹ =
      (r' x * (r x)⁻¹) * (r x * (ka : A) * (r x)⁻¹) * (ka : A)⁻¹ := by
    simp only [pshConj]
    group
  have hmem : r' x * (pshConj (ka : A) r x)⁻¹ ∈ F.K j := by
    rw [heqA]
    exact (F.K j).mul_mem ((F.K j).mul_mem (hd x) (hn x _ ka.2)) ((F.K j).inv_mem ka.2)
  rw [← hker ⟨_, hmem⟩]
  have heq : (⟨_, hmem⟩ : F.K j) =
      ⟨r' x * (r x)⁻¹, hd x⟩ * ⟨r x * (ka : A) * (r x)⁻¹, hn x _ ka.2⟩ * ka⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact heqA
  rw [heq, map_mul, map_mul, hact x ka, map_inv, hka]
  apply Multiplicative.toAdd.injective
  have hmx := hm x
  simp only [toAdd_mul, toAdd_ofAdd, toAdd_inv, toAdd_one] at hmx ⊢
  rw [hmx, map_neg]
  abel

end G
end PadicSections
