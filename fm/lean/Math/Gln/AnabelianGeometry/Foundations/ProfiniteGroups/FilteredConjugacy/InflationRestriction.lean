import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.CocycleStatements

namespace PadicSections
namespace G

theorem pshInfRes_holds : CocycleInflationRestriction := by
  intro P M _ _ N hN ph hgen act hact1 hmul hinv adm _hadm hN0 c hc hcoc
  obtain ⟨m, hm⟩ := hN0 c hc hcoc
  set d : P → M := fun x => c x - (act x m - m) with hd
  have dcoc : ∀ x y, d (x * y) = d x + act x (d y) := by
    intro x y
    simp only [hd, hcoc x y, hmul, map_sub]
    abel
  have dN : ∀ g ∈ N, d g = 0 := by
    intro g hg
    simp only [hd, hm g hg, sub_self]
  have d1 : d 1 = 0 := dN 1 N.one_mem
  have dph : d ph = 0 := by
    apply hinv
    intro g' hg'
    have hg : ph⁻¹ * g' * ph ∈ N := by
      have := hN.conj_mem g' hg' ph⁻¹
      simpa [inv_inv] using this
    have e : ph * (ph⁻¹ * g' * ph) = g' * ph := by group
    have h1 := dcoc ph (ph⁻¹ * g' * ph)
    rw [dN _ hg, map_zero, add_zero, e, dcoc g' ph, dN g' hg', zero_add] at h1
    exact h1
  have dphi : d ph⁻¹ = 0 := by
    have h1 := dcoc ph ph⁻¹
    rw [mul_inv_cancel, d1, dph, zero_add] at h1
    have h2 : act ph⁻¹ (act ph (d ph⁻¹)) = d ph⁻¹ := by
      rw [← hmul, inv_mul_cancel, hact1]; rfl
    rw [← h1, map_zero] at h2
    exact h2.symm
  have dpow : ∀ s : ℤ, d (ph ^ s) = 0 := by
    intro s
    induction s using Int.induction_on with
    | zero => simpa using d1
    | succ k ih => rw [zpow_add_one, dcoc, ih, dph, map_zero, add_zero]
    | pred k ih => rw [zpow_sub_one, dcoc, ih, dphi, map_zero, add_zero]
  refine ⟨m, fun x => ?_⟩
  obtain ⟨g, hg, s, rfl⟩ := hgen x
  have h0 : d (g * ph ^ s) = 0 := by rw [dcoc, dN g hg, dpow s, map_zero, add_zero]
  have : c (g * ph ^ s) - (act (g * ph ^ s) m - m) = 0 := h0
  exact sub_eq_zero.mp this

end G
end PadicSections
