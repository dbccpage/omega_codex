import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.LocalTypes
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
variable {G H Y : Type} [Group G] [Group H] [AddCommGroup Y] [Module ℂ Y]
theorem groupAlgebraAction_eq_linearCombination (x : H →₀ ℂ) (φ : H → ℂ) : actF x φ = Finsupp.linearCombination ℂ (fun c => rt c φ) x := by
  rw [Finsupp.linearCombination_apply]; rfl
def aRel (Kg : Subgroup G) (J : G →* H) (Fl : Finset G) (c : G → G → ℂ) : Set (H →₀ ℂ) :=
  {x | ∃ k ∈ Kg, x = Finsupp.single (J k) 1 - ∑ p ∈ Fl, Finsupp.single (J p) (c k p)}
theorem aRel_supp {Kg : Subgroup G} {J : G →* H} {Fl : Finset G} {c : G → G → ℂ} (hFl : ∀ p ∈ Fl, p ∈ Kg) :
    ∀ x ∈ aRel Kg J Fl c, ∀ h ∈ x.support, h ∈ Kg.map J := by
  rintro x ⟨k, hk, rfl⟩ h hh
  have hs := Finsupp.support_sub hh
  rcases Finset.mem_union.1 hs with h1 | h1
  · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h1
    exact ⟨k, hk, h1.symm⟩
  · obtain ⟨p, hp, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum h1)
    have := Finsupp.support_single_subset h2
    rw [Finset.mem_singleton] at this
    exact ⟨p, hFl p hp, this.symm⟩
theorem map_mem_localTypeFunctions (Kg : Subgroup G) (J : G →* H) (Fl : Finset G) (c : G → G → ℂ) (hFl : ∀ p ∈ Fl, p ∈ Kg)
    (E : Set (G → Y)) (hE : ∀ k ∈ Kg, ∀ y ∈ E, rt k y ∈ E)
    (hrel : ∀ k ∈ Kg, ∀ y ∈ E, rt k y = ∑ p ∈ Fl, c k p • rt p y) (α : (G → Y) →ₗ[ℂ] (H → ℂ))
    (hα : ∀ y ∈ E, ∀ g ∈ Kg, α (rt g y) = rt (J g) (α y)) : ∀ y ∈ E, α y ∈ LocalTypeFunctions (aRel Kg J Fl c) (Kg.map J) := by
  rintro y hy x ⟨k, hk, rfl⟩ _ ⟨k1, hk1, rfl⟩
  have hy1 := hE k1 hk1 y hy
  rw [← hα y hy k1 hk1, groupAlgebraAction_eq_linearCombination, map_sub, map_sum, Finsupp.linearCombination_single, one_smul,
    ← hα _ hy1 k hk, hrel k hk _ hy1, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finsupp.linearCombination_single, map_smul, hα _ hy1 p (hFl p hp)]
end InducedModule.TypeSpaceFiniteDim
