import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SeparatedSurjectiveStatements

namespace PadicSections
namespace MagnusFiltration

theorem s2Onto : AbelianizationSurjective := by
  intro p _ _ g _ F _ _ x hP ab hab hadd hx v
  have : CompactSpace F := hP.prop.compact
  let ψ : Additive F →+ (SL g → ℤ_[p]) :=
    AddMonoidHom.mk' (fun a => ab (Additive.toMul a)) (fun a b => hadd _ _)
  have hS : IsClosed ((ψ.range : AddSubgroup (SL g → ℤ_[p])) : Set (SL g → ℤ_[p])) := by
    have : ((ψ.range : AddSubgroup (SL g → ℤ_[p])) : Set (SL g → ℤ_[p])) = Set.range ab := by
      ext y
      simp only [SetLike.mem_coe, AddMonoidHom.mem_range, Set.mem_range]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨Additive.toMul a, ha⟩
      · rintro ⟨a, ha⟩
        exact ⟨Additive.ofMul a, ha⟩
    rw [this]
    exact (isCompact_range hab).isClosed
  have hone : ∀ i, Pi.single i (1 : ℤ_[p]) ∈ ψ.range := fun i => ⟨Additive.ofMul (x i), hx i⟩
  have hsingle : ∀ i (c : ℤ_[p]), Pi.single i c ∈ ψ.range := by
    intro i c
    refine DenseRange.induction_on (PadicInt.denseRange_intCast (p := p)) c ?_ ?_
    · exact hS.preimage (continuous_single i)
    · intro n
      have h1 : (Pi.single i ((n : ℤ) : ℤ_[p]) : SL g → ℤ_[p]) = n • Pi.single i (1 : ℤ_[p]) := by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      show Pi.single i ((n : ℤ) : ℤ_[p]) ∈ ψ.range
      rw [h1]
      exact AddSubgroup.zsmul_mem _ (hone i) n
  have hv : v ∈ ψ.range := by
    rw [← Finset.univ_sum_single v]
    exact AddSubgroup.sum_mem _ (fun i _ => hsingle i (v i))
  obtain ⟨a, ha⟩ := hv
  exact ⟨Additive.toMul a, ha⟩

end MagnusFiltration
end PadicSections
