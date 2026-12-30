import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement

namespace PadicSections
namespace G
namespace FixedPlaceAsymptotics

open B WeilBoundSetting

theorem exists_iterate_eq_self_of_finite_orbit₃ {X : Type} (f : X → X) (hf : Function.Injective f) (x : X)
    (ho : {y | ∃ m : ℕ, f^[m] x = y}.Finite) : ∃ b : ℕ, 1 ≤ b ∧ f^[b] x = x := by
  have : Finite {y | ∃ m : ℕ, f^[m] x = y} := ho.to_subtype
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ => (⟨f^[m] x, m, rfl⟩ : {y | ∃ m : ℕ, f^[m] x = y}))
  have he' : f^[m] x = f^[n] x := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨n - m, by omega, ?_⟩
    apply hf.iterate m
    rw [← Function.iterate_add_apply, show m + (n - m) = n by omega, he']
  · refine ⟨m - n, by omega, ?_⟩
    apply hf.iterate n
    rw [← Function.iterate_add_apply, show n + (m - n) = m by omega, he']

theorem finiteDimensional_adjoin_of_isSeparable {k L : Type} [Field k] [Field L] [Algebra k L] (hL : IsFunField k L) (x : L)
    [Algebra.IsSeparable (IntermediateField.adjoin k {x}) L] :
    FiniteDimensional (IntermediateField.adjoin k {x}) L := by
  obtain ⟨S, hS⟩ := hL.1
  have htop : IntermediateField.adjoin (IntermediateField.adjoin k {x}) (S : Set L) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    have hle : IntermediateField.adjoin k (S : Set L) ≤
        (IntermediateField.adjoin (IntermediateField.adjoin k {x}) (S : Set L)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    have hy : y ∈ IntermediateField.adjoin k (S : Set L) := by rw [hS]; trivial
    exact (IntermediateField.mem_restrictScalars k).1 (hle hy)
  have hfd : FiniteDimensional (IntermediateField.adjoin k {x})
      (IntermediateField.adjoin (IntermediateField.adjoin k {x}) (S : Set L)) :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  rw [htop] at hfd
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

theorem coordinatesSeparatePoints_holds : SeparationProperty₂ := by
  intro p k L _ _ _ g d s hF
  have := hF.closed
  obtain ⟨x, htr, hsep⟩ := exists_separating_transcendental₂ hF.fun_field
  obtain ⟨b, hb, hbx⟩ := exists_iterate_eq_self_of_finite_orbit₃ (⇑s.σ) s.σ.injective x (hF.orb x)
  exact ⟨b, x, hb, hbx, htr, finiteDimensional_adjoin_of_isSeparable hF.fun_field x, hsep⟩

end FixedPlaceAsymptotics
end G
end PadicSections
