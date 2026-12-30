import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumStatements

noncomputable section

namespace PadicSections
namespace G

open HE

theorem mem_range_of_isSeparable_of_forall_fixed {F L : Type} [Field F] [Field L] [Algebra F L] [hN : Normal F L] (x : L)
    (hs : IsSeparable F x) (hfix : ∀ σ : L ≃ₐ[F] L, σ x = x) : x ∈ (algebraMap F L).range := by
  classical
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hsub : ∀ r ∈ (minpoly F x).rootSet L, r = x := by
    intro r hr
    rw [Polynomial.mem_rootSet] at hr
    have hm : minpoly F r = minpoly F x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr.2 (minpoly.monic hint)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := L)).1 hm
    rw [← hσ]
    exact hfix σ
  have hcard := Polynomial.card_rootSet_eq_natDegree hs (hN.splits x)
  have hle : Fintype.card ((minpoly F x).rootSet L) ≤ 1 :=
    Fintype.card_le_one_iff.2 fun a b => Subtype.ext ((hsub a a.2).trans (hsub b b.2).symm)
  have hpos := minpoly.natDegree_pos hint
  exact minpoly.natDegree_eq_one_iff.1 (by omega)

theorem charP_domain_of_injective {R A : Type} [Ring R] [Ring A] {f : R →+* A} (hf : Function.Injective f)
    (p : ℕ) [CharP A p] : CharP R p :=
  ⟨fun x => by rw [← hf.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff A p]⟩

theorem geometricFixedRadicial_holds : GeometricFixedRadicial := by
  intro p hp K _ hchar E hfin z hz
  let S' : IntermediateField K (Cl K) := IntermediateField.adjoin K ((E : Set (Cl K)) ∪ kSet p)
  have hN : Normal S' (Cl K) := Normal.tower_top_of_normal K S' (Cl K)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (separableClosure S' (Cl K)) p :=
    charP_domain_of_injective (algebraMap (separableClosure S' (Cl K)) (Cl K)).injective p
  have : ExpChar (separableClosure S' (Cl K)) p := ExpChar.prime hp
  obtain ⟨n, w, hw⟩ := IsPurelyInseparable.pow_mem (separableClosure S' (Cl K)) p z
  have hmem : z ^ p ^ n ∈ separableClosure S' (Cl K) := by rw [← hw]; exact w.2
  have hs : IsSeparable S' (z ^ p ^ n) := (mem_separableClosure_iff).1 hmem
  have hfix : ∀ σ : Cl K ≃ₐ[S'] Cl K, σ (z ^ p ^ n) = z ^ p ^ n := by
    intro σ
    have hS : ∀ x ∈ S', σ x = x := fun x hx => σ.commutes ⟨x, hx⟩
    let g : GK K := σ.restrictScalars K
    have hg1 : g ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hS x (IntermediateField.subset_adjoin K _ (Or.inl hx))
    have hg2 : g ∈ barPart (K := K) p ⊤ :=
      ⟨Subgroup.mem_top _, fun x hx => hS x (IntermediateField.subset_adjoin K _ (Or.inr hx))⟩
    rw [map_pow]
    exact congrArg (· ^ p ^ n) (hz g hg1 hg2)
  obtain ⟨a, ha⟩ := mem_range_of_isSeparable_of_forall_fixed (F := S') (z ^ p ^ n) hs hfix
  refine ⟨n, ?_⟩
  have hmS : z ^ p ^ n ∈ S' := by rw [← ha]; exact a.2
  have hle : S'.toSubfield ≤ CompositumWithConstants p E := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_mono ?_
    rintro x (⟨c, rfl⟩ | hx)
    · exact Or.inl (E.algebraMap_mem c)
    · exact hx
  exact hle hmS

end G
end PadicSections

end
