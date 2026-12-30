import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
namespace AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
noncomputable section
open Polynomial
variable {p : ℕ} [Fact p.Prime]
local notation "𝒢" => PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

abbrev nz_K (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (α : PadicAlgCl p) :
    IntermediateField ℚ_[p] (PadicAlgCl p) :=
  (IntermediateField.adjoin E {α}).restrictScalars ℚ_[p]

theorem nz_mem_K {E : IntermediateField ℚ_[p] (PadicAlgCl p)} {α y : PadicAlgCl p} :
    y ∈ nz_K E α ↔ y ∈ IntermediateField.adjoin E {α} := IntermediateField.mem_restrictScalars ℚ_[p]

theorem nz_mem_fix (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (α : PadicAlgCl p) (g : 𝒢) :
    g ∈ (nz_K E α).fixingSubgroup ↔ (∀ y ∈ E, g y = y) ∧ g α = α := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    refine ⟨fun y hy => h y (nz_mem_K.2 ?_), h α (nz_mem_K.2 (IntermediateField.mem_adjoin_simple_self E α))⟩
    exact IntermediateField.algebraMap_mem _ (⟨y, hy⟩ : E)
  · rintro ⟨hE, hα⟩ y hy
    have hS : (E : Set (PadicAlgCl p)) ∪ {α} ⊆ IntermediateField.fixedField (Subgroup.zpowers g) := by
      intro z hz
      have hgz : g z = z := by
        rcases hz with hz | hz
        · exact hE z hz
        · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hα
      have hst : Subgroup.zpowers g ≤ MulAction.stabilizer 𝒢 z :=
        Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (by rw [AlgEquiv.smul_def]; exact hgz))
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro f hf
      have := MulAction.mem_stabilizer_iff.1 (hst hf)
      rwa [AlgEquiv.smul_def] at this
    have hle := IntermediateField.adjoin_le_iff.2 hS
    rw [← IntermediateField.restrictScalars_adjoin] at hle
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) g (Subgroup.mem_zpowers g)

theorem nz_fixed (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (α y : PadicAlgCl p)
    (h : ∀ g ∈ (nz_K E α).fixingSubgroup, g y = y) : y ∈ IntermediateField.adjoin E {α} := by
  have h1 : y ∈ IntermediateField.fixedField (nz_K E α).fixingSubgroup :=
    (IntermediateField.mem_fixedField_iff _ _).2 h
  rw [InfiniteGalois.fixedField_fixingSubgroup] at h1
  exact nz_mem_K.1 h1

theorem nz_integral (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (α : PadicAlgCl p) : IsIntegral E α :=
  (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) α).tower_top

theorem nz_findim (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
    (α : PadicAlgCl p) : FiniteDimensional ℚ_[p] (nz_K E α) := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) α)
  rw [nz_K, IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_union,
    IntermediateField.adjoin_self]
  infer_instance

theorem nz_finrank (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (α : PadicAlgCl p) (u : E)
    (hα : α ^ p = (u : PadicAlgCl p)) (hu : ∀ b : E, b ^ p ≠ u) :
    Module.finrank E (IntermediateField.adjoin E {α}) = p := by
  have hp : p.Prime := Fact.out
  have hirr := X_pow_sub_C_irreducible_of_prime hp hu
  have hmon : (X ^ p - C u : E[X]).Monic := monic_X_pow_sub_C u hp.ne_zero
  have hev : aeval α (X ^ p - C u : E[X]) = 0 := by
    simp [hα]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hev hmon
  rw [IntermediateField.adjoin.finrank (nz_integral E α), ← hmin, natDegree_X_pow_sub_C]

end
end AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
