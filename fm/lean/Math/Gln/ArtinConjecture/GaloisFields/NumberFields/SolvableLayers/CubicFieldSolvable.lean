import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableLayers.WeakBaseChangeData

set_option autoImplicit false
open NumberField Polynomial
open ArtinGalois.Data DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem isGalois_rat_algebraicClosure₂ : IsGalois ℚ Qb :=
  isGalois_iff.2 ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, IsAlgClosure.normal ℚ Qb⟩

theorem mem_of_fix {N : Fld} (x : Qb) (h : ∀ g ∈ N.fixingSubgroup, g x = x) : x ∈ N := by
  haveI := isGalois_rat_algebraicClosure₂
  rw [← InfiniteGalois.fixedField_fixingSubgroup N]
  exact fun g => h g g.2

theorem galOver_stable {F N : Fld} (h : CharactersWithLocalConditions.GalOver F N) : ∀ g ∈ CharactersWithLocalConditions.Gal F, ∀ x ∈ N, g x ∈ N := by
  intro g hg x hx
  refine mem_of_fix _ (fun h' hh' => ?_)
  have h1 := h.2 g⁻¹ (inv_mem hg) h' hh'
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 x hx
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
  have h3 := congrArg g h2
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h3

instance cubeSplits : Fact ((X ^ 3 - C (2 : ℚ)).map (algebraMap ℚ Qb)).Splits :=
  ⟨IsAlgClosed.splits _⟩

theorem cube_ker (σ : AbsGaloisRat) (hσ : Polynomial.Gal.restrict (X ^ 3 - C (2 : ℚ)) Qb σ = 1) :
    σ ∈ cubeRootTwoSplittingField.fixingSubgroup := by
  have hroot : ∀ z ∈ {z : Qb | z ^ 3 = 2}, σ ∈ MulAction.stabilizer AbsGaloisRat z := by
    intro z hz
    have := Polynomial.Gal.restrict_smul (p := X ^ 3 - C (2 : ℚ)) (E := Qb) σ ⟨z, cube_sub hz⟩
    rw [hσ, one_smul] at this
    exact (this.symm : σ z = z)
  have hle : cubeRootTwoSplittingField ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    unfold cubeRootTwoSplittingField
    refine IntermediateField.adjoin_le_iff.2 (fun z hz => ?_)
    rintro ⟨τ, hτ⟩
    exact (Subgroup.zpowers_le.2 (hroot z hz)) hτ
  exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers σ)

theorem cube_der : ∃ n, derivedSeries AbsGaloisRat n ≤ cubeRootTwoSplittingField.fixingSubgroup := by
  obtain ⟨n, hn⟩ := (gal_X_pow_sub_C_isSolvable 3 (2 : ℚ)).solvable
  refine ⟨n, fun σ hσ => cube_ker σ ?_⟩
  have := map_derivedSeries_le_derivedSeries (Polynomial.Gal.restrict (X ^ 3 - C (2 : ℚ)) Qb) n
    ⟨σ, hσ, rfl⟩
  rw [hn] at this
  exact this

end ArtinGaloisProofs.SolvableLayerTower
