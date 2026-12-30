import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

open Polynomial in
theorem l5a_odd : ST.oddTransitiveTwoPowExtension (p := p) := by
  intro K L hKL n hn α hinj htr hst i i'
  obtain ⟨hle, hfin, k, hk⟩ := hKL
  have : FiniteDimensional ℚ_[p] L := hfin
  have : FiniteDimensional ℚ_[p] K := FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective
  set x := α i with hx
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  have : Normal L (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] L (PadicAlgCl p)
  have hxK : IsIntegral K x := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x).tower_top
  have hxL : IsIntegral L x := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x).tower_top
  have hroot : ∀ y : PadicAlgCl p, aeval y (minpoly K x) = 0 ↔ ∃ j, α j = y := by
    intro y
    constructor
    · intro h
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hxK.isAlgebraic h
      have hmem : σ.restrictScalars ℚ_[p] ∈ K.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro z hz
        exact σ.commutes ⟨z, hz⟩
      obtain ⟨j, hj⟩ := hst _ hmem i
      exact ⟨j, by rw [← hj, ← hσ]; rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨σ, hσ, hσx⟩ := htr i j
      let τ := IntermediateField.fixingSubgroupEquiv K ⟨σ, hσ⟩
      have hτ : τ x = σ x := rfl
      rw [← hσx, ← hτ, aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have hFsep : (minpoly K x).Separable := (minpoly.irreducible hxK).separable
  have hFspl : Splits ((minpoly K x).map (algebraMap K (PadicAlgCl p))) := IsAlgClosed.splits _
  have hset : (minpoly K x).rootSet (PadicAlgCl p) = Set.range α := by
    ext y
    rw [mem_rootSet, Set.mem_range]
    constructor
    · rintro ⟨-, h⟩; exact (hroot y).1 h
    · intro h; exact ⟨minpoly.ne_zero hxK, (hroot y).2 h⟩
  have hdegF : (minpoly K x).natDegree = n := by
    classical
    rw [← card_rootSet_eq_natDegree hFsep hFspl]
    have := Set.card_range_of_injective hinj
    rw [Fintype.card_fin] at this
    rw [← this]
    exact Fintype.card_congr (CompatibilityTheory.Equiv.setCongr hset)
  set φ : K →+* L := (IntermediateField.inclusion hle).toRingHom with hφ
  have hcomp : (algebraMap L (PadicAlgCl p)).comp φ = algebraMap K (PadicAlgCl p) := by
    ext z; rfl
  have hdvdL : minpoly L x ∣ (minpoly K x).map φ := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_map, hcomp, ← aeval_def, minpoly.aeval]
  have hdvd : (minpoly L x).map (algebraMap L (PadicAlgCl p)) ∣
      (minpoly K x).map (algebraMap K (PadicAlgCl p)) := by
    rw [← hcomp, ← Polynomial.map_map]
    exact Polynomial.map_dvd _ hdvdL
  have hdle : (minpoly L x).natDegree ≤ n := by
    rw [← hdegF, ← natDegree_map_eq_of_injective (algebraMap K (PadicAlgCl p)).injective,
      ← natDegree_map_eq_of_injective (algebraMap L (PadicAlgCl p)).injective (minpoly L x)]
    exact natDegree_le_of_dvd hdvd ((minpoly.monic hxK).map _).ne_zero
  have hKx : Module.finrank ℚ_[p] ((IntermediateField.adjoin K {x}).restrictScalars ℚ_[p])
      = Module.finrank ℚ_[p] K * n := by
    rw [← hdegF, ← IntermediateField.adjoin.finrank hxK]
    exact (Module.finrank_mul_finrank ℚ_[p] K (IntermediateField.adjoin K {x})).symm
  have hLx : Module.finrank ℚ_[p] ((IntermediateField.adjoin L {x}).restrictScalars ℚ_[p])
      = Module.finrank ℚ_[p] L * (minpoly L x).natDegree := by
    rw [← IntermediateField.adjoin.finrank hxL]
    exact (Module.finrank_mul_finrank ℚ_[p] L (IntermediateField.adjoin L {x})).symm
  have hsub : (IntermediateField.adjoin K {x}).restrictScalars ℚ_[p] ≤
      (IntermediateField.adjoin L {x}).restrictScalars ℚ_[p] := by
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_adjoin]
    apply IntermediateField.adjoin.mono
    exact Set.union_subset_union_left _ hle
  have hdvdQ := IntermediateField.finrank_dvd_of_le_right hsub
  rw [hKx, hLx, hk, mul_assoc, mul_left_comm] at hdvdQ
  have hKpos : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  have hn2 : n ∣ (minpoly L x).natDegree * 2 ^ k := by
    rw [mul_comm]; exact Nat.dvd_of_mul_dvd_mul_left hKpos hdvdQ
  have hcop : Nat.Coprime n (2 ^ k) := Nat.Coprime.pow_right k (Odd.coprime_two_right hn)
  have hndvd : n ∣ (minpoly L x).natDegree := Nat.Coprime.dvd_of_dvd_mul_right hcop hn2
  have hdeq : (minpoly L x).natDegree = n :=
    le_antisymm hdle (Nat.le_of_dvd (minpoly.natDegree_pos hxL) hndvd)
  have hGF : (minpoly K x).map (algebraMap K (PadicAlgCl p)) =
      (minpoly L x).map (algebraMap L (PadicAlgCl p)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le ((minpoly.monic hxL).map _)
      ((minpoly.monic hxK).map _) hdvd ?_
    rw [natDegree_map_eq_of_injective (algebraMap K (PadicAlgCl p)).injective,
      natDegree_map_eq_of_injective (algebraMap L (PadicAlgCl p)).injective, hdeq, hdegF]
  have h1 : aeval (α i') (minpoly L x) = 0 := by
    rw [← eval_map_algebraMap, ← hGF, eval_map_algebraMap]
    exact (hroot (α i')).2 ⟨i', rfl⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hxL.isAlgebraic h1
  refine ⟨σ.restrictScalars ℚ_[p], ?_, hσ⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  exact σ.commutes ⟨z, hz⟩

end ArtinAllFieldsProofs.CrystallinePath
