import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties

set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.TotallyComplexNonCM

lemma exists_cc (φ : Qb →+* ℂ) : ∃ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast φ q).symm
  exact ⟨AlgEquiv.restrictNormal (Complex.conjAe.restrictScalars ℚ) Qb, φ,
    fun z => AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb z⟩

lemma cube_not_rat (r : Qb) (hr : r ^ 3 = 2) : ∃ σ : AbsGaloisRat, σ r ≠ r := by
  by_contra! h
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 h
  have h2 : q ^ 3 = 2 := by
    apply (algebraMap ℚ Qb).injective
    rw [map_pow, hq, hr, map_ofNat]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 := congrArg (padicValRat 2) h2
  have h4 : padicValRat 2 ((2 : ℕ) : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [padicValRat.pow] at h3
  push_cast at h3 h4
  omega

lemma fix_cube_one {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {u : Qb} (h : u ^ 3 = 1) (hu : c u = u) : u = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  have h1 : star (φ u) = φ u := by rw [← hφ, hu]
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 h1
  have h2 : x ^ 3 = 1 := by
    have h3 : (φ u) ^ 3 = 1 := by rw [← map_pow, h, map_one]
    rw [hx] at h3
    exact_mod_cast h3
  have h4 : x = 1 := by nlinarith [sq_nonneg (x + 1), sq_nonneg x]
  apply φ.injective
  rw [hx, h4, map_one, Complex.ofReal_one]

lemma root_fixed {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {r : Qb} (hr : r ^ 3 = 2) :
    ∃ z : Qb, z ^ 3 = 2 ∧ c z = z := by
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have hcr : c r ^ 3 = 2 := by rw [← map_pow, hr, map_ofNat]
  have hcc : c (c r) = r := by
    obtain ⟨φ, hφ⟩ := hc
    exact φ.injective (by rw [hφ, hφ, star_star])
  have hc0 : c r ≠ 0 := by simpa using hr0
  refine ⟨(c r) ^ 2 / r, ?_, ?_⟩
  · rw [div_pow, ← pow_mul, mul_comm 2 3, pow_mul, hcr, hr]
    norm_num
  · rw [map_div₀, map_pow, hcc, div_eq_div_iff hc0 hr0]
    linear_combination hr - hcr

lemma ne_fixed {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {r s : Qb} (hr : r ^ 3 = 2) (hs : s ^ 3 = 2)
    (hne : s ≠ r) (h1 : c r = r) (h2 : c s = s) : False := by
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have := fix_cube_one hc (u := s / r) (by rw [div_pow, hr, hs]; norm_num) (by rw [map_div₀, h1, h2])
  exact hne ((div_eq_one_iff_eq hr0).1 this)

lemma mem_cubeRootField {z : Qb} (h : z ^ 3 = 2) : z ∈ cubeRootTwoSplittingField :=
  IntermediateField.subset_adjoin ℚ _ h

lemma totCx {F : Fld} (hF : cubeRootTwoSplittingField ≤ F) : IsTotallyComplexField F := by
  intro c hc
  by_contra! h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qb) (show 0 < 3 by norm_num)
  obtain ⟨σ, hσ⟩ := cube_not_rat r hr
  have hs : σ r ^ 3 = 2 := by rw [← map_pow, hr, map_ofNat]
  exact ne_fixed hc hr hs hσ (h r (hF (mem_cubeRootField hr))) (h _ (hF (mem_cubeRootField hs)))

lemma not_cm {F : Fld} (hF : cubeRootTwoSplittingField ≤ F) : ¬ IsCMSubfield F := by
  rintro ⟨-, -, hagree⟩
  obtain ⟨c, hc⟩ := exists_cc
    (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qb) (show 0 < 3 by norm_num)
  obtain ⟨z, hz, hcz⟩ := root_fixed hc hr
  obtain ⟨σ, hσ⟩ := cube_not_rat z hz
  have hs : σ z ^ 3 = 2 := by rw [← map_pow, hz, map_ofNat]
  have hc' : RegularReciprocity.St.IsComplexConjugationElement (σ * c * σ⁻¹) := by
    obtain ⟨φ, hφ⟩ := hc
    refine ⟨φ.comp ((σ⁻¹ : AbsGaloisRat) : Qb →+* Qb), fun x => ?_⟩
    show φ (σ⁻¹ (σ (c (σ⁻¹ x)))) = star (φ (σ⁻¹ x))
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, hφ]
  refine ne_fixed hc hz hs hσ hcz ?_
  rw [hagree c _ hc hc' _ (hF (mem_cubeRootField hs))]
  simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv, hcz]

end ArtinGaloisProofs.TotallyComplexNonCM

namespace ArtinGalois.BNodes2

theorem totallyComplexNotCMClaims_holds : TotallyComplexNotCMClaims := fun d1 =>
  ⟨ArtinGaloisProofs.TotallyComplexNonCM.totCx d1.cube, ArtinGaloisProofs.TotallyComplexNonCM.not_cm d1.cube⟩

end ArtinGalois.BNodes2
