import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.GeneralDense

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem mem_gal_sqrtField_of_map_sqrt_eq {a : ℚ} {g : AbsGaloisRat} (h0 : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a) : g ∈ Gal (sqrtF a) :=
  gal_mem.mpr fun x hx => by
    have : sqrtF a ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y rfl ⟨z, hz⟩
      have : Subgroup.zpowers g ≤ MulAction.stabilizer AbsGaloisRat (ArtinGalois.Data.sq a) := Subgroup.zpowers_le.mpr h0
      exact this hz
    exact this hx ⟨g, Subgroup.mem_zpowers g⟩

theorem galois_sqrt_eq_or_eq_neg₂ (a : ℚ) (g : AbsGaloisRat) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  have h : g (ArtinGalois.Data.sq a) ^ 2 = ArtinGalois.Data.sq a ^ 2 := by rw [← map_pow, sq_spec, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem sq_neg_of_ne {a : ℚ} {g : AbsGaloisRat} (h : g (ArtinGalois.Data.sq a) ≠ ArtinGalois.Data.sq a) : g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a :=
  (galois_sqrt_eq_or_eq_neg₂ a g).resolve_left h

theorem phi_sq (φ : Qb →+* ℂ) (a : ℚ) : φ (ArtinGalois.Data.sq a) ^ 2 = (a : ℂ) := by
  rw [← map_pow, sq_spec, eq_ratCast, map_ratCast]

theorem cc_invol {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (z : Qb) : c (c z) = z := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, hφ, star_star]

theorem cc_neg {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} (ha : a < 0) : c (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, map_neg]
  have hw := phi_sq φ a
  set w := φ (ArtinGalois.Data.sq a)
  have h1 := congrArg Complex.re hw
  have h2 := congrArg Complex.im hw
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im] at h1 h2
  have hre : w.re = 0 := by
    by_contra hne
    have him : w.im = 0 := by
      have : 2 * w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by linarith : w.re = 0) hne
      · exact h
    have : (a : ℝ) < 0 := by exact_mod_cast ha
    nlinarith [sq_nonneg w.re]
  apply Complex.ext <;> simp [hre]

theorem cc_pos {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} (ha : 0 < a) : c (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  have hw := phi_sq φ a
  set w := φ (ArtinGalois.Data.sq a)
  have h1 := congrArg Complex.re hw
  have h2 := congrArg Complex.im hw
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im] at h1 h2
  have him : w.im = 0 := by
    by_contra hne
    have hre : w.re = 0 := by
      have : 2 * w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd (by linarith : w.im = 0) hne
    have : (0 : ℝ) < a := by exact_mod_cast ha
    nlinarith [sq_nonneg w.im]
  apply Complex.ext <;> simp [him]

theorem stab_of_conj {k : Fld} {σ : AbsGaloisRat} (hn : ∀ h ∈ Gal k, σ⁻¹ * h * σ ∈ Gal k) {x : Qb} (hx : x ∈ k) : σ x ∈ k :=
  mem_of_fix fun h hh => by
    have := gal_mem.mp (hn h hh) x hx
    have e : h (σ x) = σ ((σ⁻¹ * h * σ) x) := by
      show h (σ x) = σ (σ⁻¹ (h (σ x)))
      exact (σ.apply_symm_apply _).symm
    rw [e, this]

theorem k_stab (σ : AbsGaloisRat) {x : Qb} (hx : x ∈ d2.k) : σ x ∈ d2.k :=
  stab_of_conj (fun h hh => by simpa using k_conj (g := σ⁻¹) hh) hx

theorem A_stab (d9 : I9 d8) {σ : AbsGaloisRat} (hσ : σ ∈ Gal d9.F) {x : Qb} (hx : x ∈ d9.K ⊔ d6.Mt) : σ x ∈ d9.K ⊔ d6.Mt :=
  stab_of_conj (fun h hh => by simpa using conj_mem_gal_sup_dihedralField d9 (inv_mem hσ) hh) hx

end ArtinGaloisProofs.ReflectionExistence
