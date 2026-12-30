import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.SpecializationOfLaw
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.DegreeOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.CoboundarySupport

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPolynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem c_C : CharPPolynomialMapStep p := by
  intro k _ _ g F f η υ hT hF0 hf0 hbad hδ
  classical
  obtain ⟨d0, hd0⟩ := MvPolynomial.ne_zero_iff.1 hf0
  have hd0z : d0 ≠ 0 := by
    rintro rfl; exact hd0 (hbad 0 (fun i => by simp))
  obtain ⟨i0, hi0⟩ : ∃ i, d0 i ≠ 0 := by
    by_contra h; push Not at h; exact hd0z (Finsupp.ext h)
  have hne : f.vars.Nonempty :=
    ⟨i0, (MvPolynomial.mem_vars_iff_mem_support i0).2
      ⟨d0, MvPolynomial.mem_support_iff.2 hd0, Finsupp.mem_support_iff.2 hi0⟩⟩
  set j := f.vars.max' hne
  have hjv : j ∈ f.vars := Finset.max'_mem _ _
  have hle : ∀ i ∈ f.vars, i ≤ j := fun i hi => Finset.le_max' _ i hi
  set P := c_Psi k j f with hPdef
  have hM : 1 ≤ P.natDegree := by
    rw [hPdef, c_natDegree_Psi]
    exact Nat.pos_of_ne_zero ((MvPolynomial.mem_vars_iff_degreeOf_ne_zero).1 hjv)
  have hbad' : p ∣ P.natDegree → ∀ d : {b // b ≠ j} →₀ ℕ, (∀ w, p ∣ d w) →
      MvPolynomial.coeff d (P.coeff P.natDegree) = 0 := by
    intro hp d hd
    rw [hPdef, c_coeff_Psi]
    apply hbad
    intro i
    rw [c_J_apply]
    split_ifs
    · exact hp
    · exact hd _
  have hD := congrArg (c_psi k j) hδ
  rw [map_sub, map_sub, c_psi_bind j F hT hF0 f hle, c_psi_inl, c_psi_inr, map_add, map_pow,
    map_mul, MvPolynomial.algHom_C, Polynomial.algebraMap_apply] at hD
  obtain ⟨h1, κ, hκ, hc1⟩ := c_core p P hM hbad' _ _ hD
  have hPe : P = Polynomial.C (MvPolynomial.C κ) * Polynomial.X + Polynomial.C (P.coeff 0) := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le]
    rw [hc1]
  set φ := rename Subtype.val (P.coeff 0)
  have hfe : f = MvPolynomial.C κ * X j + φ := by
    have : f = (c_Psi k j).symm P := by rw [hPdef, AlgEquiv.symm_apply_apply]
    rw [this, hPe, map_add, map_mul, c_Psi_symm_C, c_Psi_symm_C, rename_C]
    congr 2
    rw [AlgEquiv.symm_apply_eq, c_Psi_X_self]
  have hφ : φ ∈ MvPolynomial.supported k {l : Fin g | l < j} := by
    rw [MvPolynomial.mem_supported]
    intro i hi
    have hij : i ≠ j := by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ _ hi)
      exact w.2
    have hfs : f ∈ MvPolynomial.supported k {l : Fin g | l ≤ j} :=
      (MvPolynomial.mem_supported).2 (fun l hl => hle l hl)
    have hφs : φ ∈ MvPolynomial.supported k {l : Fin g | l ≤ j} := by
      have : φ = f - MvPolynomial.C κ * X j := by rw [hfe]; ring
      rw [this]
      exact Subalgebra.sub_mem _ hfs (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ κ)
        (MvPolynomial.X_mem_supported.2 (le_refl j)))
    have := (MvPolynomial.mem_supported.1 hφs) hi
    exact lt_of_le_of_ne this hij
  refine ⟨j, κ, φ, hκ, hfe, hφ, ?_⟩
  rw [MvPolynomial.mem_supported]
  intro v hv
  by_contra hvl
  have h2 := c_vars_eta p η υ v hv
  rw [← hδ, hfe] at h2
  exact hvl ((MvPolynomial.mem_supported.1 (c_supp_delta F hT j κ φ hφ)) h2)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
