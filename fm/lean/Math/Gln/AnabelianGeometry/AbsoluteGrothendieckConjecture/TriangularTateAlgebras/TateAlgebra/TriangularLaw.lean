import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.ReductionLifts
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {r : Red p K}

theorem triangular_iff_triangular_reduction {g : ℕ} {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K}
    {Fb : Fin g → MvPolynomial (Fin g ⊕ Fin g) r.k} (h : ∀ i, IsRed r (F i) (Fb i))
    (h0 : ∀ i, constantCoeff (F i) = 0) : Tri F ↔ IsTriangularPolyLaw Fb := by
  classical
  have hG : ∀ i : Fin g, IsRed r (F i - X (Sum.inl i) - X (Sum.inr i))
      (Fb i - MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) := fun i =>
    isReduction_sub (isReduction_sub (h i) (isReduction_X _)) (isReduction_X _)
  constructor
  · intro hT i
    rw [MvPolynomial.mem_supported]
    intro v hv
    rw [Finset.mem_coe, MvPolynomial.mem_vars] at hv
    obtain ⟨d, hd, hvd⟩ := hv
    by_contra hlow
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, ← (hG i).2.2 d] at hd
    apply hd
    rw [r.res_eq_zero _ ((hG i).2.1 d)]
    rcases v with j | j
    · exact (hT i).2.2.2 d j (not_lt.mp hlow) (Or.inl (Finsupp.mem_support_iff.mp hvd))
    · exact (hT i).2.2.2 d j (not_lt.mp hlow) (Or.inr (Finsupp.mem_support_iff.mp hvd))
  · intro hP i
    refine ⟨(h i).1, (h i).2.1, h0 i, fun I j hij hI => ?_⟩
    rw [← r.res_eq_zero _ ((hG i).2.1 I), (hG i).2.2 I]
    by_contra hne
    have hmem := CompatibilityTheory.MvPolynomial.mem_support_iff.mpr hne
    have hs := hP i
    rw [MvPolynomial.mem_supported] at hs
    rcases hI with hI | hI
    · have hv := (MvPolynomial.mem_vars _).mpr ⟨I, hmem, Finsupp.mem_support_iff.mpr hI⟩
      have hl : j < i := hs (Finset.mem_coe.mpr hv)
      exact absurd hl (not_lt.mpr hij)
    · have hv := (MvPolynomial.mem_vars _).mpr ⟨I, hmem, Finsupp.mem_support_iff.mpr hI⟩
      have hl : j < i := hs (Finset.mem_coe.mpr hv)
      exact absurd hl (not_lt.mpr hij)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
