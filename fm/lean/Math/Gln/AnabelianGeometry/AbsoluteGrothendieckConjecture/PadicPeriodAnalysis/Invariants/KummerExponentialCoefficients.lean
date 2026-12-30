import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.MultinomialExpansion
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem norm_φ_C (c : Cp) : ‖polyToGaussField S (MvPolynomial.C c)‖ = ‖c‖ := by
  rw [norm_polynomialMap_eq_polyradiusGaussNorm]
  have : ((MvPolynomial.C c : MvPolynomial (Fin S.g) Cp) : S.PS) = MvPowerSeries.C c := by
    ext I; simp [MvPowerSeries.coeff_C]
  rw [this]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C S.rad c

theorem extendsPadicNorm_polydiscGaussField : AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.extendsPadicNorm (polydiscGaussField S) p := by
  intro n
  have h : ((n : ℕ) : polydiscGaussField S) = polyToGaussField S (MvPolynomial.C (n : Cp)) := by
    rw [map_natCast, map_natCast]
  rw [h, norm_φ_C]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_padic S n

theorem coeff_lin_pow' (lam : Fin S.g → Cp) (k : ℕ) (I : Fin S.g →₀ ℕ) :
    (linearFormPoly lam ^ k).coeff I =
      if I.degree = k then (k.factorial : Cp) * (∏ i, lam i ^ I i) / ∏ i, ((I i).factorial : Cp)
      else 0 := by
  have hP : (∏ i, ((I i).factorial : Cp)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast Nat.factorial_ne_zero _
  have h := coeff_linearFormPoly_pow_mul_prod_factorial lam k I
  split_ifs with hd
  · rw [if_pos hd] at h; rw [eq_div_iff hP]; exact h
  · rw [if_neg hd] at h; exact (mul_eq_zero.1 h).resolve_right hP

def expPartialSumPoly (lam : Fin S.g → Cp) (K : ℕ) : MvPolynomial (Fin S.g) Cp :=
  ∑ k ∈ Finset.range K, MvPolynomial.C ((k.factorial : Cp)⁻¹) * linearFormPoly lam ^ k

theorem coeff_expPartialSumPoly (lam : Fin S.g → Cp) (K : ℕ) (I : Fin S.g →₀ ℕ) :
    (expPartialSumPoly S lam K).coeff I = if I.degree < K then MvPowerSeries.coeff I (S.expLin lam) else 0 := by
  classical
  rw [expPartialSumPoly, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_C_mul, coeff_lin_pow' S lam]
  by_cases hK : I.degree < K
  · rw [if_pos hK, Finset.sum_eq_single I.degree]
    · rw [if_pos rfl, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin, Finset.prod_div_distrib]
      have hf : (I.degree.factorial : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
    · intro k _ hk; rw [if_neg (Ne.symm hk), mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hK) h
  · rw [if_neg hK]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), mul_zero]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
