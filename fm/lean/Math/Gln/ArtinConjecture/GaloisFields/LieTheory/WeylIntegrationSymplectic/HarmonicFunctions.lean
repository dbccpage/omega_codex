import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.Laplacian
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

lemma hasDerivAt_along {a : SymplecticCasimirIndex n} {F : grp n False → ℂ} (hF : Smooth F) (g : grp n False) (t : ℝ) :
    HasDerivAt (fun s => F (eg (isLie_casimirBasis a) s * g)) (D1 a F (eg (isLie_casimirBasis a) t * g)) t := by
  have h := (hF a).d1 (eg (isLie_casimirBasis a) t * g)
  have e : (fun u : ℝ => F (eg (isLie_casimirBasis a) u * (eg (isLie_casimirBasis a) t * g))) =
      fun u => F (eg (isLie_casimirBasis a) (u + t) * g) := by
    funext u; rw [eg_add_eq_mul, mul_assoc]
  rw [e] at h
  have h2 := HasDerivAt.comp_sub_const (f := fun u => F (eg (isLie_casimirBasis a) (u + t) * g)) t t (by rw [sub_self]; exact h)
  simp only [sub_add_cancel] at h2
  exact h2

lemma const_along {a : SymplecticCasimirIndex n} {F : grp n False → ℂ} (hF : Smooth F) (h0 : ∀ g, D1 a F g = 0) (g : grp n False)
    (t : ℝ) : F (eg (isLie_casimirBasis a) t * g) = F g := by
  have hd : ∀ s, HasDerivAt (fun s => F (eg (isLie_casimirBasis a) s * g)) 0 s := fun s => by
    have := hasDerivAt_along (a := a) hF g s; rwa [h0] at this
  have := is_const_of_deriv_eq_zero (f := fun s => F (eg (isLie_casimirBasis a) s * g))
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [oneParameterSubgroup_zero₃] using this

section integral
variable (μ : Measure (grp n False)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

lemma int_energy {F : grp n False → ℂ} (hF : Smooth F) (a : SymplecticCasimirIndex n) :
    ∫ g, (star (D1 a F g) * D1 a F g + star (F g) * D2 a F g) ∂μ = 0 := by
  have hJ := hF a
  refine int_deriv μ (isLie_casimirBasis a) (F := fun g => star (F g) * D1 a F g) (hJ.c0.star.mul hJ.c1)
    ((hJ.c1.star.mul hJ.c1).add (hJ.c0.star.mul hJ.c2)) fun g => ?_
  have := ((hJ.d1 g).star).mul (hJ.d2 g)
  simp only [oneParameterSubgroup_zero₃, one_mul] at this
  exact this

include μ in
theorem D1_zero_of_Lap {F : grp n False → ℂ} (hF : Smooth F) (hL : Lap F = 0) (a : SymplecticCasimirIndex n) (g : grp n False) :
    D1 a F g = 0 := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
    (by simp)
  have hsum : ∑ b : SymplecticCasimirIndex n, ∫ g, (‖D1 b F g‖ ^ 2 : ℝ) ∂μ = 0 := by
    have h1 : ∀ b : SymplecticCasimirIndex n, ∫ g, (star (D1 b F g) * D1 b F g + star (F g) * D2 b F g) ∂μ = 0 :=
      fun b => int_energy μ hF b
    have h2 : ∑ b : SymplecticCasimirIndex n, ∫ g, (star (D1 b F g) * D1 b F g + star (F g) * D2 b F g) ∂μ =
        ∑ b : SymplecticCasimirIndex n, ((∫ g, (‖D1 b F g‖ ^ 2 : ℝ) ∂μ : ℝ) : ℂ) := by
      rw [← integral_finsetSum Finset.univ
        (f := fun b g => star (D1 b F g) * D1 b F g + star (F g) * D2 b F g)
        fun b _ => integrable_of_cont μ (((hF b).c1.star.mul (hF b).c1).add ((hF b).c0.star.mul (hF b).c2))]
      have e : ∀ g, ∑ b : SymplecticCasimirIndex n, (star (D1 b F g) * D1 b F g + star (F g) * D2 b F g) =
          ∑ b : SymplecticCasimirIndex n, ((‖D1 b F g‖ ^ 2 : ℝ) : ℂ) := by
        intro g
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hl : ∑ b : SymplecticCasimirIndex n, D2 b F g = 0 := by
          have := congrFun hL g; simpa [Lap, Finset.sum_apply] using this
        rw [hl, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.ofReal_pow]; exact (Complex.conj_mul' _)
      simp only [e]
      rw [integral_finsetSum Finset.univ (f := fun b g => ((‖D1 b F g‖ ^ 2 : ℝ) : ℂ))
        fun b _ => integrable_of_cont μ (Complex.continuous_ofReal.comp ((hF b).c1.norm.pow 2))]
      exact Finset.sum_congr rfl fun b _ => integral_ofReal
    rw [← Complex.ofReal_inj, Complex.ofReal_sum, ← h2, Complex.ofReal_zero]
    exact Finset.sum_eq_zero fun b _ => h1 b
  have hnn : ∀ b : SymplecticCasimirIndex n, 0 ≤ ∫ g, (‖D1 b F g‖ ^ 2 : ℝ) ∂μ := fun b => integral_nonneg fun g => by positivity
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn b).1 hsum a (Finset.mem_univ a)
  have hc : Continuous fun g => (‖D1 a F g‖ ^ 2 : ℝ) := (hF a).c1.norm.pow 2
  have hint : Integrable (fun g => (‖D1 a F g‖ ^ 2 : ℝ)) μ := by
    obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    exact Integrable.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun g => hC _ ⟨g, rfl⟩)
  have hae := (integral_eq_zero_iff_of_nonneg (fun g => by positivity) hint).1 ha
  have heq := (hc.ae_eq_iff_eq μ continuous_const).1 hae
  have h3 : ‖D1 a F g‖ ^ 2 = 0 := congrFun heq g
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

end integral

end ArtinGaloisProofs.SymplecticWeylMoments
