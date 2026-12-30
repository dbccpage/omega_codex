import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.CombinedPolynomial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.GaussLemma

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem MvPolynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a b : ℕ} (G : GaussField₂ p (a + b))

def initialGaussSubfield : Subfield G.CC :=
  Subfield.closure ((G.C' : Set G.CC) ∪ Set.range fun j : Fin a => G.θ (Fin.castAdd b j))

def evalInitialGaussVariables : MvPolynomial (Fin a) G.C' →+* G.CC := eval₂Hom G.C'.subtype fun j => G.θ (Fin.castAdd b j)

theorem evalInitialGaussVariables_apply (u : MvPolynomial (Fin a) G.C') :
    evalInitialGaussVariables G u = eval₂ G.C'.subtype (fun j => G.θ (Fin.castAdd b j)) u := rfl

theorem K0_frac {x : G.CC} (hx : x ∈ initialGaussSubfield G) :
    ∃ u w : MvPolynomial (Fin a) G.C', evalInitialGaussVariables G w ≠ 0 ∧ x = evalInitialGaussVariables G u / evalInitialGaussVariables G w := by
  let Q : Subfield G.CC :=
    { carrier := {x | ∃ u w : MvPolynomial (Fin a) G.C', evalInitialGaussVariables G w ≠ 0 ∧ x = evalInitialGaussVariables G u / evalInitialGaussVariables G w}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u, w, hw, rfl⟩ ⟨u', w', hw', rfl⟩
        refine ⟨u * w' + u' * w, w * w', by rw [map_mul]; exact mul_ne_zero hw hw', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp
      neg_mem' := by
        rintro _ ⟨u, w, hw, rfl⟩
        exact ⟨-u, w, hw, by rw [map_neg, neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨u, w, hw, rfl⟩ ⟨u', w', hw', rfl⟩
        exact ⟨u * u', w * w', by rw [map_mul]; exact mul_ne_zero hw hw', by
          rw [map_mul, map_mul, mul_div_mul_comm]⟩
      inv_mem' := by
        rintro _ ⟨u, w, hw, rfl⟩
        by_cases hu : evalInitialGaussVariables G u = 0
        · exact ⟨0, 1, by simp, by rw [hu, zero_div, inv_zero, map_zero, zero_div]⟩
        · exact ⟨w, u, hu, by rw [inv_div]⟩ }
  have hle : initialGaussSubfield G ≤ Q := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | ⟨j, rfl⟩)
    · exact ⟨C ⟨y, hy⟩, 1, by simp, by simp [evalInitialGaussVariables]⟩
    · exact ⟨X j, 1, by simp, by simp [evalInitialGaussVariables]⟩
  exact hle hx

theorem norm_gaussVariable_add_eq_one (i : Fin (a + b)) : ‖G.θ i‖ = 1 := by
  have e : G.θ i = eval₂ G.C'.subtype G.θ (X i) := by simp
  rw [e, G.gauss]
  unfold mvPolynomialGaussNorm
  simp [support_X, coeff_X]

theorem norm_eval_lastGaussVariables_eq_mvGaussNorm (P : MvPolynomial (Fin b) G.CC) (hP : ∀ I, P.coeff I ∈ initialGaussSubfield G) :
    ‖MvPolynomial.eval (fun l => G.θ (Fin.natAdd a l)) P‖ = mvGaussNorm P := by
  classical
  have hprod : ∀ (d : Fin b →₀ ℕ) (s : Finset (Fin b)), ‖∏ i ∈ s, G.θ (Fin.natAdd a i) ^ d i‖ = 1 := by
    intro d s
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_pow, norm_gaussVariable_add_eq_one, one_pow]
  apply le_antisymm
  · rw [eval_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mvGaussNorm_nonneg P) fun d _ => ?_
    rw [norm_mul, hprod, mul_one]
    exact norm_coeff_le_mvGaussNorm P d
  · refine mvGaussNorm_le (norm_nonneg _) fun m => ?_
    by_cases hm : m ∈ P.support
    swap
    · rw [notMem_support_iff.1 hm, norm_zero]; exact norm_nonneg _
    choose u w hw hcoef using fun I => K0_frac G (hP I)
    set T := P.support
    set q := ∏ I ∈ T, evalInitialGaussVariables G (w I) with hq
    have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun I _ => hw I
    let B : (Fin b →₀ ℕ) → MvPolynomial (Fin a) G.C' := fun I => u I * ∏ J ∈ T.erase I, w J
    have hB : ∀ I ∈ T, evalInitialGaussVariables G (B I) = P.coeff I * q := by
      intro I hI
      simp only [B, map_mul, map_prod]
      rw [hcoef I, hq, ← Finset.mul_prod_erase T _ hI]
      field_simp [hw I]
    have hev : eval₂ G.C'.subtype G.θ (combinedPolynomial G B T) =
        q * MvPolynomial.eval (fun l => G.θ (Fin.natAdd a l)) P := by
      rw [comb_eval, eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [← evalInitialGaussVariables_apply, hB I hI, ← Finsupp.prod_pow I]
      simp only [Finsupp.prod]
      ring
    have hge := comb_ge G B T hm
    rw [← evalInitialGaussVariables_apply, hB m hm, hev, norm_mul, norm_mul, mul_comm] at hge
    exact le_of_mul_le_mul_left hge (norm_pos_iff.2 hq0)

end
end AbsoluteGrothendieck.ConstantClassPlane.Norm
