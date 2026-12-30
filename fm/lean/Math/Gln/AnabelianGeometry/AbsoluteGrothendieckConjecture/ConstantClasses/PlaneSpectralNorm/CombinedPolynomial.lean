import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem MvPolynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a b : ℕ} (G : GaussField₂ p (a + b))

def combinedPolynomial (B : (Fin b →₀ ℕ) → MvPolynomial (Fin a) G.C') (T : Finset (Fin b →₀ ℕ)) :
    MvPolynomial (Fin (a + b)) G.C' :=
  ∑ I ∈ T, rename (Fin.castAdd b) (B I) * monomial (Finsupp.mapDomain (Fin.natAdd a) I) 1

theorem comb_eval (B : (Fin b →₀ ℕ) → MvPolynomial (Fin a) G.C') (T : Finset (Fin b →₀ ℕ)) :
    eval₂ G.C'.subtype G.θ (combinedPolynomial G B T) = ∑ I ∈ T, eval₂ G.C'.subtype (fun j => G.θ (Fin.castAdd b j)) (B I) *
      ∏ l, G.θ (Fin.natAdd a l) ^ (I l) := by
  unfold combinedPolynomial
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval₂_mul, eval₂_rename, eval₂_monomial, map_one, one_mul]
  congr 1
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  exact Finsupp.prod_pow I _

theorem comb_coeff (B : (Fin b →₀ ℕ) → MvPolynomial (Fin a) G.C') (T : Finset (Fin b →₀ ℕ))
    {I0 : Fin b →₀ ℕ} (hI0 : I0 ∈ T) (J : Fin a →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castAdd b) J + Finsupp.mapDomain (Fin.natAdd a) I0) (combinedPolynomial G B T) =
      coeff J (B I0) := by
  classical
  have hca : Function.Injective (Fin.castAdd b : Fin a → Fin (a + b)) := Fin.castAdd_injective _ _
  have hna : Function.Injective (Fin.natAdd a : Fin b → Fin (a + b)) := Fin.natAdd_injective _ _
  have hdis : ∀ (u : Fin a →₀ ℕ) (k : Fin b), Finsupp.mapDomain (Fin.castAdd b) u (Fin.natAdd a k) = 0 := by
    intro u k
    apply Finsupp.mapDomain_notin_range
    rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp at this
    omega
  unfold combinedPolynomial
  rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single I0]
  · rw [CompatibilityTheory.MvPolynomial.coeff_mul_monomial', if_pos le_add_self, add_tsub_cancel_right, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca, mul_one]
  · intro I _ hI
    rw [CompatibilityTheory.MvPolynomial.coeff_mul_monomial']
    split_ifs with hle
    · rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero, zero_mul]
      intro u hu
      exfalso
      have hk : ∀ k, I k ≤ I0 k := by
        intro k
        have := hle (Fin.natAdd a k)
        simpa [hdis, Finsupp.mapDomain_apply_of_injective hna] using this
      obtain ⟨k, hk'⟩ : ∃ k, I k ≠ I0 k := by
        by_contra hc; push_neg at hc; exact hI (Finsupp.ext hc)
      have := congrArg (fun m => m (Fin.natAdd a k)) hu
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, hdis, Finsupp.mapDomain_apply_of_injective hna] at this
      have := hk k
      omega
    · rfl
  · intro h; exact absurd hI0 h

theorem comb_ge (B : (Fin b →₀ ℕ) → MvPolynomial (Fin a) G.C') (T : Finset (Fin b →₀ ℕ))
    {I0 : Fin b →₀ ℕ} (hI0 : I0 ∈ T) :
    ‖eval₂ G.C'.subtype (fun j => G.θ (Fin.castAdd b j)) (B I0)‖ ≤
      ‖eval₂ G.C'.subtype G.θ (combinedPolynomial G B T)‖ := by
  classical
  have hca : Function.Injective (Fin.castAdd b : Fin a → Fin (a + b)) := Fin.castAdd_injective _ _
  have e : eval₂ G.C'.subtype (fun j => G.θ (Fin.castAdd b j)) (B I0) =
      eval₂ G.C'.subtype G.θ (rename (Fin.castAdd b) (B I0)) := by
    rw [eval₂_rename]; rfl
  rw [e, G.gauss, G.gauss]
  unfold mvPolynomialGaussNorm
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun m hm => ?_)
  rw [support_rename_of_injective hca, Finset.mem_image] at hm
  obtain ⟨J, hJ, rfl⟩ := hm
  (first | (unfold MvPolynomial.coeff at *; (rw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca, ← comb_coeff G B T hI0 J])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca, ← comb_coeff G B T hI0 J])) | ((first | rewrite [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca] | (unfold MvPolynomial.coeff; rewrite [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca]) | (have hh_ := CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca] | simp only [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hca] | skip); (first | rewrite [← comb_coeff G B T hI0 J] | (unfold MvPolynomial.coeff; rewrite [← comb_coeff G B T hI0 J]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← comb_coeff G B T hI0 J]) | (have hh_ := comb_coeff G B T hI0 J; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @comb_coeff G B T hI0 J; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← comb_coeff G B T hI0 J] | simp only [← comb_coeff G B T hI0 J] | skip); (try with_reducible rfl)))
  refine Finset.le_sup (f := fun m => ‖((coeff m (combinedPolynomial G B T) : G.C') : G.CC)‖₊) ?_
  rw [CompatibilityTheory.MvPolynomial.mem_support_iff, comb_coeff G B T hI0 J]
  exact CompatibilityTheory.MvPolynomial.mem_support_iff.1 hJ

end
end AbsoluteGrothendieck.ConstantClassPlane.Norm
