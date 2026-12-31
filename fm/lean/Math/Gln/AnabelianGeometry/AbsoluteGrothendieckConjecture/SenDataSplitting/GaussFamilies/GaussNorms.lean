import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.ClosureAlgebraicallyClosed
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def mvPolynomialGaussNorm₂ {σ : Type} (P : MvPolynomial σ CC) : ℝ := ⨆ m, ‖P.coeff m‖

def hasCoeffsInSubfield {σ : Type} (K : Subfield CC) (P : MvPolynomial σ CC) : Prop := ∀ m, P.coeff m ∈ K

def isGaussFamilyOver {σ : Type} (K : Subfield CC) (t : σ → CC) : Prop :=
  ∀ P : MvPolynomial σ CC, hasCoeffsInSubfield K P → ‖MvPolynomial.eval t P‖ = mvPolynomialGaussNorm₂ P

variable {σ : Type}

theorem bddAbove_range_norm_mvPolynomial_coeff (P : MvPolynomial σ CC) : BddAbove (Set.range fun m => ‖P.coeff m‖) := by
  classical
  refine ⟨∑ m ∈ P.support, ‖P.coeff m‖, ?_⟩
  rintro _ ⟨m, rfl⟩
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => ‖P.coeff m‖) (fun _ _ => norm_nonneg _) hm
  · show ‖P.coeff m‖ ≤ _
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_coeff_le_mvPolynomialGaussNorm₃ (P : MvPolynomial σ CC) (m : σ →₀ ℕ) : ‖P.coeff m‖ ≤ mvPolynomialGaussNorm₂ P :=
  le_ciSup (bddAbove_range_norm_mvPolynomial_coeff P) m

theorem mvPolynomialGaussNorm_nonneg₂ (P : MvPolynomial σ CC) : 0 ≤ mvPolynomialGaussNorm₂ P := (norm_nonneg _).trans (norm_coeff_le_mvPolynomialGaussNorm₃ P 0)

theorem mvPolynomialGaussNorm_le_of_coeff_le (P : MvPolynomial σ CC) {r : ℝ} (h : ∀ m, ‖P.coeff m‖ ≤ r) : mvPolynomialGaussNorm₂ P ≤ r :=
  ciSup_le h

theorem exists_norm_coeff_eq_mvPolynomial_gaussNorm (P : MvPolynomial σ CC) : ∃ m, ‖P.coeff m‖ = mvPolynomialGaussNorm₂ P := by
  classical
  rcases P.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, le_antisymm (norm_coeff_le_mvPolynomialGaussNorm₃ P 0) (mvPolynomialGaussNorm_le_of_coeff_le P fun m => ?_)⟩
    rw [MvPolynomial.support_eq_empty.1 h]; simp
  · obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image P.support (fun m => ‖P.coeff m‖) h
    refine ⟨m0, le_antisymm (norm_coeff_le_mvPolynomialGaussNorm₃ P m0) (mvPolynomialGaussNorm_le_of_coeff_le P fun m => ?_)⟩
    by_cases hm : m ∈ P.support
    · exact hmax m hm
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, norm_zero]; exact norm_nonneg _

theorem eq_zero_of_mvPolynomialGaussNorm_eq_zero₂ (P : MvPolynomial σ CC) (h : mvPolynomialGaussNorm₂ P = 0) : P = 0 := by
  ext m
  have := norm_coeff_le_mvPolynomialGaussNorm₃ P m
  rw [h] at this
  simpa using le_antisymm this (norm_nonneg _)

theorem mvPolynomialGaussNorm_C (a : CC) : mvPolynomialGaussNorm₂ (MvPolynomial.C a : MvPolynomial σ CC) = ‖a‖ := by
  classical
  refine le_antisymm (mvPolynomialGaussNorm_le_of_coeff_le _ fun m => ?_) ?_
  · rw [CompatibilityTheory.MvPolynomial.coeff_C]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · have := norm_coeff_le_mvPolynomialGaussNorm₃ (MvPolynomial.C a : MvPolynomial σ CC) 0
    rwa [CompatibilityTheory.MvPolynomial.coeff_C, if_pos rfl] at this

theorem gh_eval_le (P : MvPolynomial σ CC) (t : σ → CC) (ht : ∀ i, ‖t i‖ ≤ 1) :
    ‖MvPolynomial.eval t P‖ ≤ mvPolynomialGaussNorm₂ P := by
  classical
  rw [CompatibilityTheory.MvPolynomial.eval_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mvPolynomialGaussNorm_nonneg₂ P) fun m _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_coeff_le_mvPolynomialGaussNorm₃ P m)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ht i)

theorem eval_mem_of_hasCoeffsInSubfield (L : Subfield CC) (P : MvPolynomial σ CC) (hP : hasCoeffsInSubfield L P) (t : σ → CC)
    (ht : ∀ i, t i ∈ L) : MvPolynomial.eval t P ∈ L := by
  classical
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun m _ => mul_mem (hP m) (prod_mem fun i _ => pow_mem (ht i) _)

theorem hasCoeffsInSubfield_mono {K L : Subfield CC} (h : K ≤ L) {P : MvPolynomial σ CC} (hP : hasCoeffsInSubfield K P) :
    hasCoeffsInSubfield L P := fun m => h (hP m)

theorem isGaussFamilyOver_of_le {K L : Subfield CC} (h : K ≤ L) {t : σ → CC} (hL : isGaussFamilyOver L t) : isGaussFamilyOver K t :=
  fun P hP => hL P (hasCoeffsInSubfield_mono h hP)

theorem norm_eq_one_of_isGaussFamilyOver {K : Subfield CC} {t : σ → CC} (h : isGaussFamilyOver K t) (i : σ) : ‖t i‖ = 1 := by
  classical
  have hX : hasCoeffsInSubfield K (MvPolynomial.X i : MvPolynomial σ CC) := fun m => by
    rw [CompatibilityTheory.MvPolynomial.coeff_X']; split_ifs
    · exact one_mem K
    · exact zero_mem K
  have := h _ hX
  rw [MvPolynomial.eval_X] at this
  rw [this]
  refine le_antisymm (mvPolynomialGaussNorm_le_of_coeff_le _ fun m => ?_) ?_
  · rw [CompatibilityTheory.MvPolynomial.coeff_X']; split_ifs <;> simp
  · have := norm_coeff_le_mvPolynomialGaussNorm₃ (MvPolynomial.X i : MvPolynomial σ CC) (Finsupp.single i 1)
    rwa [CompatibilityTheory.MvPolynomial.coeff_X', if_pos rfl, norm_one] at this

theorem isGaussFamilyOver_comp_of_injective {τ : Type} {K : Subfield CC} {t : σ → CC} (h : isGaussFamilyOver K t) (e : τ → σ)
    (he : Function.Injective e) : isGaussFamilyOver K (t ∘ e) := by
  classical
  intro P hP
  have hKP : hasCoeffsInSubfield K (MvPolynomial.rename e P) := fun d => by
    by_cases hd : ∃ u : τ →₀ ℕ, u.mapDomain e = d
    · obtain ⟨u, rfl⟩ := hd
      rw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e he]; exact hP u
    · rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero e P d fun u hu => absurd ⟨u, hu⟩ hd]
      exact zero_mem K
  have h1 := h _ hKP
  rw [MvPolynomial.eval_rename] at h1
  rw [h1]
  refine le_antisymm (mvPolynomialGaussNorm_le_of_coeff_le _ fun d => ?_) (mvPolynomialGaussNorm_le_of_coeff_le _ fun u => ?_)
  · by_cases hd : ∃ u : τ →₀ ℕ, u.mapDomain e = d
    · obtain ⟨u, rfl⟩ := hd
      rw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e he]; exact norm_coeff_le_mvPolynomialGaussNorm₃ P u
    · rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero e P d fun u hu => absurd ⟨u, hu⟩ hd, norm_zero]
      exact mvPolynomialGaussNorm_nonneg₂ P
  · rw [← CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e he]; exact norm_coeff_le_mvPolynomialGaussNorm₃ _ _

end AbsoluteGrothendieck.W71.GaussFamilies
